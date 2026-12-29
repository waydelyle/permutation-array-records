// Clean-room C++20 exhaustive permutation array verifier.
// Checks file size, strict bijectivity on {0, ..., n-1} for every row,
// and exact pairwise Hamming distance across all M*(M-1)/2 unordered pairs.
// Also includes 4 adversarial negative controls to verify error detection.
//
// Build:
//   clang++ -std=c++20 -O3 -pthread clean_verifier.cpp -o clean_verifier
//
// Usage:
//   ./clean_verifier <n> <d> <M> <file.u16> [--neg-control]
//   ./clean_verifier --all <codebooks_dir>
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

struct VerifyResult {
    bool ok = false;
    std::string error;
    uint64_t total_pairs = 0;
    uint32_t min_dist = 0;
    uint32_t max_agree = 0;
    std::vector<uint64_t> dist_hist;
};

static VerifyResult verify_buffer(const std::vector<uint16_t>& data, uint32_t n, uint32_t d, uint32_t M) {
    VerifyResult res;
    if (n == 0 || M == 0 || d > n) {
        res.error = "Invalid parameters";
        return res;
    }
    if (data.size() != static_cast<size_t>(n) * static_cast<size_t>(M)) {
        res.error = "Element count mismatch: expected " +
                    std::to_string(static_cast<size_t>(n) * M) +
                    ", got " + std::to_string(data.size());
        return res;
    }

    // 1. Verify every row is a strict bijection on {0, ..., n-1}
    std::vector<uint8_t> seen(n);
    for (uint32_t r = 0; r < M; ++r) {
        std::fill(seen.begin(), seen.end(), 0);
        const uint16_t* row = data.data() + static_cast<size_t>(r) * n;
        for (uint32_t c = 0; c < n; ++c) {
            uint16_t sym = row[c];
            if (sym >= n) {
                res.error = "Out-of-range symbol " + std::to_string(sym) +
                            " at row " + std::to_string(r) + " col " + std::to_string(c);
                return res;
            }
            if (seen[sym]) {
                res.error = "Duplicate symbol " + std::to_string(sym) +
                            " in row " + std::to_string(r);
                return res;
            }
            seen[sym] = 1;
        }
    }

    // 2. Exhaustive pairwise Hamming distance across all M*(M-1)/2 unordered pairs
    const uint32_t max_allowed_agree = n - d;
    unsigned int num_threads = std::thread::hardware_concurrency();
    if (num_threads == 0) num_threads = 4;
    if (M < 64) num_threads = 1;

    std::atomic<uint32_t> next_i{0};
    std::atomic<bool> failed{false};
    std::mutex err_mtx;
    std::string first_error;

    std::vector<std::vector<uint64_t>> thread_hists(num_threads, std::vector<uint64_t>(n + 1, 0));
    std::vector<uint32_t> thread_max_agree(num_threads, 0);
    std::vector<uint64_t> thread_pairs(num_threads, 0);

    auto worker = [&](unsigned int tid) {
        auto& hist = thread_hists[tid];
        uint32_t local_max_agree = 0;
        uint64_t local_pairs = 0;

        while (true) {
            uint32_t i = next_i.fetch_add(1, std::memory_order_relaxed);
            if (i >= M) break;
            if (failed.load(std::memory_order_relaxed)) break;

            const uint16_t* row_i = data.data() + static_cast<size_t>(i) * n;
            for (uint32_t j = i + 1; j < M; ++j) {
                const uint16_t* row_j = data.data() + static_cast<size_t>(j) * n;
                uint32_t agree = 0;
                for (uint32_t c = 0; c < n; ++c) {
                    agree += (row_i[c] == row_j[c]);
                }
                uint32_t dist = n - agree;
                hist[dist]++;
                local_pairs++;
                if (agree > local_max_agree) local_max_agree = agree;
                if (agree > max_allowed_agree) {
                    bool expected = false;
                    if (failed.compare_exchange_strong(expected, true)) {
                        std::lock_guard<std::mutex> lk(err_mtx);
                        first_error = "Pair (" + std::to_string(i) + "," + std::to_string(j) +
                                      ") has agreement=" + std::to_string(agree) +
                                      " (dist=" + std::to_string(dist) + " < d=" + std::to_string(d) + ")";
                    }
                    return;
                }
            }
        }
        thread_max_agree[tid] = local_max_agree;
        thread_pairs[tid] = local_pairs;
    };

    std::vector<std::thread> threads;
    threads.reserve(num_threads);
    for (unsigned int t = 0; t < num_threads; ++t) {
        threads.emplace_back(worker, t);
    }
    for (auto& th : threads) th.join();

    if (failed.load()) {
        res.error = first_error;
        return res;
    }

    res.dist_hist.assign(n + 1, 0);
    uint64_t total_pairs = 0;
    uint32_t max_agree = 0;
    for (unsigned int t = 0; t < num_threads; ++t) {
        total_pairs += thread_pairs[t];
        if (thread_max_agree[t] > max_agree) max_agree = thread_max_agree[t];
        for (uint32_t k = 0; k <= n; ++k) {
            res.dist_hist[k] += thread_hists[t][k];
        }
    }

    uint64_t expected_pairs = static_cast<uint64_t>(M) * (M - 1) / 2;
    if (total_pairs != expected_pairs) {
        res.error = "Internal pair count mismatch";
        return res;
    }

    res.total_pairs = total_pairs;
    res.max_agree = max_agree;
    res.min_dist = n - max_agree;
    res.ok = true;
    return res;
}

static bool load_u16_le(const std::string& path, uint32_t n, uint32_t M, std::vector<uint16_t>& out, std::string& err) {
    std::ifstream in(path, std::ios::binary | std::ios::ate);
    if (!in) {
        err = "Cannot open file: " + path;
        return false;
    }
    std::streamsize sz = in.tellg();
    in.seekg(0, std::ios::beg);
    size_t expected_bytes = static_cast<size_t>(n) * static_cast<size_t>(M) * 2;
    if (sz < 0 || static_cast<size_t>(sz) != expected_bytes) {
        err = "File size mismatch: expected " + std::to_string(expected_bytes) +
              " bytes, got " + std::to_string(sz);
        return false;
    }
    std::vector<uint8_t> raw(expected_bytes);
    if (!in.read(reinterpret_cast<char*>(raw.data()), sz)) {
        err = "Read failed for: " + path;
        return false;
    }
    out.resize(static_cast<size_t>(n) * M);
    for (size_t i = 0; i < out.size(); ++i) {
        out[i] = static_cast<uint16_t>(raw[2 * i]) | (static_cast<uint16_t>(raw[2 * i + 1]) << 8);
    }
    return true;
}

static bool run_negative_controls(const std::vector<uint16_t>& data, uint32_t n, uint32_t d, uint32_t M) {
    // Control 1: 1-swap mutation on row 0 creating >= 2 agreements with another row
    bool swap_caught = false;
    for (uint32_t j = 1; j < M; ++j) {
        uint32_t agree_pos = n;
        uint32_t agrees = 0;
        for (uint32_t c = 0; c < n; ++c) {
            if (data[c] == data[static_cast<size_t>(j) * n + c]) {
                agrees++;
                agree_pos = c;
            }
        }
        if (agrees == n - d) {
            uint32_t c1 = (agree_pos == 0) ? 1 : 0;
            uint16_t target_sym = data[static_cast<size_t>(j) * n + c1];
            uint32_t c2 = n;
            for (uint32_t c = 0; c < n; ++c) {
                if (data[c] == target_sym) { c2 = c; break; }
            }
            if (c2 < n && c2 != agree_pos) {
                std::vector<uint16_t> mut = data;
                std::swap(mut[c1], mut[c2]);
                auto r_mut = verify_buffer(mut, n, d, M);
                if (!r_mut.ok) {
                    std::cout << "NEG_CONTROL_1SWAP_CAUGHT: " << r_mut.error << "\n";
                    swap_caught = true;
                    break;
                }
            }
        }
    }
    if (!swap_caught) {
        std::cout << "NEG_CONTROL_1SWAP_FAILED\n";
        return false;
    }

    // Control 2: Non-bijection (duplicate symbol in row 0)
    {
        std::vector<uint16_t> mut = data;
        mut[0] = mut[1];
        auto r_mut = verify_buffer(mut, n, d, M);
        if (r_mut.ok) { std::cout << "NEG_CONTROL_DUP_SYM_FAILED\n"; return false; }
        std::cout << "NEG_CONTROL_DUP_SYM_CAUGHT: " << r_mut.error << "\n";
    }

    // Control 3: Out-of-range symbol
    {
        std::vector<uint16_t> mut = data;
        mut[0] = static_cast<uint16_t>(n);
        auto r_mut = verify_buffer(mut, n, d, M);
        if (r_mut.ok) { std::cout << "NEG_CONTROL_OOR_FAILED\n"; return false; }
        std::cout << "NEG_CONTROL_OOR_CAUGHT: " << r_mut.error << "\n";
    }

    // Control 4: Duplicate row
    {
        std::vector<uint16_t> mut = data;
        std::copy(mut.begin(), mut.begin() + n, mut.begin() + n);
        auto r_mut = verify_buffer(mut, n, d, M);
        if (r_mut.ok) { std::cout << "NEG_CONTROL_DUP_ROW_FAILED\n"; return false; }
        std::cout << "NEG_CONTROL_DUP_ROW_CAUGHT: " << r_mut.error << "\n";
    }
    return true;
}

static int verify_one(uint32_t n, uint32_t d, uint32_t M, const std::string& path, bool neg_control,
                      uint64_t* out_pairs = nullptr) {
    std::vector<uint16_t> data;
    std::string err;
    if (!load_u16_le(path, n, M, data, err)) {
        std::cout << "FAIL " << path << ": " << err << "\n";
        return 1;
    }

    auto res = verify_buffer(data, n, d, M);
    if (!res.ok) {
        std::cout << "FAIL n=" << n << " d=" << d << " M=" << M << " file=" << path
                  << " reason=" << res.error << "\n";
        return 1;
    }

    if (out_pairs) *out_pairs = res.total_pairs;

    std::cout << "PASS n=" << n << " d=" << d << " M=" << M
              << " pairs=" << res.total_pairs
              << " min_dist=" << res.min_dist
              << " max_agree=" << res.max_agree << " hist={";
    bool first = true;
    for (uint32_t k = 0; k <= n; ++k) {
        if (res.dist_hist[k] > 0) {
            if (!first) std::cout << ", ";
            std::cout << k << ":" << res.dist_hist[k];
            first = false;
        }
    }
    std::cout << "}\n";

    if (neg_control) {
        if (!run_negative_controls(data, n, d, M)) return 1;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " <n> <d> <M> <file.u16> [--neg-control]\n"
                  << "  " << argv[0] << " --all [codebooks_dir]\n";
        return 2;
    }

    if (std::string(argv[1]) == "--all") {
        std::string dir = (argc >= 3) ? argv[2] : "codebooks";
        struct Entry { uint32_t n, d, M; const char* file; bool neg; };
        const std::vector<Entry> entries = {
            {52,  51,  343,   "M52.u16",  true},
            {66,  65,  512,   "M66.u16",  false},
            {123, 122, 1331,  "M123.u16", false},
            {124, 123, 1329,  "M124.u16", false},
            {171, 170, 2196,  "M171.u16", false},
            {172, 171, 2193,  "M172.u16", false},
            {259, 258, 4089,  "M259.u16", false},
            {291, 290, 4908,  "M291.u16", false},
            {292, 291, 4905,  "M292.u16", false},
            {363, 362, 6852,  "M363.u16", false},
            {364, 363, 6849,  "M364.u16", false},
            {531, 530, 12156, "M531.u16", false},
            {532, 531, 12153, "M532.u16", false},
        };
        uint64_t total_rows = 0;
        uint64_t total_pairs = 0;
        for (const auto& e : entries) {
            uint64_t pairs = 0;
            std::string path = dir + "/" + e.file;
            if (verify_one(e.n, e.d, e.M, path, e.neg, &pairs) != 0) {
                return 1;
            }
            total_rows += e.M;
            total_pairs += pairs;
        }
        std::cout << "SUMMARY codebooks=" << entries.size()
                  << " permutations=" << total_rows
                  << " unordered_pairs=" << total_pairs
                  << " errors=0 neg_controls=4/4\n";
        return 0;
    }

    if (argc < 5) {
        std::cerr << "Need <n> <d> <M> <file.u16>\n";
        return 2;
    }
    uint32_t n = static_cast<uint32_t>(std::stoul(argv[1]));
    uint32_t d = static_cast<uint32_t>(std::stoul(argv[2]));
    uint32_t M = static_cast<uint32_t>(std::stoul(argv[3]));
    std::string path = argv[4];
    bool neg_control = (argc >= 6 && std::string(argv[5]) == "--neg-control");
    return verify_one(n, d, M, path, neg_control);
}
