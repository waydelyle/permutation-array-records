#!/usr/bin/env python3
"""
Generate figures/diagnostic.png summarizing all 13 verified permutation array
records M(n, n-1), gains over tomato414941/truth-mines PR #182 and
Bereg, Miah & Islam (arXiv:2612.06826, Table 1), both infinite-family
prime-power theorems, and verification receipts.

Requires Pillow and Arial or Liberation Sans.
Note: Pillow/FreeType font rasterization and FASTOCTREE quantization can vary
slightly in compressed byte length across OS/FreeType/Pillow versions while
preserving the exact (1800, 1340) mode P 300-DPI layout and strict PNG validity.
During --check-only, the shipped canonical figures/diagnostic.png is verified
against its pinned SHA-256 digest and full PNG structural checks without writing.
"""
import sys

sys.dont_write_bytecode = True

import argparse
import hashlib
import io
import os
import shutil
import stat
import struct
import subprocess
import tempfile
import zlib

from PIL import Image, ImageDraw, ImageFont

_REPO_VERIFICATION_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "verification",
)
if _REPO_VERIFICATION_DIR not in sys.path:
    sys.path.insert(0, _REPO_VERIFICATION_DIR)

import release_guard as rg


ROWS = list(rg.RECORD_ROWS)


def load_font(size: int, bold: bool = False) -> ImageFont.FreeTypeFont:
    rg.require_strict_int(size, "font size")
    rg.require(type(bold) is bool, "bold must be bool")
    candidates = (
        "/System/Library/Fonts/Supplemental/Arial Bold.ttf" if bold
        else "/System/Library/Fonts/Supplemental/Arial.ttf",
        "LiberationSans-Bold.ttf" if bold else "LiberationSans-Regular.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf" if bold
        else "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
    )
    for path in candidates:
        try:
            return ImageFont.truetype(path, size)
        except OSError:
            continue
    raise RuntimeError("Install Arial or Liberation Sans to render diagnostic.png")


def render_diagnostic_png_bytes() -> bytes:
    """Render figures/diagnostic.png into an in-memory PNG byte buffer."""
    W, H = rg.CANONICAL_FIGURE_SIZE
    im = Image.new("RGB", (W, H), "#ffffff")
    draw = ImageDraw.Draw(im)

    ink = "#13293d"
    muted = "#486075"
    teal = "#007a6e"
    blue = "#2d59a2"
    amber = "#b45309"
    amber_bg = "#fef3c7"
    card_bg = "#f4f7fa"
    stripe = "#f5f8fb"
    rule = "#cbd6e2"

    def text(x: int, y: int, s: str, size: int = 26, color: str = ink, bold: bool = False, anchor: str = "lm") -> None:
        draw.text((x, y), str(s), font=load_font(size, bold), fill=color, anchor=anchor)

    def hline(y: int, width: int = 2, color: str = rule, x0: int = 60, x1: int = W - 60) -> None:
        draw.line((x0, y, x1, y), fill=color, width=width)

    # Title block
    text(60, 58, "Thirteen Verified Permutation Array Records M(n, n - 1)", 48, ink, True)
    text(
        62, 114,
        "Zero-translation recovery via cyclic secant-slope triangles over GF(q), sharpening PR #182 from +6 to +12 (r = 2) and +9 (r = 3).",
        25, muted, False,
    )

    # Two summary cards at top: Infinite-Family Theorems + Verification Receipts
    card_y0, card_y1 = 152, 268
    draw.rounded_rectangle((60, card_y0, 930, card_y1), radius=10, fill=card_bg, outline=rule, width=2)
    text(84, card_y0 + 28, "Infinite-Family Prime-Power Theorems (all characteristics, proof.md)", 22, ink, True)
    draw.rectangle((84, card_y0 + 54, 102, card_y0 + 72), fill=teal)
    text(114, card_y0 + 63, "Theorem 1 (r = 2, q >= 13):  M(q^2 + 2, q^2 + 1) >= q(q^2 - 1) + 12", 21, ink, False)
    draw.rectangle((84, card_y0 + 84, 102, card_y0 + 102), fill=blue)
    text(114, card_y0 + 93, "Theorem 2 (r = 3, q >= 11):  M(q^2 + 3, q^2 + 2) >= q(q^2 - 1) + 9", 21, ink, False)

    draw.rounded_rectangle((955, card_y0, W - 60, card_y1), radius=10, fill=card_bg, outline=rule, width=2)
    total_perms = sum(r[6] for r in ROWS)
    total_pairs = sum(r[7] for r in ROWS)
    text(979, card_y0 + 28, "Verification Receipts (0 errors across all 13 codebooks)", 22, ink, True)
    text(979, card_y0 + 63, f"C++20 exhaustive: {total_perms:,} perms, {total_pairs:,} pairs (4/4 neg. controls)", 20, ink, False)
    text(979, card_y0 + 93, "Lean 4.36.0 kernel proofs: n = 52, 66 (standard axioms only; no sorry)", 20, amber, True)

    # Table header
    hdr_y = 320
    hline(288, 3, ink)
    cols = [
        (135, "n", "rm"),
        (235, "d", "rm"),
        (335, "q, r", "rm"),
        (505, "BMI Table 1", "rm"),
        (680, "PR #182", "rm"),
        (860, "Verified", "rm"),
        (900, "Gain vs PR #182", "lm"),
        (1365, "vs BMI", "rm"),
        (1560, "Pairs Checked", "rm"),
        (1735, "Proof", "rm"),
    ]
    for x, label, anc in cols:
        text(x, hdr_y, label, 23, ink, True, anc)

    # Legend next to Gain header
    draw.rectangle((1118, hdr_y - 9, 1136, hdr_y + 9), fill=teal)
    text(1144, hdr_y, "r=2", 20, muted, False)
    draw.rectangle((1198, hdr_y - 9, 1216, hdr_y + 9), fill=blue)
    text(1224, hdr_y, "r=3", 20, muted, False)

    hline(350, 2, ink)

    # Table rows
    row_h = 62
    start_y = 386
    for i, (n, d, q, r, bmi, pr182, ver, pairs, is_lean) in enumerate(ROWS):
        y = start_y + i * row_h
        if i % 2 == 0:
            draw.rectangle((60, y - 30, W - 60, y + 30), fill=stripe)

        col = teal if r == 2 else blue
        gain_pr = ver - pr182
        gain_bmi = ver - bmi

        text(135, y, f"{n:,}", 25, ink, True, "rm")
        text(235, y, f"{d:,}", 25, muted, False, "rm")
        text(335, y, f"{q}, {r}", 23, muted, False, "rm")
        text(505, y, f"{bmi:,}", 24, muted, False, "rm")
        text(680, y, f"{pr182:,}", 24, ink, False, "rm")
        text(860, y, f"{ver:,}", 25, ink, True, "rm")

        bar_x0 = 900
        bar_len = gain_pr * 42
        draw.rectangle((bar_x0, y - 10, bar_x0 + bar_len, y + 10), fill=col)
        text(bar_x0 + bar_len + 12, y, f"+{gain_pr}", 24, col, True, "lm")

        text(1365, y, f"+{gain_bmi:,}", 23, muted, False, "rm")
        text(1560, y, f"{pairs:,}", 23, ink, False, "rm")

        if is_lean:
            draw.rounded_rectangle((1604, y - 16, 1738, y + 16), radius=6, fill=amber_bg, outline=amber, width=1)
            text(1671, y, "Lean 4 + C++", 19, amber, True, "mm")
        else:
            text(1735, y, "C++20", 21, muted, False, "rm")

    foot_top = start_y + len(ROWS) * row_h - 14
    hline(foot_top, 3, ink)

    # Footer / attributions & transparent scope
    text(
        60, foot_top + 32,
        "Baselines: BMI Table 1 = Bereg, Miah & Islam (arXiv:2612.06826, Table 1); PR #182 = tomato414941/truth-mines PR #182 (q(q^2 - 1) + 6 in Lean 4).",
        21, ink, True,
    )
    text(
        60, foot_top + 66,
        "Scope: Lean 4.36.0 kernel certificates formally prove M(52, 51) >= 343 and M(66, 65) >= 512. The 11 larger finite witnesses are verified",
        20, muted, False,
    )
    text(
        60, foot_top + 94,
        "exhaustively by C++20; Theorems 1 and 2 are proved mathematically in proof.md and stress-tested computationally across GF(11..32).",
        20, muted, False,
    )

    im_q = im.quantize(colors=64, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
    buf = io.BytesIO()
    im_q.save(buf, format="PNG", optimize=True, dpi=(300, 300))
    return buf.getvalue()


def _bind_output_target(
    repo_root: str,
    raw_output_dir: str | None,
    raw_output_file: str | None,
) -> tuple[int, tuple[str, ...], str, bool, set[tuple[int, int]], tuple[int, int] | None, str]:
    """
    Validate and bind output directory (or nearest existing ancestor) via
    O_RDONLY | O_DIRECTORY | O_NOFOLLOW BEFORE preflight and BEFORE rendering.
    Returns:
      (ancestor_fd, pending_tail, dst_name, is_canonical_regen,
       protected_inodes, canonical_fig_inode, display_target)
    """
    if raw_output_dir is not None and raw_output_file is not None:
        raise ValueError("Cannot specify both --output-dir and --output-file")

    protected_inodes, canonical_fig_inode = rg.collect_protected_inodes(
        repo_root,
        exclude_rel=rg.CANONICAL_FIGURE_REL,
    )

    if raw_output_dir is None and raw_output_file is None:
        canonical_dir = os.path.join(repo_root, "figures")
        ancestor_fd, _ident = rg.open_bound_directory(canonical_dir)
        try:
            _precheck_slot(ancestor_fd, "diagnostic.png", protected_inodes, None)
            return (
                ancestor_fd,
                (),
                "diagnostic.png",
                True,
                protected_inodes,
                canonical_fig_inode,
                os.path.join(canonical_dir, "diagnostic.png"),
            )
        except Exception:
            os.close(ancestor_fd)
            raise

    if raw_output_dir is not None:
        raw_arg = raw_output_dir
        raw_parts = tuple(p for p in raw_arg.split("/") if p and p not in (".", ".."))
        rg.reject_git_components(raw_parts, "--output-dir")
        res = rg.resolve_safe_path(raw_arg, allow_missing_tail=True, expect_dir=True)
        rg.reject_git_components(rg.path_components(res.existing_ancestor), "--output-dir")
        rg.reject_git_components(res.pending_tail, "--output-dir")
        dst_name = "diagnostic.png"
        pending_tail = res.pending_tail
        existing_dir = res.existing_ancestor
    else:
        rg.require(type(raw_output_file) is str, "--output-file must be a raw str")
        raw_arg = raw_output_file
        raw_parts = tuple(p for p in raw_arg.split("/") if p and p not in (".", ".."))
        rg.reject_git_components(raw_parts, "--output-file")
        res = rg.resolve_safe_path(raw_arg, allow_missing_tail=True, expect_dir=False)
        rg.require(not res.trailing_slash, f"--output-file must not have trailing slash: {raw_arg!r}")
        rg.require(not res.is_dir, f"--output-file points to a directory: {raw_arg!r}")
        rg.reject_git_components(rg.path_components(res.existing_ancestor), "--output-file")
        rg.reject_git_components(res.pending_tail, "--output-file")
        if res.exists:
            existing_dir = os.path.dirname(res.resolved_path) or "/"
            dst_name = os.path.basename(res.resolved_path)
            pending_tail = ()
        else:
            rg.require(len(res.pending_tail) >= 1, f"Invalid --output-file path: {raw_arg!r}")
            existing_dir = res.existing_ancestor
            pending_tail = res.pending_tail[:-1]
            dst_name = res.pending_tail[-1]

    rg.require(
        len(dst_name) > 0 and "/" not in dst_name and dst_name not in (".", "..") and not rg.is_git_component(dst_name),
        f"Invalid output filename: {dst_name!r}",
    )

    ancestor_fd, _ident = rg.open_bound_directory(existing_dir)
    try:
        inside, rel_existing = rg.is_within_directory(existing_dir, repo_root)
        if inside:
            full_rel = rel_existing + pending_tail + (dst_name,)
            norm_rel = tuple(rg.normalize_component(c) for c in full_rel)
            if norm_rel == ("figures", "diagnostic.png"):
                # Normalize canonical regeneration (including mixed-case or Unicode alias)
                # to the exact canonical figures/diagnostic.png directory and filename.
                canonical_dir = os.path.join(repo_root, "figures")
                os.close(ancestor_fd)
                ancestor_fd, _ident = rg.open_bound_directory(canonical_dir)
                _precheck_slot(ancestor_fd, "diagnostic.png", protected_inodes, None)
                return (
                    ancestor_fd,
                    (),
                    "diagnostic.png",
                    True,
                    protected_inodes,
                    canonical_fig_inode,
                    os.path.join(canonical_dir, "diagnostic.png"),
                )
            raise ValueError(
                f"Refusing to write non-canonical path inside repository: {'/'.join(full_rel)!r}"
            )

        # Strictly external output target
        if not pending_tail:
            _precheck_slot(ancestor_fd, dst_name, protected_inodes, canonical_fig_inode)

        display_dir = existing_dir if not pending_tail else os.path.join(existing_dir, *pending_tail)
        return (
            ancestor_fd,
            pending_tail,
            dst_name,
            False,
            protected_inodes,
            canonical_fig_inode,
            os.path.join(display_dir, dst_name),
        )
    except Exception:
        os.close(ancestor_fd)
        raise


def _precheck_slot(
    dir_fd: int,
    filename: str,
    protected_inodes: set[tuple[int, int]],
    forbidden_extra_inode: tuple[int, int] | None,
) -> None:
    try:
        st = os.lstat(filename, dir_fd=dir_fd)
    except FileNotFoundError:
        return
    except OSError as exc:
        raise ValueError(f"Cannot inspect target {filename!r}: {exc}") from exc
    rg.require(not stat.S_ISLNK(st.st_mode), f"Refusing to overwrite symlink: {filename!r}")
    rg.require(stat.S_ISREG(st.st_mode), f"Refusing to overwrite non-regular file: {filename!r}")
    ident = (st.st_dev, st.st_ino)
    rg.require(ident not in protected_inodes, f"Refusing to overwrite protected repo file via hardlink: {filename!r}")
    if forbidden_extra_inode is not None:
        rg.require(ident != forbidden_extra_inode, f"Refusing to overwrite canonical figure via hardlink: {filename!r}")
    rg.require(st.st_nlink == 1, f"Refusing to overwrite hardlinked file (nlink={st.st_nlink}): {filename!r}")


def run_preflight(repo_root: str, *, allow_missing_canonical_figure: bool) -> dict[str, bytes]:
    """Run full preflight checks using a single-read bytes_cache before rendering."""
    bytes_cache: dict[str, bytes] = {}
    rg.scan_repo_inventory(repo_root, allow_missing_canonical_figure=allow_missing_canonical_figure)
    rg.validate_zenodo_metadata(repo_root, bytes_cache=bytes_cache)
    rg.audit_lean_files(repo_root, bytes_cache=bytes_cache)
    rg.verify_codebook_sizes(repo_root, bytes_cache=bytes_cache)

    canonical_fig_path = os.path.join(repo_root, rg.CANONICAL_FIGURE_REL)
    if os.path.lexists(canonical_fig_path) or not allow_missing_canonical_figure:
        fig_bytes = rg.read_regular_file_bytes(
            canonical_fig_path,
            max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
            cache=bytes_cache,
            cache_key=rg.CANONICAL_FIGURE_REL,
        )
        rg.validate_png_bytes(
            fig_bytes,
            max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
            expected_size=rg.CANONICAL_FIGURE_SIZE,
            label=rg.CANONICAL_FIGURE_REL,
        )

    rg.verify_release_integrity(
        repo_root,
        bytes_cache=bytes_cache,
        allow_missing_canonical_figure=allow_missing_canonical_figure,
    )
    return bytes_cache


def _build_chunk(ctype: bytes, payload: bytes) -> bytes:
    crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
    return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)


def _make_minimal_png(
    width: int = 2,
    height: int = 2,
    bit_depth: int = 8,
    color_type: int = 2,
    raw_scanlines: bytes | None = None,
    extra_chunks_before_idat: list[bytes] | None = None,
    extra_chunks_after_idat: list[bytes] | None = None,
    trailing_bytes: bytes = b"",
    iend_payload: bytes = b"",
    zlib_trailing: bytes = b"",
) -> bytes:
    ihdr_payload = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, 0)
    if raw_scanlines is None:
        samples = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[color_type]
        row_bytes = (width * samples * bit_depth + 7) // 8
        raw_scanlines = b"".join(b"\x00" + (b"\x00" * row_bytes) for _ in range(height))
    idat_payload = zlib.compress(raw_scanlines) + zlib_trailing
    parts = [b"\x89PNG\r\n\x1a\n", _build_chunk(b"IHDR", ihdr_payload)]
    if extra_chunks_before_idat:
        parts.extend(extra_chunks_before_idat)
    parts.append(_build_chunk(b"IDAT", idat_payload))
    if extra_chunks_after_idat:
        parts.extend(extra_chunks_after_idat)
    parts.append(_build_chunk(b"IEND", iend_payload))
    if trailing_bytes:
        parts.append(trailing_bytes)
    return b"".join(parts)


def _expect_value_error(fn, label: str) -> None:
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f"Selftest failed: expected ValueError for {label}")


def run_selftest(repo_root: str) -> None:
    print("=== Running figure generator selftest suite ===")
    # 1. Valid minimal PNG & valid rendered diagnostic PNG
    valid_rgb = _make_minimal_png()
    rg.validate_png_bytes(valid_rgb, expected_size=(2, 2), label="valid_rgb")

    rendered = render_diagnostic_png_bytes()
    info = rg.validate_png_bytes(
        rendered,
        max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
        expected_size=rg.CANONICAL_FIGURE_SIZE,
        label="rendered_diagnostic",
    )
    rendered_repeat = render_diagnostic_png_bytes()
    rg.require(rendered == rendered_repeat, "Rendered PNG must be deterministic within runtime")

    # 2. Malformed PNG negative controls
    _expect_value_error(lambda: rg.validate_png_bytes(b"NOTAPNG" + valid_rgb[7:]), "bad magic")
    bad_crc = bytearray(valid_rgb)
    bad_crc[-13] ^= 0xFF
    _expect_value_error(lambda: rg.validate_png_bytes(bytes(bad_crc)), "bad CRC32")
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(extra_chunks_before_idat=[_build_chunk(b"IHDR", struct.pack(">IIBBBBB", 2, 2, 8, 2, 0, 0, 0))])),
        "duplicate IHDR",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(extra_chunks_before_idat=[_build_chunk(b"AbCd", b"123")])),
        "unknown critical chunk",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(extra_chunks_before_idat=[_build_chunk(b"1234", b"")])),
        "non-alpha chunk type",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(color_type=0, extra_chunks_before_idat=[_build_chunk(b"PLTE", b"\x00\x00\x00")])),
        "PLTE on grayscale 0",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(color_type=4, extra_chunks_before_idat=[_build_chunk(b"PLTE", b"\x00\x00\x00")])),
        "PLTE on grayscale+alpha 4",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(
            _make_minimal_png(
                bit_depth=1,
                color_type=3,
                extra_chunks_before_idat=[_build_chunk(b"PLTE", b"\x00\x00\x00" * 3)],
            )
        ),
        "PLTE > 3 * 2^bit_depth",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(
            _make_minimal_png(
                extra_chunks_after_idat=[_build_chunk(b"tEXt", b"k\x00v"), _build_chunk(b"IDAT", b"")]
            )
        ),
        "non-contiguous IDAT",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(zlib_trailing=b"\x00")),
        "zlib unused_data",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(raw_scanlines=b"\x05" + b"\x00" * 6 + b"\x00" + b"\x00" * 6)),
        "invalid scanline filter byte",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(iend_payload=b"\x00")),
        "non-empty IEND",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(_make_minimal_png(trailing_bytes=b"\x00")),
        "trailing bytes after IEND",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(
            _make_minimal_png(
                bit_depth=8,
                color_type=3,
                raw_scanlines=b"\x00\x05\x00\x00\x00\x00",
                extra_chunks_before_idat=[_build_chunk(b"PLTE", b"\x00\x00\x00\xff\xff\xff")],
            )
        ),
        "out-of-bounds palette index",
    )
    _expect_value_error(
        lambda: rg.validate_png_bytes(rendered, max_bytes=1024),
        "PNG size limit",
    )

    # 3. Output directory binding, .git blocking, hardlink/symlink/FIFO rejection, canonical alias regen
    with tempfile.TemporaryDirectory() as td:
        td_safe = rg.resolve_safe_path(td, allow_missing_tail=False, expect_dir=True).resolved_path
        ext_git = os.path.join(td_safe, ".git")
        os.mkdir(ext_git)
        ext_git_upper = os.path.join(td_safe, "sub", ".GIT")
        os.makedirs(ext_git_upper)
        ext_out = os.path.join(td_safe, "out")
        os.mkdir(ext_out)

        _expect_value_error(lambda: _bind_output_target(repo_root, ext_git, None), "existing external .git")
        _expect_value_error(lambda: _bind_output_target(repo_root, ext_git_upper, None), "existing external .GIT")
        _expect_value_error(lambda: _bind_output_target(repo_root, os.path.join(ext_git, "nested"), None), "external .git/nested")
        _expect_value_error(lambda: _bind_output_target(repo_root, os.path.join(repo_root, "codebooks"), None), "non-canonical in-repo dir")
        _expect_value_error(lambda: _bind_output_target(repo_root, None, os.path.join(repo_root, "figures", "other.png")), "non-canonical in-repo file")

        # Hardlink to protected repo file rejected
        hardlink_target = os.path.join(ext_out, "diagnostic.png")
        os.link(os.path.join(repo_root, "README.md"), hardlink_target)
        _expect_value_error(lambda: _bind_output_target(repo_root, ext_out, None), "hardlink to protected repo file")
        os.unlink(hardlink_target)

        # FIFO at destination rejected
        os.mkfifo(hardlink_target)
        _expect_value_error(lambda: _bind_output_target(repo_root, ext_out, None), "FIFO at output destination")
        os.unlink(hardlink_target)

        # Symlink at destination rejected
        os.symlink(os.path.join(repo_root, "README.md"), hardlink_target)
        _expect_value_error(lambda: _bind_output_target(repo_root, ext_out, None), "symlink at output destination")
        os.unlink(hardlink_target)

        # Canonical regeneration in isolated repo copy when canonical PNG is removed on disk,
        # invoked via mixed-case alias (FIGURES/DIAGNOSTIC.PNG)
        repo_copy = os.path.join(td_safe, "repo_copy")
        shutil.copytree(repo_root, repo_copy, symlinks=True)
        copied_fig = os.path.join(repo_copy, "figures", "diagnostic.png")
        os.unlink(copied_fig)
        rg.require(not os.path.exists(copied_fig), "copied canonical PNG should be absent")

        # Non-canonical external export MUST fail when canonical PNG is missing
        ext_fail = os.path.join(td_safe, "ext_should_not_exist")
        flags = rg.python_subprocess_flags()
        fail_proc = subprocess.run(
            [sys.executable, *flags, os.path.join(repo_copy, "figures", "make_diagnostic.py"), "--output-dir", ext_fail],
            capture_output=True,
            text=True,
        )
        rg.require(fail_proc.returncode != 0, "external render must fail when canonical PNG is missing")
        rg.require(not os.path.exists(ext_fail), "rejected render must not create output directory")

        # Explicit canonical regeneration via mixed-case alias MUST succeed and create exact canonical filename
        alias_file = os.path.join(repo_copy, "FIGURES", "DIAGNOSTIC.PNG")
        ok_proc = subprocess.run(
            [sys.executable, *flags, os.path.join(repo_copy, "figures", "make_diagnostic.py"), "--output-file", alias_file],
            capture_output=True,
            text=True,
        )
        rg.require(ok_proc.returncode == 0, f"canonical alias regen failed: {ok_proc.stderr}")
        entries = sorted(os.listdir(os.path.join(repo_copy, "figures")))
        rg.require(entries == ["diagnostic.png", "make_diagnostic.py"], f"unexpected figures entries: {entries}")

    print(
        f"  SELFTEST OK: PNG structural/Pillow suite + output safety + canonical alias regen passed "
        f"(rendered {info['bytes']:,} bytes, {info['width']}x{info['height']} mode {info['mode']})"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate and validate figures/diagnostic.png.")
    parser.add_argument("--check-only", action="store_true", help="Validate repository, shipped PNG, and in-memory render without writing.")
    parser.add_argument("--selftest", action="store_true", help="Run isolated PNG and output-safety self-tests.")
    parser.add_argument("-o", "--output-dir", type=str, default=None, help="Output directory for diagnostic.png.")
    parser.add_argument("--output-file", type=str, default=None, help="Explicit output file path.")
    parser.add_argument("--repo-root", type=str, default=None, help="Optional repository root override.")
    args = parser.parse_args()

    if args.repo_root is not None:
        repo_root = rg.resolve_safe_path(args.repo_root, allow_missing_tail=False, expect_dir=True).resolved_path
    else:
        repo_root = rg.detect_repo_root(__file__)

    if args.selftest:
        run_selftest(repo_root)
        return

    if args.check_only:
        rg.require(
            args.output_dir is None and args.output_file is None,
            "--check-only cannot be combined with --output-dir or --output-file",
        )
        bytes_cache = run_preflight(repo_root, allow_missing_canonical_figure=False)
        shipped_bytes = bytes_cache[rg.CANONICAL_FIGURE_REL]
        shipped_info = rg.validate_png_bytes(
            shipped_bytes,
            max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
            expected_size=rg.CANONICAL_FIGURE_SIZE,
            label=rg.CANONICAL_FIGURE_REL,
        )
        rendered_bytes = render_diagnostic_png_bytes()
        rendered_info = rg.validate_png_bytes(
            rendered_bytes,
            max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
            expected_size=rg.CANONICAL_FIGURE_SIZE,
            label="in_memory_render",
        )
        print(
            f"CHECK-ONLY OK: shipped {rg.CANONICAL_FIGURE_REL} "
            f"({shipped_info['bytes']:,} bytes, sha256={shipped_info['sha256'][:12]}...) "
            f"and in-memory render ({rendered_info['bytes']:,} bytes, {rendered_info['width']}x{rendered_info['height']}) verified"
        )
        return

    # Step 1: Validate & bind output directory BEFORE preflight and BEFORE rendering
    (
        ancestor_fd,
        pending_tail,
        dst_name,
        is_canonical_regen,
        protected_inodes,
        canonical_fig_inode,
        display_target,
    ) = _bind_output_target(repo_root, args.output_dir, args.output_file)

    try:
        # Step 2: Full preflight BEFORE rendering (allows missing canonical PNG only during canonical regen)
        run_preflight(repo_root, allow_missing_canonical_figure=is_canonical_regen)

        # Step 3: Render into memory & validate PNG structure + Pillow before any disk write
        png_bytes = render_diagnostic_png_bytes()
        info = rg.validate_png_bytes(
            png_bytes,
            max_bytes=rg.CANONICAL_FIGURE_MAX_BYTES,
            expected_size=rg.CANONICAL_FIGURE_SIZE,
            label="rendered_diagnostic.png",
        )

        # Step 4: Atomic dir_fd-relative mkdir + O_EXCL staging + os.replace
        written = rg.publish_bytes_via_dir_fd(
            ancestor_fd,
            pending_tail,
            dst_name,
            png_bytes,
            protected_inodes=protected_inodes,
            forbidden_extra_inode=None if is_canonical_regen else canonical_fig_inode,
        )
        pinned = rg.IMMUTABLE_RELEASE_SHA256[rg.CANONICAL_FIGURE_REL]
        match_note = "exact canonical sha256 match" if info["sha256"] == pinned else "valid PNG (font/Pillow rasterization differs from shipped bytes)"
        print(f"Wrote {display_target} ({written:,} bytes, sha256={info['sha256'][:12]}..., {match_note})")
    finally:
        os.close(ancestor_fd)


if __name__ == "__main__":
    main()
