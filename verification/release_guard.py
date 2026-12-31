"""
Shared release integrity, strict I/O, path-safety, JSON, Lean static audit,
and PNG structural validation utilities for permutation-array-records.
"""
import sys

sys.dont_write_bytecode = True

from dataclasses import dataclass
import errno
import hashlib
import io
import json
import math
import os
import re
import secrets
import stat
import struct
import unicodedata
import zlib
from typing import Any


EXPECTED_REPO_DIRS: frozenset[str] = frozenset({
    "codebooks",
    "figures",
    "lean",
    "verification",
})

EXPECTED_REPO_FILES: frozenset[str] = frozenset({
    ".gitignore",
    ".zenodo.json",
    "LICENSE",
    "README.md",
    "SHA256SUMS",
    "codebooks/M123.u16",
    "codebooks/M124.u16",
    "codebooks/M171.u16",
    "codebooks/M172.u16",
    "codebooks/M259.u16",
    "codebooks/M291.u16",
    "codebooks/M292.u16",
    "codebooks/M363.u16",
    "codebooks/M364.u16",
    "codebooks/M52.u16",
    "codebooks/M531.u16",
    "codebooks/M532.u16",
    "codebooks/M66.u16",
    "figures/diagnostic.png",
    "figures/make_diagnostic.py",
    "lean/Record52.lean",
    "lean/Record66.lean",
    "proof.md",
    "verification/clean_verifier.cpp",
    "verification/release_guard.py",
    "verification/stress_test_theorems.py",
})

EXPECTED_SHA256SUMS_FILES: frozenset[str] = frozenset(
    EXPECTED_REPO_FILES - {"SHA256SUMS"}
)

CANONICAL_FIGURE_REL = "figures/diagnostic.png"
CANONICAL_FIGURE_MAX_BYTES = 150 * 1024
CANONICAL_FIGURE_SIZE = (1800, 1340)

EXPECTED_LEAN_FILES: frozenset[str] = frozenset({
    "lean/Record52.lean",
    "lean/Record66.lean",
})

# Pinned SHA-256 digests for all immutable release files.
IMMUTABLE_RELEASE_SHA256: dict[str, str] = {
    ".gitignore": "38fd078dd4e095ca3a2a2352126307d1693c4987a12da6f3b42032c92b7d09d1",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "948f39033c9bbacb24a4cd21b676c89ab4d5581c7666e2cf7644cea8c2f959f2",
    "codebooks/M123.u16": "981724b149b49e06c082ecb1ae54c545e4c888c238e0372de872cc0423458e28",
    "codebooks/M124.u16": "5e994eebf6763869d289423ed05cf56e18c6b06d8df2dae9840bb345f9ee2787",
    "codebooks/M171.u16": "77caec581b73702a8395db0a75b997492375eadd1af1c11d1a67bb0e1bb7cdea",
    "codebooks/M172.u16": "ab433b6b1c6a6114d190cea39ee579d75060b17f1a69c7f8099b3789e71a6ac9",
    "codebooks/M259.u16": "ff24ea818a75bf6dbc3c71bbc83484ece46f06859f3cbd9e059b1bdbebab44ee",
    "codebooks/M291.u16": "55448565de2ad201f842a7aa9ec5db482dbfa329b05091fdc30da4bdb3cdfe19",
    "codebooks/M292.u16": "08e37ba8d939a693d534633734bbfa117903e6e886c2118029467e51180fd002",
    "codebooks/M363.u16": "5b86f086373340a3e5757a4937db02db67198bd21a041916e60d960264beb2dc",
    "codebooks/M364.u16": "4fdea81e0afedf595cd396dcf146e02a84e66d4583a9e2b405de0b8922103793",
    "codebooks/M52.u16": "f932fe37370912f1b13f4d1c43ca025b23e4f5d9a1ddc72f748b5e25127c9744",
    "codebooks/M531.u16": "61adde7f3aeffb7767ee09a8243c0e166ced11820c9ac2c77270c48fda42357c",
    "codebooks/M532.u16": "0c1800889b010f8eecc9c56f3eecda93dca188788878e5e8f5497b2c64ce8049",
    "codebooks/M66.u16": "6d73644eea7a5de4dacbfc30d4e2ceb7c1ea973ff8308053d719da2d108d99f4",
    "figures/diagnostic.png": "4a0011a8c136100e215a10cc8fa5ac270ddeb71ae9b481a04aa2c0d4afe48527",
    "lean/Record52.lean": "5b18f855467153ba754b29f349b0538968885dbf9ce19004afbc765e83c3115f",
    "lean/Record66.lean": "db94393dca944e8cb5a7121f71bcff977848c06a6b14576e08e9ccf694c95717",
    "proof.md": "b1612d06b768a8a9fa189844d4779104db12a3f9ef7555bc9421086b6f9b429c",
    "verification/clean_verifier.cpp": "ec33cf62d17f7ccfeace2e8917217f9ab9d38ed2fd06c6ab624b26b86ae3dd3a",
}

# (n, d, q, r, bmi_tab1, pr182, verified, pairs, lean_proved)
RECORD_ROWS: tuple[tuple[int, int, int, int, int, int, int, int, bool], ...] = (
    (52,  51,  7,  3, 260,   342,   343,   58653,    True),
    (66,  65,  8,  2, 455,   510,   512,   130816,   True),
    (123, 122, 11, 2, 738,   1326,  1331,  885115,   False),
    (124, 123, 11, 3, 744,   1326,  1329,  882456,   False),
    (171, 170, 13, 2, 1368,  2190,  2196,  2410110,  False),
    (172, 171, 13, 3, 1368,  2190,  2193,  2403528,  False),
    (259, 258, 16, 3, 3108,  4086,  4089,  8357916,  False),
    (291, 290, 17, 2, 1746,  4902,  4908,  12041778, False),
    (292, 291, 17, 3, 1752,  4902,  4905,  12027060, False),
    (363, 362, 19, 2, 2541,  6846,  6852,  23471526, False),
    (364, 363, 19, 3, 2548,  6846,  6849,  23450976, False),
    (531, 530, 23, 2, 7965,  12150, 12156, 73878090, False),
    (532, 531, 23, 3, 7965,  12150, 12153, 73841628, False),
)

FORBIDDEN_TEXT_CHARS: frozenset[str] = frozenset({
    "\x00",
    "\r",
    "\x0b",
    "\x0c",
    "\x1c",
    "\x1d",
    "\x1e",
    "\x85",
    "\u2028",
    "\u2029",
    "\ufeff",
})

DARWIN_ROOT_SYMLINK_ALLOWLIST: frozenset[str] = frozenset({"tmp", "var", "etc"})

ALLOWED_GIT_TOP_FILES: frozenset[str] = frozenset({
    "HEAD",
    "config",
    "description",
    "index",
    "packed-refs",
    "COMMIT_EDITMSG",
    "FETCH_HEAD",
    "ORIG_HEAD",
    "MERGE_HEAD",
    "MERGE_MSG",
    "MERGE_MODE",
    "AUTO_MERGE",
    "CHERRY_PICK_HEAD",
    "REVERT_HEAD",
    "shallow",
})

ALLOWED_GIT_TOP_DIRS: frozenset[str] = frozenset({
    "branches",
    "hooks",
    "info",
    "logs",
    "objects",
    "refs",
    "rr-cache",
})

ALLOWED_GIT_OBJECTS_INFO_FILES: frozenset[str] = frozenset({
    "packs",
    "alternates",
    "http-alternates",
    "commit-graph",
})

_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX2_RE = re.compile(r"^[0-9a-f]{2}$")
_HEX38_RE = re.compile(r"^[0-9a-f]{38}$")
_PACK_FILE_RE = re.compile(r"^pack-[0-9a-f]{40}\.(pack|idx|rev|bitmap|mtimes)$")
_COMMIT_GRAPH_FILE_RE = re.compile(r"^graph-[0-9a-f]{40}\.graph$")
_ORCID_RE = re.compile(r"^[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]$")
_VERSION_RE = re.compile(r"^v[0-9]+\.[0-9]+\.[0-9]+$")
_SHA256SUMS_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")
_LEAN_WITNESS_TUPLE_RE = re.compile(r"\(\s*0x[0-9a-fA-F]+\s*,\s*0x[0-9a-fA-F]+\s*,\s*0x[0-9a-fA-F]+\s*\)")

_FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\s*\.\s*ofReduceBool\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\s*\.\s*trustCompiler\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("lcProof", re.compile(r"\blcProof\b")),
    ("csimp", re.compile(r"\bcsimp\b")),
    ("dbg_trace", re.compile(r"\bdbg_trace\b")),
    ("dbgTrace", re.compile(r"\bdbgTrace\b")),
    ("unsafeCast", re.compile(r"\bunsafeCast\b")),
    ("macro", re.compile(r"\bmacro\b")),
    ("elab", re.compile(r"\belab\b")),
    ("syntax", re.compile(r"\bsyntax\b")),
    ("initialize", re.compile(r"\binitialize\b")),
    ("builtin_initialize", re.compile(r"\bbuiltin_initialize\b")),
    ("run_cmd", re.compile(r"\brun_cmd\b")),
    ("interpolated_string", re.compile(r's!"')),
)


def require(condition: bool, message: str) -> None:
    """Always-on check active regardless of Python optimization flags."""
    if not condition:
        raise ValueError(message)


def require_strict_int(value: Any, name: str) -> int:
    """Require an exact int value (rejecting bool and all other types)."""
    if type(value) is not int:
        raise ValueError(f"{name} must be an int, got {type(value).__name__}")
    return value


def python_subprocess_flags() -> list[str]:
    """Propagate -B and -O/-OO flags to child Python processes."""
    flags = ["-B"]
    if sys.flags.optimize >= 2:
        flags.append("-OO")
    elif sys.flags.optimize == 1:
        flags.append("-O")
    return flags


def normalize_component(name: str) -> str:
    """Normalize a single filename component for case/Unicode alias matching."""
    return unicodedata.normalize("NFC", name).casefold()


def is_git_component(name: str) -> bool:
    """Return True if a component matches .git under Unicode/case normalization."""
    return normalize_component(name) == ".git"


@dataclass(frozen=True)
class SafePathResolution:
    raw_path: str
    resolved_path: str
    existing_ancestor: str
    pending_tail: tuple[str, ...]
    exists: bool
    is_dir: bool
    is_reg: bool
    trailing_slash: bool


def _lstat_checked(path: str, label: str) -> os.stat_result:
    try:
        return os.lstat(path)
    except OSError as exc:
        raise ValueError(f"Cannot lstat {label} ({path!r}): {exc}") from exc


def resolve_safe_path(
    raw_path: str,
    *,
    base_dir: str | None = None,
    allow_missing_tail: bool = False,
    expect_dir: bool = False,
) -> SafePathResolution:
    """
    Resolve a raw POSIX path string component-by-component BEFORE any lexical
    collapsing. Rejects every symlink (except macOS leading /tmp, /var, /etc),
    and verifies non-symlink directory status before every '.', '..', trailing
    '/', or descent step.
    """
    if type(raw_path) is not str:
        raise ValueError("Path argument must be a raw str")
    if not raw_path:
        raise ValueError("Path argument must not be empty")
    if "\x00" in raw_path or "\r" in raw_path or "\n" in raw_path:
        raise ValueError("Path argument contains forbidden control character")

    trailing_slash = raw_path.endswith("/") and raw_path != "/"
    if raw_path.startswith("/"):
        root_st = _lstat_checked("/", "root")
        require(
            not stat.S_ISLNK(root_st.st_mode) and stat.S_ISDIR(root_st.st_mode),
            "Root path '/' must be a directory",
        )
        cur = "/"
        raw_parts = raw_path[1:].split("/")
    else:
        raw_base = os.getcwd() if base_dir is None else base_dir
        if type(raw_base) is not str or not raw_base.startswith("/"):
            raise ValueError("base_dir must be an absolute raw str")
        base_res = resolve_safe_path(raw_base, allow_missing_tail=False, expect_dir=True)
        require(base_res.is_dir, f"Base directory is not a directory: {raw_base!r}")
        cur = base_res.resolved_path
        raw_parts = raw_path.split("/")

    pending: list[str] = []
    in_missing_tail = False
    cur_st = _lstat_checked(cur, "starting directory")
    require(
        not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
        f"Starting directory is not a real directory: {cur!r}",
    )

    last_idx = len(raw_parts) - 1
    for idx, comp in enumerate(raw_parts):
        followed_by_slash = idx < last_idx
        if in_missing_tail:
            if comp == "":
                if idx == last_idx and expect_dir:
                    continue
                raise ValueError(f"Invalid empty path segment in missing tail: {raw_path!r}")
            if comp in (".", ".."):
                raise ValueError(f"Dot segment {comp!r} forbidden after missing path component: {raw_path!r}")
            pending.append(comp)
            continue

        if comp == "":
            # Consecutive '/' or trailing '/' requires current node to be a real directory.
            require(
                not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
                f"Trailing or repeated slash requires a directory: {raw_path!r}",
            )
            continue

        if comp == ".":
            require(
                not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
                f"Dot component requires a directory: {raw_path!r}",
            )
            continue

        if comp == "..":
            require(
                not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
                f"Parent traversal requires a directory: {raw_path!r}",
            )
            cur = "/" if cur == "/" else (os.path.dirname(cur) or "/")
            cur_st = _lstat_checked(cur, "parent directory")
            require(
                not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
                f"Parent component is not a real directory: {cur!r}",
            )
            continue

        # Descending from cur into comp requires cur to be a real directory.
        require(
            not stat.S_ISLNK(cur_st.st_mode) and stat.S_ISDIR(cur_st.st_mode),
            f"Cannot descend through non-directory {cur!r} in {raw_path!r}",
        )
        candidate = "/" + comp if cur == "/" else cur + "/" + comp

        try:
            cand_st = os.lstat(candidate)
        except FileNotFoundError:
            if not allow_missing_tail:
                raise ValueError(f"Path does not exist: {candidate!r}")
            in_missing_tail = True
            pending.append(comp)
            continue
        except OSError as exc:
            raise ValueError(f"Cannot lstat path component {candidate!r}: {exc}") from exc

        if stat.S_ISLNK(cand_st.st_mode):
            if (
                sys.platform == "darwin"
                and cur == "/"
                and comp in DARWIN_ROOT_SYMLINK_ALLOWLIST
            ):
                try:
                    link_target = os.readlink(candidate)
                except OSError as exc:
                    raise ValueError(f"Cannot readlink {candidate!r}: {exc}") from exc
                expected_targets = {f"private/{comp}", f"/private/{comp}"}
                require(
                    link_target in expected_targets,
                    f"Unexpected macOS root symlink target for {candidate!r}: {link_target!r}",
                )
                priv_st = _lstat_checked("/private", "/private")
                require(
                    not stat.S_ISLNK(priv_st.st_mode) and stat.S_ISDIR(priv_st.st_mode),
                    "/private must be a real directory",
                )
                mapped = f"/private/{comp}"
                mapped_st = _lstat_checked(mapped, mapped)
                require(
                    not stat.S_ISLNK(mapped_st.st_mode) and stat.S_ISDIR(mapped_st.st_mode),
                    f"{mapped!r} must be a real directory",
                )
                cur = mapped
                cur_st = mapped_st
                continue
            raise ValueError(f"Symlink component rejected: {candidate!r}")

        if followed_by_slash:
            require(
                stat.S_ISDIR(cand_st.st_mode),
                f"Non-directory component cannot precede '/': {candidate!r}",
            )

        cur = candidate
        cur_st = cand_st

    if in_missing_tail:
        if trailing_slash and not expect_dir:
            raise ValueError(f"Trailing slash not permitted for file path: {raw_path!r}")
        existing_ancestor = cur
        resolved = existing_ancestor if not pending else (
            "/" + "/".join(pending) if existing_ancestor == "/" else existing_ancestor + "/" + "/".join(pending)
        )
        return SafePathResolution(
            raw_path=raw_path,
            resolved_path=resolved,
            existing_ancestor=existing_ancestor,
            pending_tail=tuple(pending),
            exists=False,
            is_dir=False,
            is_reg=False,
            trailing_slash=trailing_slash,
        )

    is_dir = stat.S_ISDIR(cur_st.st_mode)
    is_reg = stat.S_ISREG(cur_st.st_mode)
    if trailing_slash and not is_dir:
        raise ValueError(f"Trailing slash on non-directory path: {raw_path!r}")
    if expect_dir and not is_dir:
        raise ValueError(f"Expected directory path, got non-directory: {cur!r}")

    return SafePathResolution(
        raw_path=raw_path,
        resolved_path=cur,
        existing_ancestor=cur,
        pending_tail=(),
        exists=True,
        is_dir=is_dir,
        is_reg=is_reg,
        trailing_slash=trailing_slash,
    )


def path_components(abs_path: str) -> tuple[str, ...]:
    """Split an absolute POSIX path into its non-empty components."""
    require(type(abs_path) is str and abs_path.startswith("/"), "Expected absolute POSIX path")
    if abs_path == "/":
        return ()
    return tuple(part for part in abs_path[1:].split("/") if part)


def reject_git_components(parts: tuple[str, ...] | list[str], context: str) -> None:
    """Reject any path component equal to .git under Unicode/case normalization."""
    for comp in parts:
        if is_git_component(comp):
            raise ValueError(f"{context}: forbidden .git path component {comp!r}")


def read_regular_file_bytes(
    raw_path: str,
    *,
    max_bytes: int | None = None,
    cache: dict[str, bytes] | None = None,
    cache_key: str | None = None,
) -> bytes:
    """
    Non-blocking strict regular-file reader:
    1. lstat pre-check rejecting symlinks and non-regular files (FIFOs, devices, dirs).
    2. open(O_RDONLY | O_NOFOLLOW | O_NONBLOCK) + fstat S_ISREG + (st_dev, st_ino) match.
    3. Single-read caching when cache dict is supplied.
    """
    key = raw_path if cache_key is None else cache_key
    if cache is not None and key in cache:
        data = cache[key]
        if max_bytes is not None and len(data) > max_bytes:
            raise ValueError(f"File exceeds size limit ({len(data)} > {max_bytes}): {key}")
        return data

    lst = _lstat_checked(raw_path, key)
    require(not stat.S_ISLNK(lst.st_mode), f"Symlink rejected: {key}")
    require(stat.S_ISREG(lst.st_mode), f"Non-regular file rejected: {key}")
    if max_bytes is not None and lst.st_size > max_bytes:
        raise ValueError(f"File exceeds size limit ({lst.st_size} > {max_bytes}): {key}")

    flags = os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(raw_path, flags)
    except OSError as exc:
        raise ValueError(f"Failed to open regular file {key}: {exc}") from exc

    try:
        fst = os.fstat(fd)
        require(stat.S_ISREG(fst.st_mode), f"Opened descriptor is not a regular file: {key}")
        require(
            (fst.st_dev, fst.st_ino) == (lst.st_dev, lst.st_ino),
            f"File identity changed between lstat and open: {key}",
        )
        if max_bytes is not None and fst.st_size > max_bytes:
            raise ValueError(f"File exceeds size limit ({fst.st_size} > {max_bytes}): {key}")

        chunks: list[bytes] = []
        total = 0
        while True:
            try:
                chunk = os.read(fd, 65536)
            except OSError as exc:
                if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                    raise ValueError(f"Non-blocking read would block on {key}") from exc
                raise ValueError(f"Read failed on {key}: {exc}") from exc
            if not chunk:
                break
            total += len(chunk)
            if max_bytes is not None and total > max_bytes:
                raise ValueError(f"File exceeds size limit ({total} > {max_bytes}): {key}")
            chunks.append(chunk)
        data = b"".join(chunks)
    finally:
        os.close(fd)

    if cache is not None:
        cache[key] = data
    return data


def validate_text_string(text: str, label: str) -> None:
    """Reject control/line-separator characters, BOM, and unpaired UTF-16 surrogates."""
    for ch in text:
        if ch in FORBIDDEN_TEXT_CHARS:
            raise ValueError(f"{label}: forbidden character U+{ord(ch):04X}")
        code = ord(ch)
        if 0xD800 <= code <= 0xDFFF:
            raise ValueError(f"{label}: unpaired UTF-16 surrogate U+{code:04X}")


def decode_strict_utf8_lf(
    raw: bytes,
    label: str,
    *,
    require_trailing_lf: bool = True,
) -> str:
    """Decode raw bytes as strict UTF-8 LF-only text with no BOM/CR/NUL/line-separators."""
    require(type(raw) is bytes, f"{label}: expected raw bytes")
    if raw.startswith(b"\xef\xbb\xbf") or raw.startswith(b"\xff\xfe") or raw.startswith(b"\xfe\xff"):
        raise ValueError(f"{label}: byte order mark (BOM) rejected")
    if b"\x00" in raw:
        raise ValueError(f"{label}: NUL byte rejected")
    if b"\r" in raw:
        raise ValueError(f"{label}: CR byte rejected (LF-only required)")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid UTF-8: {exc}") from exc
    validate_text_string(text, label)
    if require_trailing_lf:
        require(len(text) > 0 and text.endswith("\n"), f"{label}: missing trailing LF")
    return text


def _validate_json_tree(obj: Any, label: str) -> None:
    if obj is None or type(obj) is bool or type(obj) is int:
        return
    if type(obj) is float:
        if not math.isfinite(obj):
            raise ValueError(f"{label}: non-finite float rejected")
        if obj == 0.0 and math.copysign(1.0, obj) < 0.0:
            raise ValueError(f"{label}: negative zero float rejected")
        return
    if type(obj) is str:
        validate_text_string(obj, label)
        return
    if type(obj) is list:
        for item in obj:
            _validate_json_tree(item, label)
        return
    if type(obj) is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise ValueError(f"{label}: JSON object key must be str")
            validate_text_string(k, label)
            _validate_json_tree(v, label)
        return
    raise ValueError(f"{label}: unsupported JSON value type {type(obj).__name__}")


def parse_strict_json(
    raw: bytes,
    label: str,
    *,
    require_trailing_lf: bool = True,
) -> Any:
    """
    Single strict JSON parser rejecting BOM, CR, NUL, non-standard constants,
    duplicate keys, -0 / -0.0, float overflow/underflow, and forbidden characters.
    """
    text = decode_strict_utf8_lf(raw, label, require_trailing_lf=require_trailing_lf)

    def _reject_constant(token: str) -> Any:
        raise ValueError(f"{label}: non-standard JSON constant rejected: {token!r}")

    def _parse_int(token: str) -> int:
        if token == "-0":
            raise ValueError(f"{label}: negative zero integer '-0' rejected")
        return int(token)

    def _parse_float(token: str) -> float:
        val = float(token)
        if not math.isfinite(val):
            raise ValueError(f"{label}: float overflow rejected: {token!r}")
        if val == 0.0:
            if token.startswith("-") or math.copysign(1.0, val) < 0.0:
                raise ValueError(f"{label}: negative zero float rejected: {token!r}")
            mantissa = token.lower().split("e", 1)[0]
            if any(ch in "123456789" for ch in mantissa):
                raise ValueError(f"{label}: float underflow to zero rejected: {token!r}")
        return val

    def _pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for k, v in pairs:
            validate_text_string(k, label)
            if k in result:
                raise ValueError(f"{label}: duplicate JSON key rejected: {k!r}")
            result[k] = v
        return result

    try:
        parsed = json.loads(
            text,
            parse_constant=_reject_constant,
            parse_int=_parse_int,
            parse_float=_parse_float,
            object_pairs_hook=_pairs_hook,
        )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: invalid JSON: {exc}") from exc

    _validate_json_tree(parsed, label)
    return parsed


def dump_strict_json(obj: Any) -> str:
    """Serialize JSON strictly with allow_nan=False and trailing LF."""
    return json.dumps(obj, indent=2, ensure_ascii=True, allow_nan=False) + "\n"


def validate_orcid(orcid: str) -> None:
    """Validate ASCII ORCID syntax and ISO 7064 MOD 11-2 checksum."""
    require(type(orcid) is str, "ORCID must be a string")
    require(orcid.isascii(), "ORCID must be ASCII")
    require(_ORCID_RE.match(orcid) is not None, f"Invalid ORCID format: {orcid!r}")
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:15]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected_check = "X" if result == 10 else str(result)
    require(
        digits[15] == expected_check,
        f"Invalid ORCID checksum for {orcid!r}: expected {expected_check!r}, got {digits[15]!r}",
    )


def validate_zenodo_metadata(
    repo_root: str,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> dict[str, Any]:
    """Validate closed-schema .zenodo.json metadata and creator ORCID."""
    rel = ".zenodo.json"
    raw = read_regular_file_bytes(
        os.path.join(repo_root, rel),
        max_bytes=64 * 1024,
        cache=bytes_cache,
        cache_key=rel,
    )
    data = parse_strict_json(raw, rel, require_trailing_lf=True)
    require(type(data) is dict, ".zenodo.json top-level value must be an object")

    expected_keys = {
        "title",
        "description",
        "upload_type",
        "license",
        "version",
        "access_right",
        "language",
        "creators",
        "keywords",
    }
    require(
        set(data.keys()) == expected_keys,
        f".zenodo.json schema mismatch: got keys {sorted(data.keys())}",
    )

    title = data["title"]
    require(
        type(title) is str and title == "Permutation Array Lower-Bound Records M(n, n - 1)",
        ".zenodo.json title mismatch",
    )

    description = data["description"]
    require(
        type(description) is str and len(description.strip()) >= 40,
        ".zenodo.json description must be a substantive string",
    )
    require(
        "\u2013" not in description and "\u2014" not in description,
        ".zenodo.json description contains forbidden dash character",
    )

    upload_type = data["upload_type"]
    require(
        type(upload_type) is str and upload_type in ("dataset", "software"),
        f".zenodo.json invalid upload_type: {upload_type!r}",
    )

    require(data["license"] == "MIT", ".zenodo.json license must be 'MIT'")
    version = data["version"]
    require(
        type(version) is str and _VERSION_RE.match(version) is not None and version == "v1.0.1",
        f".zenodo.json unexpected version: {version!r}",
    )
    require(data["access_right"] == "open", ".zenodo.json access_right must be 'open'")
    require(data["language"] == "eng", ".zenodo.json language must be 'eng'")

    creators = data["creators"]
    require(type(creators) is list and len(creators) == 1, ".zenodo.json must list exactly 1 creator")
    creator = creators[0]
    require(type(creator) is dict, ".zenodo.json creator must be an object")
    require(
        set(creator.keys()) == {"name", "affiliation", "orcid"},
        f".zenodo.json creator schema mismatch: {sorted(creator.keys())}",
    )
    require(creator["name"] == "Lyle, Wayde", ".zenodo.json creator name mismatch")
    require(
        creator["affiliation"] == "Independent (Isle of Man)",
        ".zenodo.json creator affiliation mismatch",
    )
    orcid = creator["orcid"]
    validate_orcid(orcid)
    require(orcid == "0009-0002-3379-4540", ".zenodo.json creator ORCID mismatch")

    keywords = data["keywords"]
    require(type(keywords) is list and len(keywords) >= 3, ".zenodo.json keywords must be non-empty list")
    seen_kw: set[str] = set()
    for kw in keywords:
        require(type(kw) is str and len(kw.strip()) > 0 and kw == kw.strip(), ".zenodo.json invalid keyword")
        low = kw.lower()
        require(low not in seen_kw, f".zenodo.json duplicate keyword: {kw!r}")
        seen_kw.add(low)

    return data


def _validate_git_ref_name(ref_name: str, context: str) -> None:
    """Validate a git ref name per git-check-ref-format rules."""
    require(type(ref_name) is str and len(ref_name) > 0, f"{context}: empty ref name")
    require(ref_name.isascii(), f"{context}: non-ASCII ref name {ref_name!r}")
    require(ref_name.startswith("refs/"), f"{context}: ref must start with 'refs/': {ref_name!r}")
    require(not ref_name.endswith("/"), f"{context}: ref must not end with '/': {ref_name!r}")
    require("//" not in ref_name, f"{context}: ref must not contain '//': {ref_name!r}")
    require(".." not in ref_name, f"{context}: ref must not contain '..': {ref_name!r}")
    require("@{" not in ref_name, f"{context}: ref must not contain '@{{': {ref_name!r}")

    forbidden_chars = set(" ~^:?*[\\")
    for ch in ref_name:
        code = ord(ch)
        if code < 0x20 or code == 0x7F or ch in forbidden_chars:
            raise ValueError(f"{context}: invalid char {ch!r} in ref {ref_name!r}")

    parts = ref_name.split("/")
    require(len(parts) >= 2, f"{context}: ref must have multiple segments: {ref_name!r}")
    for comp in parts:
        require(len(comp) > 0, f"{context}: empty component in ref {ref_name!r}")
        require(not comp.startswith("."), f"{context}: component starts with '.' in ref {ref_name!r}")
        require(not comp.endswith("."), f"{context}: component ends with '.' in ref {ref_name!r}")
        require(not comp.endswith(".lock"), f"{context}: component ends with '.lock' in ref {ref_name!r}")


def _validate_git_ref_file_content(raw: bytes, label: str) -> None:
    text = decode_strict_utf8_lf(raw, label, require_trailing_lf=True)
    lines = text[:-1].split("\n")
    require(len(lines) == 1, f"{label}: ref file must contain exactly one line")
    line = lines[0]
    if line.startswith("ref: "):
        _validate_git_ref_name(line[5:], label)
    else:
        require(_HEX40_RE.match(line) is not None, f"{label}: invalid ref target {line!r}")


def validate_git_directory(git_dir: str) -> None:
    """
    Strictly validate a top-level .git directory:
    - non-symlink directory
    - allowlisted top-level files/dirs
    - valid HEAD and config ([core])
    - strict .git/objects/ (info allowlist, pack allowlist, 2-hex/38-hex loose objects)
    - strict .git/refs/ (every loose ref path validated with _validate_git_ref_name)
    - zero symlinks, zero non-regular files, zero unreadable subtrees, zero .py/.lean files
    """
    git_st = _lstat_checked(git_dir, ".git")
    require(
        not stat.S_ISLNK(git_st.st_mode) and stat.S_ISDIR(git_st.st_mode),
        ".git must be a real non-symlink directory",
    )

    try:
        top_entries = sorted(os.listdir(git_dir))
    except OSError as exc:
        raise ValueError(f"Cannot list .git directory: {exc}") from exc

    require("HEAD" in top_entries, ".git/HEAD is required")
    require("config" in top_entries, ".git/config is required")

    for name in top_entries:
        full = os.path.join(git_dir, name)
        st = _lstat_checked(full, f".git/{name}")
        require(not stat.S_ISLNK(st.st_mode), f"Symlink forbidden inside .git: .git/{name}")
        low = name.lower()
        require(not low.endswith(".lean") and not low.endswith(".py"), f"Source file forbidden inside .git: .git/{name}")
        if stat.S_ISDIR(st.st_mode):
            require(name in ALLOWED_GIT_TOP_DIRS, f"Unexpected top-level .git directory: .git/{name}")
        elif stat.S_ISREG(st.st_mode):
            require(name in ALLOWED_GIT_TOP_FILES, f"Unexpected top-level .git file: .git/{name}")
        else:
            raise ValueError(f"Non-regular file forbidden inside .git: .git/{name}")

    # Validate .git/HEAD
    head_raw = read_regular_file_bytes(os.path.join(git_dir, "HEAD"), max_bytes=4096)
    _validate_git_ref_file_content(head_raw, ".git/HEAD")

    # Validate .git/config contains [core]
    cfg_raw = read_regular_file_bytes(os.path.join(git_dir, "config"), max_bytes=256 * 1024)
    cfg_text = decode_strict_utf8_lf(cfg_raw, ".git/config", require_trailing_lf=False)
    has_core = any(
        line.strip() == "[core]" or line.strip().startswith("[core] ")
        for line in cfg_text.split("\n")
    )
    require(has_core, ".git/config must contain a [core] section")

    # Full recursive walk of .git with followlinks=False and strict onerror
    def _on_walk_error(exc: OSError) -> None:
        raise ValueError(f"Unreadable subtree inside .git: {exc}") from exc

    for cur_root, dirnames, filenames in os.walk(git_dir, topdown=True, onerror=_on_walk_error, followlinks=False):
        rel_dir = os.path.relpath(cur_root, git_dir).replace(os.sep, "/")
        if rel_dir == ".":
            rel_dir = ""

        # Check all directory entries via lstat before descending
        for dname in sorted(dirnames):
            full_d = os.path.join(cur_root, dname)
            rel_d = dname if not rel_dir else f"{rel_dir}/{dname}"
            dst = _lstat_checked(full_d, f".git/{rel_d}")
            require(not stat.S_ISLNK(dst.st_mode), f"Symlink directory forbidden inside .git: .git/{rel_d}")
            require(stat.S_ISDIR(dst.st_mode), f"Non-directory entry in .git: .git/{rel_d}")
            low_d = dname.lower()
            require(
                not low_d.endswith(".lean") and not low_d.endswith(".py"),
                f"Forbidden .lean/.py directory inside .git: .git/{rel_d}",
            )

            # Structural checks for objects/ and refs/ directories
            if rel_dir == "objects":
                require(
                    dname in ("info", "pack") or _HEX2_RE.match(dname) is not None,
                    f"Unexpected directory in .git/objects: .git/{rel_d}",
                )
            elif rel_dir == "objects/info":
                require(dname == "commit-graphs", f"Unexpected directory in .git/objects/info: .git/{rel_d}")
            elif rel_dir == "objects/pack":
                raise ValueError(f"Subdirectory forbidden in .git/objects/pack: .git/{rel_d}")
            elif rel_dir.startswith("objects/") and len(rel_dir.split("/")) == 2 and _HEX2_RE.match(rel_dir.split("/")[1]):
                raise ValueError(f"Subdirectory forbidden in loose object bucket: .git/{rel_d}")
            elif rel_dir == "objects/info/commit-graphs":
                raise ValueError(f"Subdirectory forbidden in commit-graphs: .git/{rel_d}")
            elif rel_dir == "refs" or rel_dir.startswith("refs/"):
                _validate_git_ref_name(rel_d, f".git/{rel_d}")

        for fname in sorted(filenames):
            full_f = os.path.join(cur_root, fname)
            rel_f = fname if not rel_dir else f"{rel_dir}/{fname}"
            fst = _lstat_checked(full_f, f".git/{rel_f}")
            require(not stat.S_ISLNK(fst.st_mode), f"Symlink file forbidden inside .git: .git/{rel_f}")
            require(stat.S_ISREG(fst.st_mode), f"Non-regular file forbidden inside .git: .git/{rel_f}")
            low_f = fname.lower()
            require(
                not low_f.endswith(".lean") and not low_f.endswith(".py"),
                f"Forbidden source file inside .git: .git/{rel_f}",
            )

            if rel_dir == "objects":
                raise ValueError(f"Unexpected file directly in .git/objects: .git/{rel_f}")
            elif rel_dir == "objects/info":
                require(
                    fname in ALLOWED_GIT_OBJECTS_INFO_FILES,
                    f"Unexpected file in .git/objects/info: .git/{rel_f}",
                )
            elif rel_dir == "objects/info/commit-graphs":
                require(
                    fname == "commit-graph-chain" or _COMMIT_GRAPH_FILE_RE.match(fname) is not None,
                    f"Unexpected file in .git/objects/info/commit-graphs: .git/{rel_f}",
                )
            elif rel_dir == "objects/pack":
                require(
                    fname == "multi-pack-index" or _PACK_FILE_RE.match(fname) is not None,
                    f"Unexpected file in .git/objects/pack: .git/{rel_f}",
                )
            elif rel_dir.startswith("objects/") and len(rel_dir.split("/")) == 2 and _HEX2_RE.match(rel_dir.split("/")[1]):
                require(
                    _HEX38_RE.match(fname) is not None,
                    f"Unexpected loose object filename: .git/{rel_f}",
                )
            elif rel_dir == "refs" or rel_dir.startswith("refs/"):
                _validate_git_ref_name(rel_f, f".git/{rel_f}")
                ref_raw = read_regular_file_bytes(full_f, max_bytes=4096)
                _validate_git_ref_file_content(ref_raw, f".git/{rel_f}")


def scan_repo_inventory(
    repo_root: str,
    *,
    allow_missing_canonical_figure: bool = False,
) -> tuple[set[str], set[str]]:
    """
    Recursively scan the ENTIRE repository tree (followlinks=False, strict
    onerror, zero directory exclusions for .lean discovery) and validate:
    - exact directory set and file set
    - zero symlinks and zero non-regular files
    - strict .git validation when .git is present
    - zero surplus .lean files/dirs anywhere in the entire tree (including .git)
    """
    root_st = _lstat_checked(repo_root, "repo_root")
    require(
        not stat.S_ISLNK(root_st.st_mode) and stat.S_ISDIR(root_st.st_mode),
        f"Repository root must be a real directory: {repo_root!r}",
    )

    found_dirs: set[str] = set()
    found_files: set[str] = set()
    discovered_lean_paths: set[str] = set()
    has_git = False

    def _on_error(exc: OSError) -> None:
        raise ValueError(f"Unreadable repository subtree: {exc}") from exc

    for cur_root, dirnames, filenames in os.walk(repo_root, topdown=True, onerror=_on_error, followlinks=False):
        rel_dir = os.path.relpath(cur_root, repo_root).replace(os.sep, "/")
        if rel_dir == ".":
            rel_dir = ""

        in_git = rel_dir == ".git" or rel_dir.startswith(".git/")

        for dname in sorted(dirnames):
            full_d = os.path.join(cur_root, dname)
            rel_d = dname if not rel_dir else f"{rel_dir}/{dname}"
            dst = _lstat_checked(full_d, rel_d)
            require(not stat.S_ISLNK(dst.st_mode), f"Symlink directory rejected: {rel_d}")
            require(stat.S_ISDIR(dst.st_mode), f"Non-directory entry rejected: {rel_d}")
            if dname.lower().endswith(".lean"):
                discovered_lean_paths.add(rel_d)
            if rel_d == ".git":
                has_git = True
            elif not in_git:
                found_dirs.add(rel_d)

        for fname in sorted(filenames):
            full_f = os.path.join(cur_root, fname)
            rel_f = fname if not rel_dir else f"{rel_dir}/{fname}"
            fst = _lstat_checked(full_f, rel_f)
            require(not stat.S_ISLNK(fst.st_mode), f"Symlink file rejected: {rel_f}")
            require(stat.S_ISREG(fst.st_mode), f"Non-regular file rejected: {rel_f}")
            if fname.lower().endswith(".lean"):
                discovered_lean_paths.add(rel_f)
            if not in_git:
                found_files.add(rel_f)

    # Check if top-level .git exists as a non-directory (file/symlink/FIFO)
    git_path = os.path.join(repo_root, ".git")
    if os.path.lexists(git_path):
        git_st = _lstat_checked(git_path, ".git")
        require(
            not stat.S_ISLNK(git_st.st_mode) and stat.S_ISDIR(git_st.st_mode),
            ".git must be a non-symlink directory",
        )
        has_git = True

    if has_git:
        validate_git_directory(git_path)

    # Zero surplus .lean files or dirs anywhere in the entire tree (including .git!)
    require(
        discovered_lean_paths == EXPECTED_LEAN_FILES,
        f"Unexpected .lean files discovered: {sorted(discovered_lean_paths ^ EXPECTED_LEAN_FILES)}",
    )

    surplus_dirs = found_dirs - EXPECTED_REPO_DIRS
    missing_dirs = EXPECTED_REPO_DIRS - found_dirs
    require(not surplus_dirs, f"Surplus repository directories: {sorted(surplus_dirs)}")
    require(not missing_dirs, f"Missing repository directories: {sorted(missing_dirs)}")

    expected_files = set(EXPECTED_REPO_FILES)
    if allow_missing_canonical_figure and CANONICAL_FIGURE_REL not in found_files:
        expected_files.discard(CANONICAL_FIGURE_REL)

    surplus_files = found_files - expected_files
    missing_files = expected_files - found_files
    require(not surplus_files, f"Surplus repository files: {sorted(surplus_files)}")
    require(not missing_files, f"Missing repository files: {sorted(missing_files)}")

    return found_dirs, found_files


def strip_lean_comments(source: str, label: str) -> str:
    """
    Strip Lean 4 nested block comments (/- ... -/) and line comments (-- ...)
    while respecting string literals ("..."). Rejects unclosed or stray block
    comment delimiters.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "/":
            raise ValueError(f"{label}: stray block comment closer '-/'")

        if ch == "-" and nxt == "-":
            # Skip line comment through end of line
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            continue

        out.append(ch)
        i += 1

    require(block_depth == 0, f"{label}: unclosed Lean block comment '/-'")
    require(not in_string, f"{label}: unclosed Lean string literal")
    return "".join(out)


def audit_lean_files(
    repo_root: str,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> None:
    """
    Static audit of all expected Lean 4 proof files:
    - strict UTF-8 LF-only decoding
    - nested comment stripping
    - rejection of forbidden axioms/tactics/backdoors
    - verification of expected theorem declarations and witness row counts
    """
    expected_specs = {
        "lean/Record52.lean": ("M52_51", 52, 343),
        "lean/Record66.lean": ("M66_65", 66, 512),
    }

    for rel, (thm_name, n_val, m_val) in sorted(expected_specs.items()):
        raw = read_regular_file_bytes(
            os.path.join(repo_root, rel),
            max_bytes=4 * 1024 * 1024,
            cache=bytes_cache,
            cache_key=rel,
        )
        text = decode_strict_utf8_lf(raw, rel, require_trailing_lf=True)
        stripped = strip_lean_comments(text, rel)
        collapsed = re.sub(r"\s+", " ", stripped)

        for tok_name, pat in _FORBIDDEN_LEAN_PATTERNS:
            if pat.search(stripped) is not None or pat.search(collapsed) is not None:
                raise ValueError(f"{rel}: forbidden Lean construct detected: {tok_name}")

        required_snippets = (
            "import Init",
            "namespace C14",
            f"abbrev X := Fin {n_val}",
            "def HasArray (m : Nat) : Prop :=",
            "theorem certify (l : List Row) (h : l.all good = true) (p : pairs l = true) : HasArray l.length := by",
            "theorem rowsOK : witness.all good = true := by decide +kernel",
            "theorem pairsOK : pairs witness = true := by decide +kernel",
            f"theorem {thm_name} : HasArray {m_val} := certify witness rowsOK pairsOK",
            f"#print axioms {thm_name}",
            "end C14",
        )
        for snippet in required_snippets:
            require(
                snippet in collapsed,
                f"{rel}: missing expected Lean declaration: {snippet!r}",
            )

        witness_count = len(_LEAN_WITNESS_TUPLE_RE.findall(stripped))
        require(
            witness_count == m_val,
            f"{rel}: witness tuple count mismatch (expected {m_val}, got {witness_count})",
        )


def verify_codebook_sizes(
    repo_root: str,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> None:
    """Verify exact binary size (2 * n * M bytes) for all 13 .u16 codebooks."""
    for n, d, q, r, bmi, pr182, verified, pairs, _is_lean in RECORD_ROWS:
        require(d == n - 1, f"Record row d != n - 1 for n={n}")
        require(n == q * q + r and r in (2, 3), f"Record row n != q^2 + r for n={n}")
        require(pairs == verified * (verified - 1) // 2, f"Pair count mismatch for n={n}")
        require(verified > pr182 > 0 and verified > bmi > 0, f"Baseline order mismatch for n={n}")

        rel = f"codebooks/M{n}.u16"
        expected_bytes = 2 * n * verified
        raw = read_regular_file_bytes(
            os.path.join(repo_root, rel),
            max_bytes=expected_bytes + 1,
            cache=bytes_cache,
            cache_key=rel,
        )
        require(
            len(raw) == expected_bytes,
            f"{rel}: byte size mismatch (expected {expected_bytes}, got {len(raw)})",
        )


def verify_release_integrity(
    repo_root: str,
    *,
    bytes_cache: dict[str, bytes] | None = None,
    allow_missing_canonical_figure: bool = False,
) -> None:
    """
    Validate SHA256SUMS (strict sorted format, exact file set, all digests)
    and pinned IMMUTABLE_RELEASE_SHA256 digests using single-read bytes_cache.
    """
    cache = {} if bytes_cache is None else bytes_cache

    sums_rel = "SHA256SUMS"
    sums_raw = read_regular_file_bytes(
        os.path.join(repo_root, sums_rel),
        max_bytes=256 * 1024,
        cache=cache,
        cache_key=sums_rel,
    )
    sums_text = decode_strict_utf8_lf(sums_raw, sums_rel, require_trailing_lf=True)
    lines = sums_text[:-1].split("\n")
    require(len(lines) > 0, "SHA256SUMS must not be empty")

    entries: dict[str, str] = {}
    ordered_paths: list[str] = []
    for idx, line in enumerate(lines, start=1):
        m = _SHA256SUMS_LINE_RE.match(line)
        require(m is not None, f"SHA256SUMS line {idx}: invalid format")
        digest, rel = m.group(1), m.group(2)
        require(_HEX64_RE.match(digest) is not None, f"SHA256SUMS line {idx}: invalid digest")
        require(
            not rel.startswith("/") and not rel.startswith("./") and ".." not in rel.split("/"),
            f"SHA256SUMS line {idx}: invalid relative path {rel!r}",
        )
        require(rel not in entries, f"SHA256SUMS duplicate path: {rel!r}")
        entries[rel] = digest
        ordered_paths.append(rel)

    require(
        ordered_paths == sorted(ordered_paths),
        "SHA256SUMS entries must be strictly sorted by path",
    )
    require(
        set(entries.keys()) == EXPECTED_SHA256SUMS_FILES,
        f"SHA256SUMS file set mismatch: {sorted(set(entries.keys()) ^ EXPECTED_SHA256SUMS_FILES)}",
    )

    # Verify every file's digest against SHA256SUMS
    canonical_fig_path = os.path.join(repo_root, CANONICAL_FIGURE_REL)
    skip_canonical = allow_missing_canonical_figure and not os.path.lexists(canonical_fig_path)

    for rel, expected_digest in entries.items():
        if skip_canonical and rel == CANONICAL_FIGURE_REL:
            continue
        raw = read_regular_file_bytes(
            os.path.join(repo_root, rel),
            cache=cache,
            cache_key=rel,
        )
        actual = hashlib.sha256(raw).hexdigest()
        require(
            actual == expected_digest,
            f"SHA256SUMS mismatch for {rel}: expected {expected_digest}, got {actual}",
        )

    # Verify pinned IMMUTABLE_RELEASE_SHA256 digests (immune to local SHA256SUMS refresh)
    for rel, pinned_digest in sorted(IMMUTABLE_RELEASE_SHA256.items()):
        require(
            entries.get(rel) == pinned_digest,
            f"SHA256SUMS entry for immutable file {rel} differs from pinned release digest",
        )
        if skip_canonical and rel == CANONICAL_FIGURE_REL:
            continue
        raw = read_regular_file_bytes(
            os.path.join(repo_root, rel),
            cache=cache,
            cache_key=rel,
        )
        actual = hashlib.sha256(raw).hexdigest()
        require(
            actual == pinned_digest,
            f"Immutable release digest mismatch for {rel}: expected {pinned_digest}, got {actual}",
        )


def collect_protected_inodes(
    repo_root: str,
    *,
    exclude_rel: str | None = None,
) -> tuple[set[tuple[int, int]], tuple[int, int] | None]:
    """
    Collect (st_dev, st_ino) for every existing file in repo_root (including
    .git/), excluding exclude_rel if specified. Returns (protected_set, excluded_id).
    """
    protected: set[tuple[int, int]] = set()
    excluded_id: tuple[int, int] | None = None

    def _on_error(exc: OSError) -> None:
        raise ValueError(f"Cannot traverse repository for inode inventory: {exc}") from exc

    for cur_root, _dirnames, filenames in os.walk(repo_root, topdown=True, onerror=_on_error, followlinks=False):
        rel_dir = os.path.relpath(cur_root, repo_root).replace(os.sep, "/")
        if rel_dir == ".":
            rel_dir = ""
        for fname in filenames:
            rel_f = fname if not rel_dir else f"{rel_dir}/{fname}"
            full_f = os.path.join(cur_root, fname)
            st = _lstat_checked(full_f, rel_f)
            ident = (st.st_dev, st.st_ino)
            if exclude_rel is not None and rel_f == exclude_rel:
                excluded_id = ident
            else:
                protected.add(ident)
    return protected, excluded_id


def is_within_directory(candidate_dir: str, root_dir: str) -> tuple[bool, tuple[str, ...]]:
    """
    Determine whether candidate_dir is equal to or contained inside root_dir
    using os.path.samefile ancestor walks (case- and Unicode-alias safe).
    Returns (is_inside, relative_components_from_root).
    """
    rel_reversed: list[str] = []
    cur = candidate_dir
    while True:
        if os.path.samefile(cur, root_dir):
            return True, tuple(reversed(rel_reversed))
        parent = os.path.dirname(cur)
        if parent == cur:
            return False, ()
        rel_reversed.append(os.path.basename(cur))
        cur = parent


def open_bound_directory(abs_dir: str) -> tuple[int, tuple[int, int]]:
    """Open an existing directory with O_RDONLY | O_DIRECTORY | O_NOFOLLOW and verify identity."""
    lst = _lstat_checked(abs_dir, abs_dir)
    require(
        not stat.S_ISLNK(lst.st_mode) and stat.S_ISDIR(lst.st_mode),
        f"Target directory is not a non-symlink directory: {abs_dir!r}",
    )
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    try:
        fd = os.open(abs_dir, flags)
    except OSError as exc:
        raise ValueError(f"Cannot bind directory {abs_dir!r}: {exc}") from exc
    try:
        fst = os.fstat(fd)
        require(stat.S_ISDIR(fst.st_mode), f"Bound descriptor is not a directory: {abs_dir!r}")
        require(
            (fst.st_dev, fst.st_ino) == (lst.st_dev, lst.st_ino),
            f"Directory identity changed during bind: {abs_dir!r}",
        )
        return fd, (fst.st_dev, fst.st_ino)
    except Exception:
        os.close(fd)
        raise


def publish_bytes_via_dir_fd(
    ancestor_fd: int,
    pending_tail: tuple[str, ...],
    dst_name: str,
    payload: bytes,
    *,
    protected_inodes: set[tuple[int, int]],
    forbidden_extra_inode: tuple[int, int] | None = None,
) -> int:
    """
    Create any pending subdirectories relative to ancestor_fd using dir_fd-only
    mkdir + open(O_RDONLY | O_DIRECTORY | O_NOFOLLOW), stage payload using
    O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, fsync, and atomically publish via
    os.replace(..., src_dir_fd=dir_fd, dst_dir_fd=dir_fd).
    Does NOT close ancestor_fd (caller owns ancestor_fd); closes any intermediate fds.
    Returns number of bytes written.
    """
    require(type(payload) is bytes, "Payload must be bytes")
    require(
        type(dst_name) is str
        and len(dst_name) > 0
        and "/" not in dst_name
        and dst_name not in (".", "..")
        and not is_git_component(dst_name),
        f"Invalid destination filename: {dst_name!r}",
    )

    cur_fd = ancestor_fd
    owned_fd: int | None = None
    try:
        for comp in pending_tail:
            require(
                len(comp) > 0
                and "/" not in comp
                and comp not in (".", "..")
                and not is_git_component(comp),
                f"Invalid pending directory component: {comp!r}",
            )
            try:
                os.mkdir(comp, 0o755, dir_fd=cur_fd)
            except FileExistsError:
                pass
            except OSError as exc:
                raise ValueError(f"Failed to create subdirectory {comp!r}: {exc}") from exc

            try:
                next_fd = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=cur_fd)
            except OSError as exc:
                raise ValueError(f"Failed to open subdirectory {comp!r}: {exc}") from exc

            fst = os.fstat(next_fd)
            if not stat.S_ISDIR(fst.st_mode):
                os.close(next_fd)
                raise ValueError(f"Subdirectory is not a directory: {comp!r}")
            if (fst.st_dev, fst.st_ino) in protected_inodes:
                os.close(next_fd)
                raise ValueError(f"Subdirectory aliases protected inode: {comp!r}")

            if owned_fd is not None:
                os.close(owned_fd)
            owned_fd = next_fd
            cur_fd = next_fd

        def _check_dst_slot() -> None:
            try:
                dst_st = os.lstat(dst_name, dir_fd=cur_fd)
            except FileNotFoundError:
                return
            except OSError as exc:
                raise ValueError(f"Cannot inspect destination {dst_name!r}: {exc}") from exc
            require(not stat.S_ISLNK(dst_st.st_mode), f"Refusing to overwrite symlink: {dst_name!r}")
            require(stat.S_ISREG(dst_st.st_mode), f"Refusing to overwrite non-regular file: {dst_name!r}")
            ident = (dst_st.st_dev, dst_st.st_ino)
            require(ident not in protected_inodes, f"Refusing to overwrite protected inode: {dst_name!r}")
            if forbidden_extra_inode is not None:
                require(ident != forbidden_extra_inode, f"Refusing to overwrite canonical inode via hardlink: {dst_name!r}")
            require(dst_st.st_nlink == 1, f"Refusing to overwrite hardlinked file (nlink={dst_st.st_nlink}): {dst_name!r}")

        _check_dst_slot()

        tmp_name = f".{dst_name}.tmp.{os.getpid()}.{secrets.token_hex(8)}"
        tmp_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
        try:
            tmp_fd = os.open(tmp_name, tmp_flags, 0o644, dir_fd=cur_fd)
        except OSError as exc:
            raise ValueError(f"Failed to create staging file {tmp_name!r}: {exc}") from exc

        published = False
        try:
            view = memoryview(payload)
            written = 0
            while written < len(payload):
                n_w = os.write(tmp_fd, view[written:])
                require(n_w > 0, "Short zero-byte write during staging")
                written += n_w
            os.fsync(tmp_fd)
            os.close(tmp_fd)
            tmp_fd = -1

            _check_dst_slot()
            os.replace(tmp_name, dst_name, src_dir_fd=cur_fd, dst_dir_fd=cur_fd)
            published = True
        finally:
            if tmp_fd >= 0:
                os.close(tmp_fd)
            if not published:
                try:
                    os.unlink(tmp_name, dir_fd=cur_fd)
                except OSError:
                    pass
        return len(payload)
    finally:
        if owned_fd is not None:
            os.close(owned_fd)


def _adam7_expected_bytes(width: int, height: int, samples_per_pixel: int, bit_depth: int) -> tuple[int, list[tuple[int, int]]]:
    """Return total decompressed byte length and (rows, row_bytes) per non-empty Adam7 pass."""
    starts_x = (0, 4, 0, 2, 0, 1, 0)
    starts_y = (0, 0, 4, 0, 2, 0, 1)
    steps_x = (8, 8, 4, 4, 2, 2, 1)
    steps_y = (8, 8, 8, 4, 4, 2, 2)
    total = 0
    passes: list[tuple[int, int]] = []
    for sx, sy, dx, dy in zip(starts_x, starts_y, steps_x, steps_y):
        pw = 0 if width <= sx else (width - sx + dx - 1) // dx
        ph = 0 if height <= sy else (height - sy + dy - 1) // dy
        if pw > 0 and ph > 0:
            row_bytes = (pw * samples_per_pixel * bit_depth + 7) // 8
            passes.append((ph, row_bytes))
            total += ph * (1 + row_bytes)
    return total, passes


def validate_png_bytes(
    data: bytes,
    *,
    max_bytes: int = CANONICAL_FIGURE_MAX_BYTES,
    expected_size: tuple[int, int] | None = None,
    label: str = "PNG",
) -> dict[str, Any]:
    """
    Strict PNG structural + Pillow validation:
    - PNG signature, size limit, [A-Za-z]{4} chunk type syntax, CRC32
    - Unique IHDR first, unknown critical chunk rejection
    - PLTE forbidden on grayscale (0, 4) and capped at 3 * (1 << bit_depth) on indexed (3)
    - Contiguous IDAT chunks, zlib eof + empty unused_data + exact scanline length & filter bytes
    - Empty IEND with zero trailing bytes
    - Pillow verify() + load() + palette index bounds
    """
    require(type(data) is bytes, f"{label}: PNG data must be bytes")
    require(len(data) <= max_bytes, f"{label}: PNG exceeds size limit ({len(data)} > {max_bytes})")
    require(len(data) >= 8 + 12 + 13 + 12, f"{label}: PNG truncated")
    require(data[:8] == b"\x89PNG\r\n\x1a\n", f"{label}: invalid PNG signature")

    legal_bit_depths = {
        0: (1, 2, 4, 8, 16),
        2: (8, 16),
        3: (1, 2, 4, 8),
        4: (8, 16),
        6: (8, 16),
    }
    samples_map = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
    known_critical = {b"IHDR", b"PLTE", b"IDAT", b"IEND"}

    pos = 8
    n_bytes = len(data)
    seen_ihdr = False
    seen_plte = False
    seen_idat = False
    idat_ended = False
    seen_iend = False

    width = 0
    height = 0
    bit_depth = 0
    color_type = 0
    interlace = 0
    palette_entries: int | None = None
    idat_parts: list[bytes] = []

    while pos < n_bytes:
        require(pos + 12 <= n_bytes, f"{label}: truncated PNG chunk header at offset {pos}")
        length = struct.unpack(">I", data[pos:pos + 4])[0]
        require(length <= 0x7FFFFFFF, f"{label}: chunk length exceeds 2^31 - 1")
        chunk_end = pos + 12 + length
        require(chunk_end <= n_bytes, f"{label}: truncated PNG chunk payload at offset {pos}")

        ctype = data[pos + 4:pos + 8]
        for b in ctype:
            is_alpha = (65 <= b <= 90) or (97 <= b <= 122)
            require(is_alpha, f"{label}: invalid chunk type bytes {ctype!r}")

        payload = data[pos + 8:pos + 8 + length]
        expected_crc = struct.unpack(">I", data[pos + 8 + length:chunk_end])[0]
        actual_crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
        require(actual_crc == expected_crc, f"{label}: CRC32 mismatch in chunk {ctype.decode('ascii')}")

        is_critical = (ctype[0] & 0x20) == 0
        if is_critical and ctype not in known_critical:
            raise ValueError(f"{label}: unknown critical PNG chunk {ctype.decode('ascii')!r}")

        if not seen_ihdr:
            require(ctype == b"IHDR", f"{label}: first PNG chunk must be IHDR, got {ctype.decode('ascii')!r}")
            require(length == 13, f"{label}: IHDR length must be 13, got {length}")
            width, height, bit_depth, color_type, compression, filter_method, interlace = struct.unpack(
                ">IIBBBBB", payload
            )
            require(0 < width <= 0x7FFFFFFF and 0 < height <= 0x7FFFFFFF, f"{label}: invalid dimensions {width}x{height}")
            require(color_type in legal_bit_depths, f"{label}: invalid color_type {color_type}")
            require(bit_depth in legal_bit_depths[color_type], f"{label}: invalid bit_depth {bit_depth} for color_type {color_type}")
            require(compression == 0, f"{label}: invalid compression method {compression}")
            require(filter_method == 0, f"{label}: invalid filter method {filter_method}")
            require(interlace in (0, 1), f"{label}: invalid interlace method {interlace}")
            seen_ihdr = True
        else:
            require(ctype != b"IHDR", f"{label}: duplicate IHDR chunk rejected")
            if ctype == b"PLTE":
                require(not seen_plte, f"{label}: duplicate PLTE chunk rejected")
                require(not seen_idat, f"{label}: PLTE chunk must precede IDAT")
                require(color_type not in (0, 4), f"{label}: PLTE chunk forbidden on grayscale color_type {color_type}")
                require(length > 0 and length % 3 == 0, f"{label}: invalid PLTE length {length}")
                palette_entries = length // 3
                require(1 <= palette_entries <= 256, f"{label}: PLTE entry count out of range: {palette_entries}")
                if color_type == 3:
                    require(
                        length <= 3 * (1 << bit_depth),
                        f"{label}: PLTE exceeds 3 * 2^bit_depth ({length} > {3 * (1 << bit_depth)})",
                    )
                seen_plte = True
            elif ctype == b"IDAT":
                require(not idat_ended, f"{label}: non-contiguous IDAT chunk rejected")
                seen_idat = True
                idat_parts.append(payload)
            else:
                if seen_idat:
                    idat_ended = True
                if ctype == b"IEND":
                    require(length == 0, f"{label}: IEND chunk must be empty, got {length} bytes")
                    require(chunk_end == n_bytes, f"{label}: trailing bytes after IEND ({n_bytes - chunk_end} bytes)")
                    seen_iend = True
                    pos = chunk_end
                    break

        pos = chunk_end

    require(seen_ihdr, f"{label}: missing IHDR")
    require(seen_idat, f"{label}: missing IDAT")
    require(seen_iend, f"{label}: missing IEND")
    if color_type == 3:
        require(seen_plte and palette_entries is not None, f"{label}: indexed PNG missing PLTE")
    if expected_size is not None:
        require((width, height) == expected_size, f"{label}: unexpected dimensions {(width, height)} != {expected_size}")

    samples = samples_map[color_type]
    if interlace == 0:
        row_bytes = (width * samples * bit_depth + 7) // 8
        expected_raw_len = height * (1 + row_bytes)
        passes = [(height, row_bytes)]
    else:
        expected_raw_len, passes = _adam7_expected_bytes(width, height, samples, bit_depth)

    decompressor = zlib.decompressobj()
    try:
        raw_stream = decompressor.decompress(b"".join(idat_parts), expected_raw_len + 1)
    except zlib.error as exc:
        raise ValueError(f"{label}: zlib decompression failed: {exc}") from exc

    require(decompressor.eof, f"{label}: zlib stream did not reach EOF")
    require(decompressor.unused_data == b"", f"{label}: zlib stream has trailing unused_data")
    require(decompressor.unconsumed_tail == b"", f"{label}: zlib stream exceeds expected scanline length")
    require(
        len(raw_stream) == expected_raw_len,
        f"{label}: decompressed scanline length mismatch ({len(raw_stream)} != {expected_raw_len})",
    )

    offset = 0
    for pass_rows, pass_row_bytes in passes:
        stride = 1 + pass_row_bytes
        for _ in range(pass_rows):
            flt = raw_stream[offset]
            if flt > 4:
                raise ValueError(f"{label}: invalid PNG scanline filter byte {flt}")
            offset += stride
    require(offset == expected_raw_len, f"{label}: scanline walk length mismatch")

    # Pillow verification: verify() + load() + palette index bounds
    from PIL import Image

    try:
        with Image.open(io.BytesIO(data)) as im_v:
            im_v.verify()
    except Exception as exc:
        raise ValueError(f"{label}: Pillow verify() failed: {exc}") from exc

    try:
        with Image.open(io.BytesIO(data)) as im:
            im.load()
            require(im.size == (width, height), f"{label}: Pillow size mismatch {im.size} != {(width, height)}")
            mode = im.mode
            if color_type == 3:
                require(palette_entries is not None, f"{label}: missing palette entries")
                extrema = im.getextrema()
                require(
                    type(extrema) is tuple and len(extrema) == 2 and type(extrema[1]) is int,
                    f"{label}: invalid indexed extrema {extrema!r}",
                )
                require(
                    0 <= extrema[0] and extrema[1] < palette_entries,
                    f"{label}: palette index out of bounds (max={extrema[1]}, entries={palette_entries})",
                )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: Pillow load() failed: {exc}") from exc

    return {
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
        "interlace": interlace,
        "palette_entries": palette_entries,
        "mode": mode,
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def detect_repo_root(script_file: str) -> str:
    """Resolve repository root safely from a script one directory below root."""
    res = resolve_safe_path(os.path.abspath(script_file), allow_missing_tail=False, expect_dir=False)
    require(res.is_reg, f"Script path is not a regular file: {script_file!r}")
    parent = os.path.dirname(res.resolved_path)
    root = os.path.dirname(parent)
    root_res = resolve_safe_path(root, allow_missing_tail=False, expect_dir=True)
    return root_res.resolved_path
