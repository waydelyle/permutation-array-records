#!/usr/bin/env python3
"""
Generate figures/diagnostic.png summarizing all 13 verified permutation array
records M(n, n-1), gains over tomato414941/truth-mines PR #182 and
Bereg, Miah & Islam (arXiv:2612.06826, Table 1), both infinite-family
prime-power theorems, and verification receipts.

Requires Pillow and Arial or Liberation Sans.
"""
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROWS = [
    # (n, d, q, r, bmi_tab1, pr182, verified, pairs, lean_proved)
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
]


def load_font(size: int, bold: bool = False) -> ImageFont.FreeTypeFont:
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


def main() -> None:
    W, H = 1800, 1340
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

    def text(x, y, s, size=26, color=ink, bold=False, anchor="lm"):
        draw.text((x, y), str(s), font=load_font(size, bold), fill=color, anchor=anchor)

    def hline(y, width=2, color=rule, x0=60, x1=W - 60):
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

    out_path = Path(__file__).resolve().parent / "diagnostic.png"
    # Quantize to 64 adaptive colors so file stays crisp and well under 150 KB
    im_q = im.quantize(colors=64, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
    im_q.save(out_path, format="PNG", optimize=True, dpi=(300, 300))
    sz = out_path.stat().st_size
    print(f"Wrote {out_path} ({sz:,} bytes)")
    if sz > 150 * 1024:
        raise RuntimeError(f"diagnostic.png exceeds 150 KB limit: {sz} bytes")


if __name__ == "__main__":
    main()
