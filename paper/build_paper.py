import re
import sys
from docx import Document
from docx.shared import Pt, Cm, RGBColor
from docx.enum.text import WD_ALIGN_PARAGRAPH
from docx.oxml import OxmlElement
from docx.oxml.ns import qn

SRC = sys.argv[1]
OUT_DOCX = sys.argv[2]
OUT_TEX = sys.argv[3]
FONT = "Times New Roman"


def new_doc():
    doc = Document()
    d = doc.styles.element.find(qn("w:docDefaults")).find(qn("w:rPrDefault")).find(qn("w:rPr")).find(qn("w:rFonts"))
    for a in list(d.attrib):
        del d.attrib[a]
    for a in ("ascii", "hAnsi", "eastAsia", "cs"):
        d.set(qn(f"w:{a}"), FONT)
    for s in doc.styles:
        rpr = s.element.find(qn("w:rPr"))
        if rpr is None:
            continue
        for tag in ("w:rFonts", "w:color"):
            old = rpr.find(qn(tag))
            if old is not None:
                rpr.remove(old)
        f = OxmlElement("w:rFonts")
        for a in ("ascii", "hAnsi", "eastAsia", "cs"):
            f.set(qn(f"w:{a}"), FONT)
        rpr.insert(0, f)
    n = doc.styles["Normal"]
    n.font.name, n.font.size, n.paragraph_format.line_spacing = FONT, Pt(10), 1.5
    n.font.color.rgb = RGBColor(0, 0, 0)
    for lvl in (1, 2):
        h = doc.styles[f"Heading {lvl}"]
        h.font.name, h.font.size, h.font.bold, h.font.italic = FONT, Pt(10), True, False
        h.font.color.rgb = RGBColor(0, 0, 0)
    sec = doc.sections[0]
    sec.page_width, sec.page_height = Cm(21.59), Cm(27.94)
    for side in ("left_margin", "right_margin", "top_margin", "bottom_margin"):
        setattr(sec, side, Cm(2.05))
    return doc


def three_rules(t):
    def rule(parent, tag, edges, sz):
        b = OxmlElement(tag)
        for e in edges:
            x = OxmlElement(f"w:{e}")
            for k, v in (("val", "single"), ("sz", str(sz)), ("space", "0"), ("color", "000000")):
                x.set(qn(f"w:{k}"), v)
            b.append(x)
        parent.append(b)
    rule(t._tbl.tblPr, "w:tblBorders", ("top", "bottom"), 12)
    for c in t.rows[0].cells:
        rule(c._tc.get_or_add_tcPr(), "w:tcBorders", ("bottom",), 6)


def add_par(doc, text, bold_prefix=None, size=10, bold=False, align=None):
    p = doc.add_paragraph()
    if bold_prefix and text.startswith(bold_prefix):
        r = p.add_run(bold_prefix)
        r.bold = True
        r.font.size = Pt(size)
        text = text[len(bold_prefix):]
    r = p.add_run(text)
    r.bold = bold
    r.font.size = Pt(size)
    if align:
        p.alignment = align
    return p


lines = open(SRC, encoding="utf-8").read().splitlines()
blocks, cur = [], []
for ln in lines:
    if ln.strip() == "":
        if cur:
            blocks.append(cur)
            cur = []
    else:
        cur.append(ln)
if cur:
    blocks.append(cur)

doc = new_doc()
tex = []
UNI = {"φ": r"\varphi", "θ": r"\theta", "ε": r"\varepsilon", "δ": r"\delta", "κ": r"\kappa", "ν": r"\nu", "α": r"\alpha",
       "≤": r"\le", "≥": r"\ge", "≠": r"\ne", "≈": r"\approx", "·": r"\cdot", "∞": r"\infty", "−": "-", "′": "'", "₀": "_0", "²": "^2"}


MATHMAP = {"φ": r"\varphi ", "θ": r"\theta ", "ε": r"\varepsilon ", "δ": r"\delta ", "κ": r"\kappa ", "ν": r"\nu ", "α": r"\alpha ",
           "≤": r"\le ", "≥": r"\ge ", "≠": r"\ne ", "≈": r"\approx ", "·": r"\cdot ", "∞": r"\infty ", "−": "-", "′": "'", "₀": "_0", "²": "^2"}
SUBS = {"D_k": "D_k", "δ_k": "\\delta_k", "δ_max": "\\delta_{\\max}", "w_k": "w_k", "P_y": "P_y", "H_2F": "H_{2F}", "H_MON": "H_{\\mathrm{MON}}",
        "H_J": "H_J", "d_crit": "d_{\\mathrm{crit}}", "α_H": "\\alpha_H", "W_H": "W_H"}
VARS = set("V R U Q x y n s t v k D Z C q p d e f r T c".split()) | {"V′", "Q′", "n′", "e′", "φ", "θ", "δ", "ε", "κ", "ν"}


def latexify(m):
    out = []
    for ch in m:
        out.append(MATHMAP.get(ch, ch))
    t = "".join(out)
    for a, b in SUBS.items():
        a2 = "".join(MATHMAP.get(c, c) for c in a)
        t = t.replace(a2, b)
    t = t.replace("limsup", "\\limsup ").replace("liminf", "\\liminf ")
    return "$" + t + "$"


FUNC = re.compile(r"(?<![A-Za-z0-9_])(?:[A-Za-zφθναδ](?:_[A-Za-z0-9]+)?′?₀?)\((?:[^()]|\([^()]*\))*\)")
SUBTOK = re.compile(r"(?<![A-Za-z0-9])(?:" + "|".join(sorted((re.escape(k) for k in SUBS), key=len, reverse=True)) + r")(?![A-Za-z0-9])")
LIM = re.compile(r"\b(limsup|liminf)\b")


def tex_escape(s):
    spans = []

    def keep(txt):
        spans.append(txt)
        return "\x00%d\x00" % (len(spans) - 1)

    s = re.sub(r"10([⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+)", lambda m: keep("$10^{" + m.group(1).translate(str.maketrans("⁻⁰¹²³⁴⁵⁶⁷⁸⁹", "-0123456789")) + "}$"), s)
    s = FUNC.sub(lambda m: keep(latexify(m.group(0))) if not re.match(r"^(R[0-9]|Section|Table|Theorem|E417)", m.group(0)) else m.group(0), s)
    s = SUBTOK.sub(lambda m: keep(latexify(m.group(0))), s)
    s = LIM.sub(lambda m: keep("$\\" + m.group(1) + "$"), s)
    tokens = re.split(r"(\s+|[,.;:()\[\]/<>=+])", s)
    for i, tok in enumerate(tokens):
        if tok in VARS:
            tokens[i] = keep(latexify(tok))
    s = "".join(tokens)
    s = s.replace("\\", r"\textbackslash{}")
    for a, b in (("&", r"\&"), ("%", r"\%"), ("#", r"\#"), ("_", r"\_"), ("$", r"\$")):
        s = s.replace(a, b)
    out = []
    for ch in s:
        out.append("$" + MATHMAP[ch].strip() + "$" if ch in MATHMAP else ch)
    s = "".join(out)
    s = re.sub("\x00(\\d+)\x00", lambda m: spans[int(m.group(1))], s)
    return s


in_refs = False
for b in blocks:
    first = b[0]
    if first.startswith("# "):
        add_par(doc, first[2:], size=12, bold=True)
        tex.append(r"\title{" + tex_escape(first[2:]) + "}")
        continue
    if first.startswith("## "):
        h = first[3:]
        doc.add_heading(h, level=1)
        in_refs = h == "References"
        if h == "Abstract":
            tex.append(r"\begin{abstract}")
            tex.append("%ABSTRACT%")
        else:
            tex.append((r"\section*{" if h in ("Acknowledgements", "References") else r"\section{") + tex_escape(re.sub(r"^\d+\. ", "", h)) + "}")
        continue
    if first.startswith("|"):
        rows = [[c.strip() for c in r.strip("|").split("|")] for r in b if not re.match(r"^\|[-| ]+\|$", r)]
        t = doc.add_table(rows=len(rows), cols=len(rows[0]))
        for i, r in enumerate(rows):
            for j, c in enumerate(r):
                cell = t.cell(i, j)
                cell.text = ""
                run = cell.paragraphs[0].add_run(c)
                run.font.size = Pt(10)
                run.bold = i == 0
                cell.paragraphs[0].paragraph_format.line_spacing = 1.0
        three_rules(t)
        doc.add_paragraph()
        n = len(rows[0])
        cols = "l" + ("p{%.1fcm}" % (13.0 / (n - 1))) * (n - 1) if n <= 3 else "l" * n
        tex.append(r"\begin{center}\small\begin{tabular}{" + cols + r"}\hline")
        for i, r in enumerate(rows):
            tex.append(" & ".join(tex_escape(c) for c in r) + r" \\" + (r"\hline" if i == 0 else ""))
        tex.append(r"\hline\end{tabular}\end{center}")
        continue
    text = " ".join(b)
    m = re.match(r"^(Table \d+) ", text)
    if m and len(b) == 1 and not text.endswith("."):
        add_par(doc, text, bold_prefix=m.group(1))
        tex.append(r"\noindent\textbf{" + m.group(1) + "} " + tex_escape(text[len(m.group(1)) + 1:]) + r"\par")
        continue
    m = re.match(r"^((Theorem \d+|Conjecture E417\(ε\)|Hypothesis FCM)( \([^)]*\))?\.)", text)
    if m:
        add_par(doc, text, bold_prefix=m.group(1))
        tex.append(r"\medskip\noindent\textbf{" + tex_escape(m.group(1)) + "} " + tex_escape(text[len(m.group(1)):]) + r"\par\medskip")
        continue
    if in_refs:
        for r in b:
            add_par(doc, r)
        tex.append(r"\begin{enumerate}\small")
        for r in b:
            tex.append(r"\item " + tex_escape(re.sub(r"^\d+\. ", "", r)))
        tex.append(r"\end{enumerate}")
        continue
    add_par(doc, text)
    tex.append(tex_escape(text))
    tex.append("")

core = doc.core_properties
core.author, core.title, core.comments, core.keywords = "Samyak Sharma", "Erdős Problem #417", "", ""
doc.save(OUT_DOCX)

body = "\n".join(tex)
title = re.search(r"\\title\{.*\}", body).group(0)
body = body.replace(title + "\n", "")
body = body.replace("Samyak Sharma\n\n", "", 1)
parts = body.split("%ABSTRACT%")
pre, rest = parts[0], parts[1]
abs_end = rest.index(r"\section{")
abstract, rest = rest[:abs_end], rest[abs_end:]
pre = re.sub(r"^Draft of.*?\n\n", "", pre.split(r"\begin{abstract}")[0].strip() + "\n", flags=re.S)
doc_tex = r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern,amsmath,amssymb,geometry}
\geometry{margin=2.5cm}
""" + title + r"""
\author{Samyak Sharma}
\date{January 2027}
\begin{document}
\maketitle
\begin{abstract}
""" + abstract.strip() + r"""
\end{abstract}
""" + rest + "\n\\end{document}\n"
open(OUT_TEX, "w", encoding="utf-8").write(doc_tex)
print("wrote", OUT_DOCX, OUT_TEX)
