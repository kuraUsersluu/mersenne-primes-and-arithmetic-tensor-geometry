"""Reassemble the collection from the individual PDFs with Python 3 and PyMuPDF."""

from contextlib import ExitStack
from pathlib import Path
import re

import pymupdf as pdf


PLAN = {
    "title": "Mersenne primes, residue tests and arithmetic tensor geometry",
    "file": "Zhou-papers.pdf",
    "volumes": [
        {
            "title": "I. Exact counts and power sums",
            "papers": [
                "products",
                "powers",
                "choices"
            ]
        },
        {
            "title": "II. Multiplicative orders and prime pairs",
            "papers": [
                "orders",
                "candidates",
                "residues",
                "shifts"
            ]
        },
        {
            "title": "III. Tensor restrictions and valuations",
            "papers": [
                "multiplication",
                "even",
                "series",
                "tensors",
                "grids",
                "matching"
            ]
        },
        {
            "title": "IV. Labels and compatible targets",
            "papers": [
                "heights",
                "diagonal",
                "collisions",
                "compatible"
            ]
        },
        {
            "title": "V. Approximation and recovery",
            "papers": [
                "approximation",
                "queries",
                "recovery"
            ]
        },
        {
            "title": "VI. Binary product spaces",
            "papers": [
                "square",
                "seven",
                "asymptotic"
            ]
        }
    ],
    "titles": {
        "guide": "A guide to the collection",
        "products": "Lucas--Lehmer products and exact counts of Mersenne primes in intervals",
        "powers": "Recovering the multiplicity of one from power sums on a geometric progression",
        "choices": "Adaptive choices of four power sums on powers of two",
        "orders": "Small prime divisors of multiplicative orders and prime factors of Mersenne numbers",
        "candidates": "Small prime factors of the multipliers in prime pairs of the form p, kp+1",
        "residues": "Power residues in prime pairs and weighted bounds for Mersenne divisors",
        "shifts": "Simultaneous multiplicative cosets on short intervals and avoidance of the identity class",
        "multiplication": "Subrank of multiplication in products of fields",
        "even": "Subrank in even degree and rational points on plane cubics",
        "series": "Small products of two spaces of rational functions",
        "tensors": "Fixed rational restrictions of group tensors and counts of Mersenne divisors",
        "grids": "Counting zeros from grids of nonzero residue classes",
        "matching": "Entropy of collinear tensors and the cost of detecting a split valuation",
        "heights": "Products of rational numbers of bounded height and the effect of deleting entries",
        "diagonal": "Diagonal perturbations of residue tables",
        "collisions": "Collisions in residue tables with small integer or rational labels",
        "compatible": "Simultaneous divisibility tests on short intervals of odd integers",
        "approximation": "Polynomial approximation of sums of block indicators from aggregate queries",
        "queries": "Detecting zero classes from match counts for candidate Mersenne divisors",
        "recovery": "Adaptive recovery from match counts with restricted queries",
        "square": "The dimension of a product space over the binary field",
        "seven": "The binary threshold for seven products",
        "asymptotic": "A coding bound for ordinary binary subrank"
    },
    "guide": "guide"
}


def destination(doc, names, anchor):
    """Map a named PDF destination to page number and distance from the top."""
    if not anchor:
        return 0, 0.0
    target = names[anchor]
    page = target["page"]
    if page < 0 or page >= len(doc):
        raise ValueError(f"Invalid destination {anchor}")
    y = (pdf.Point(*target["to"]) * doc[page].transformation_matrix).y
    return page, max(0.0, y - 12.0)


def resolve_link(doc, link, paper, sources, names):
    """Resolve internal and companion destinations even when their names coincide."""
    xref = link["xref"]
    action = doc.xref_get_key(xref, "A/S")[1]
    if action == "/URI":
        url = doc.xref_get_key(xref, "A/URI")[1]
        if not re.fullmatch(r"https?://[^\s]+", url):
            raise ValueError(f"Invalid web link in {paper}: {url}")
        return "web", url
    if action == "/GoToR":
        filename = doc.xref_get_key(xref, "A/F")[1]
        if not filename.endswith(".pdf") or filename[:-4] not in sources:
            raise ValueError(f"Invalid relative link in {paper}: {filename}")
        paper = filename[:-4]
        kind, anchor = doc.xref_get_key(xref, "A/D")
        if kind == "array" and re.fullmatch(r"\[\s*0\s*/Fit\s*\]", anchor):
            return paper, 0, 0.0
        if kind not in {"string", "name"}:
            raise ValueError(f"Invalid external destination in {paper}: {anchor}")
        anchor = anchor.lstrip("/")
    elif action in {"/GoTo", "null"} and "nameddest" in link:
        anchor = link["nameddest"]
    elif action in {"/GoTo", "null"} and link.get("page", -1) >= 0:
        return paper, link["page"], max(0.0, link.get("to", pdf.Point(0, 0)).y)
    else:
        raise ValueError(f"Unsupported link in {paper}: {link}")
    return paper, *destination(sources[paper], names[paper], anchor)


def page_links(page):
    links = page.get_links()
    count = sum(kind == pdf.PDF_ANNOT_LINK for _, kind, _ in page.annot_xrefs())
    if len(links) != count:
        raise ValueError(f"Unresolved link on page {page.number + 1} of {page.parent.name}")
    return links


def all_papers(plan):
    return ([plan["guide"]] if plan.get("guide") else []) + [
        paper for volume in plan["volumes"] for paper in volume["papers"]]


def collect(plan, directory):
    """Preserve each paper's local numbering, bookmarks and hyperlink targets."""
    order = all_papers(plan)
    with ExitStack() as stack:
        sources = {k: stack.enter_context(pdf.open(directory / "pdf" / (k + ".pdf"))) for k in order}
        names = {k: src.resolve_names() for k, src in sources.items()}
        book = stack.enter_context(pdf.open())
        offsets, contents, labels = {}, [], []
        index = 0
        if plan.get("guide"):
            guide = plan["guide"]
            offsets[guide] = 0
            src = sources[guide]
            labels.append({"startpage": 0, "prefix": "", "style": "r", "firstpagenum": 1})
            contents.append([1, plan["titles"][guide], 1, 0.0])
            for level, text, n, dest in src.get_toc(False):
                if "nameddest" in dest:
                    pg, y = destination(src, names[guide], dest["nameddest"])
                else:
                    pg, y = n - 1, max(0.0, dest.get("to", pdf.Point(0, 0)).y)
                contents.append([level + 1, text, pg + 1, y])
            book.insert_pdf(src, links=False, annots=False, widgets=False)
        for volume in plan["volumes"]:
            contents.append([1, volume["title"], len(book) + 1, 0.0])
            for paper in volume["papers"]:
                index += 1
                src = sources[paper]
                title = src.metadata["title"] or plan.get("titles", {}).get(paper)
                if not title:
                    raise ValueError(f"Missing title for {paper}")
                offsets[paper] = start = len(book)
                labels.append({"startpage": start, "prefix": f"{index}.", "style": "D", "firstpagenum": 1})
                contents.append([2, title, start + 1, 0.0])
                for level, text, n, dest in src.get_toc(False):
                    if "nameddest" in dest:
                        pg, y = destination(src, names[paper], dest["nameddest"])
                    else:
                        pg, y = n - 1, max(0.0, dest.get("to", pdf.Point(0, 0)).y)
                    if not 0 <= pg < len(src):
                        raise ValueError(f"Invalid bookmark in {paper}: {text}")
                    contents.append([level + 2, text, start + pg + 1, y])
                book.insert_pdf(src, links=False, annots=False, widgets=False)

        for paper, src in sources.items():
            for page in src:
                output_page = book[offsets[paper] + page.number]
                for link in page_links(page):
                    target = resolve_link(src, link, paper, sources, names)
                    if target[0] == "web":
                        output_page.insert_link({"kind": pdf.LINK_URI, "from": link["from"], "uri": target[1]})
                    else:
                        key, number, top = target
                        output_page.insert_link({"kind": pdf.LINK_GOTO, "from": link["from"],
                                                 "page": offsets[key] + number, "to": pdf.Point(0, top)})
        book.set_toc(contents, collapse=2)
        book.set_page_labels(labels)
        book.set_pagemode("UseOutlines")
        book.set_metadata({"title": plan["title"]})
        book.save(directory / plan["file"], garbage=4, deflate=True)


if __name__ == "__main__":
    collect(PLAN, Path(__file__).resolve().parents[1])
