"""Verify an unmodified distribution. Only the Python 3.10+ standard library is needed."""
import base64
import collections
import csv
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit
import xml.etree.ElementTree as ET
import zipfile

if not __debug__:
    raise SystemExit("Run Python without -O.")
ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "Lean"


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def rows(path):
    with (ROOT / path).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def jsdata(path, prefix):
    raw = read(path).strip()
    assert raw.startswith(prefix) and raw.endswith(";"), path
    return json.loads(raw[len(prefix):-1])


def integrity():
    count = 0
    for line in read("SHA256SUMS").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        assert path.is_relative_to(ROOT) and path.is_file(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        count += 1
        if name.endswith(".zip"):
            with zipfile.ZipFile(path) as z:
                assert z.testzip() is None, name
    print(f"Verified the SHA-256 digests of {count:,} distributed files.", flush=True)


class Links(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.links = []
        self.ids = set()
        self.feed(read(path))
        self.close()

    def handle_starttag(self, tag, attrs):
        data = dict(attrs)
        if "id" in data:
            self.ids.add(data["id"])
        for attr in ("src", "href"):
            if attr in data:
                self.links.append(data[attr])


def check_site():
    catalog = jsdata("assets/catalog.js", "window.PREDICTORS=")
    sources = jsdata("assets/sources.js", "window.LEAN_SOURCES=")
    coverage = json.loads(read("Lean/Coverage.json"))
    for field in ("declarations", "summary"):
        assert catalog[field] == coverage[field]
    records = catalog["results"]
    nums = {r["no"] for r in records}
    assert len(records) == len(nums) == 74
    assert collections.Counter(r["origin"] for r in records) == {"predictor": 24, "control": 17, "written": 33}
    assert collections.Counter(r["kind"] for r in records) == {"Theorem": 40, "Proposition": 15, "Corollary": 15, "Lemma": 4}
    for path, code in sources.items():
        assert read(LEAN / path) == code, path
    declarations = catalog["declarations"]
    assert len(declarations) == 669
    for decl in declarations.values():
        ln = sources[decl["file"]].splitlines()[decl["line"] - 1]
        assert decl["name"].split(".")[-1] in ln, decl["name"]
    pairs = []
    routes = set()
    for r, original, table in zip(records, coverage["results"], rows("Results.csv"), strict=True):
        for k in ("no", "heading", "tex", "line", "page", "label", "lean", "definitions",
                  "status", "reviewkeys", "evidence"):
            assert r[k] == original[k], (r["no"], k)
        assert r["no"] == table["Result"] and int(table["Page"]) == r["page"]
        assert r["summary"] == table["Reading note"] and r["heading"] == table["Heading"]
        assert set(r["refs"]) <= nums
        assert all(d["file"] in sources for d in r["definitions"])
        assert all(1 <= r[key][1] <= 131 for key in ("proof", "guide") if key in r)
        for k in r["lean"]:
            d = declarations[k]
            pairs.append([r["no"], str(r["page"]), r["label"], r["status"], k,
                          "Lean/" + d["file"], str(d["line"]), d["type"]])
        routes.update(a[1] for a in r["labs"])
        svg = ET.parse(ROOT / "statements" / (r["no"] + ".svg")).getroot()
        assert svg.tag.endswith("svg") and svg.get("viewBox")
        for el in svg.iter():
            assert not el.tag.endswith("script")
            assert all(v.startswith("#") for k, v in el.attrib.items() if k.endswith("href"))
    assert len(pairs) == 704 and [list(row.values()) for row in rows("Proofs.csv")] == pairs
    assert set(f.stem for f in (ROOT / "statements").glob("*.svg")) == nums
    print(f"Map matches all {len(nums)} statements, {len(pairs)} references and {len(sources)} source files.")

    pages = {path: Links(path) for path in ROOT.rglob("*.html")}
    choice = re.search(r'id="choose".*?</select>', read("lab/index.html"), re.S)[0]
    topics = set(re.findall(r'<option value="([a-z]+)"', choice)) - {"data"}
    assert len(topics) == 28
    assert topics == {x.split("#experiment/")[1] for x in routes if "#experiment/" in x}
    assert len(routes) == 38

    def check_link(origin, href):
        url = urlsplit(href)
        if url.scheme or url.netloc:
            return
        target = (origin.parent / unquote(url.path)).resolve() if url.path else origin
        assert target.is_relative_to(ROOT) and target.exists(), (origin.name, href)
        frag = url.fragment
        if frag.startswith("page="):
            assert 1 <= int(frag[5:]) <= 131
        if target == ROOT / "index.html" and frag.startswith("r="):
            assert frag[2:].split("&")[0] in nums, href
        if target == ROOT / "lab/index.html" and frag.startswith("experiment/"):
            assert frag[11:] in topics | {"data"}, href
        if target == ROOT / "lab/predictors.html" and frag:
            assert frag in pages[target].ids, href
        if target == ROOT / "lab/control.html" and frag:
            assert frag in {"timing", "gain", "sim", "sim/1", "sim/2", "sim/3"}, href

    for path, page in pages.items():
        for link in page.links:
            check_link(path, link)
    for link in routes:
        check_link(ROOT / "index.html", link)
    data = jsdata("lab/data.js", "const labData = ")
    assert base64.b64decode(data["peakCSV"]) == (ROOT / "checks/bounds.csv").read_bytes()
    assert len(data["types"]) == 43
    types = {x["declaration"]: [x["root"] + "/" + x["module"] + ".lean", x["statement"]]
             for x in rows("Lean/Statements.csv")}
    for name, info in data["types"].items():
        assert types[name] == info, name
    for card in data["cards"]:
        assert (card["key"],card["no"],card["page"]) in {(r["label"],r["no"],r["page"]) for r in records}
    print(f"Validated {len(topics)} laboratory topics, {len(routes)} experiment links, "
          "43 Lean types and all 2,048 numerical intervals.")


if __name__ == "__main__":
    integrity()
    subprocess.run([sys.executable, "-B", "-X", "utf8", "validate.py"], cwd=LEAN, check=True)
    check_site()
    print("Release checks passed. For a fresh Lean build, see Lean/README.md.")
