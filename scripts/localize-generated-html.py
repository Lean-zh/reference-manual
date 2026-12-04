#!/usr/bin/env python3
"""Localize generated browser UI for translated reference-manual chapters.

Verso's declaration hovers are stored in a site-wide JSON table.  To avoid
changing untranslated chapters, translated pages are redirected to cloned
hover entries.  API cards contribute their translated bodies to the clones;
incidental references retain signatures without importing English prose.
"""

from __future__ import annotations

import argparse
import html
import json
import re
from html.parser import HTMLParser
from pathlib import Path

TARGET_PAGES = (
    "Attributes/index.html",
    "Axioms/index.html",
    "Type-Classes/Basic-Classes/index.html",
    "Type-Classes/Class-Declarations/index.html",
    "Type-Classes/Deriving-Instances/index.html",
    "Type-Classes/Instance-Declarations/index.html",
    "Type-Classes/Instance-Synthesis/index.html",
    "Type-Classes/index.html",
    "Coercions/index.html",
    "Coercions/Coercion-Insertion/index.html",
    "Coercions/Coercing-Between-Types/index.html",
    "Coercions/Coercing-to-Sorts/index.html",
    "Coercions/Coercing-to-Function-Types/index.html",
    "Coercions/Implementation-Details/index.html",
    "Run-Time-Code/index.html",
    "Run-Time-Code/Boxing/index.html",
    "Run-Time-Code/Reference-Counting/index.html",
    "Run-Time-Code/Multi-Threaded-Execution/index.html",
    "Run-Time-Code/Foreign-Function-Interface/index.html",
    "Terms/index.html",
    "Terms/Identifiers/index.html",
    "Terms/Function-Types/index.html",
    "Terms/Functions/index.html",
    "Terms/Function-Application/index.html",
    "Terms/Numeric-Literals/index.html",
    "Terms/Structures-and-Constructors/index.html",
    "Terms/Conditionals/index.html",
    "Terms/Pattern-Matching/index.html",
    "Terms/Holes/index.html",
    "Terms/Type-Ascription/index.html",
    "Terms/Quotation-and-Antiquotation/index.html",
    "Terms/do--Notation/index.html",
    "Terms/Proofs/index.html",
    "Tactic-Proofs/index.html",
    "Tactic-Proofs/Reading-Proof-States/index.html",
    "Tactic-Proofs/Running-Tactics/index.html",
    "Tactic-Proofs/Naming-Bound-Variables/index.html",
    "Tactic-Proofs/The-Tactic-Language/index.html",
    "Tactic-Proofs/Options/index.html",
    "Tactic-Proofs/Tactic-Reference/index.html",
    "Tactic-Proofs/Targeted-Rewriting-with--conv/index.html",
    "Tactic-Proofs/Custom-Tactics/index.html",
    "Functors___-Monads-and--do--Notation/index.html",
    "Functors___-Monads-and--do--Notation/Laws/index.html",
    "Functors___-Monads-and--do--Notation/Lifting-Monads/index.html",
    "Functors___-Monads-and--do--Notation/Syntax/index.html",
    "Functors___-Monads-and--do--Notation/API-Reference/index.html",
    "Functors___-Monads-and--do--Notation/Varieties-of-Monads/index.html",
    "IO/index.html",
    "IO/Logical-Model/index.html",
    "IO/Control-Structures/index.html",
    "IO/Console-Output/index.html",
    "IO/Mutable-References/index.html",
    "IO/Files___-File-Handles___-and-Streams/index.html",
    "IO/System-and-Platform-Information/index.html",
    "IO/Environment-Variables/index.html",
    "IO/Timing/index.html",
    "IO/Processes/index.html",
    "IO/Random-Numbers/index.html",
    "IO/Tasks-and-Threads/index.html",
    "Iterators/index.html",
    "Iterators/Run-Time-Considerations/index.html",
    "Iterators/Iterator-Definitions/index.html",
    "Iterators/Consuming-Iterators/index.html",
    "Iterators/Iterator-Combinators/index.html",
    "Iterators/Reasoning-About-Iterators/index.html",
    "Basic-Propositions/index.html",
    "Basic-Propositions/Truth/index.html",
    "Basic-Propositions/Logical-Connectives/index.html",
    "Basic-Propositions/Quantifiers/index.html",
    "Basic-Propositions/Propositional-Equality/index.html",
    "Basic-Types/index.html",
    "Basic-Types/Booleans/index.html",
    "Basic-Types/The-Empty-Type/index.html",
    "Basic-Types/The-Unit-Type/index.html",
    "Basic-Types/Natural-Numbers/index.html",
    "Basic-Types/Integers/index.html",
    "Basic-Types/Fixed-Precision-Integers/index.html",
    "Basic-Types/Floating-Point-Numbers/index.html",
    "Basic-Types/Characters/index.html",
    "Basic-Types/Strings/index.html",
    "Basic-Types/Optional-Values/index.html",
    "Basic-Types/Sum-Types/index.html",
    "Basic-Types/Tuples/index.html",
    "Basic-Types/Subtypes/index.html",
    "Basic-Types/Finite-Natural-Numbers/index.html",
    "Basic-Types/Arrays/index.html",
    "Basic-Types/Byte-Arrays/index.html",
    "Basic-Types/Linked-Lists/index.html",
    "Basic-Types/Ranges/index.html",
    "Basic-Types/Bitvectors/index.html",
    "Basic-Types/Lazy-Computations/index.html",
    "Basic-Types/Maps-and-Sets/index.html",
    "ValidatingProofs/index.html",
    "Error-Explanations/index.html",
    "Error-Explanations/About___--ctorResultingTypeMismatch/index.html",
    "Error-Explanations/About___--dependsOnNoncomputable/index.html",
    "Error-Explanations/About___--inductionWithNoAlts/index.html",
    "Error-Explanations/About___--inductiveParamMismatch/index.html",
    "Error-Explanations/About___--inductiveParamMissing/index.html",
    "Error-Explanations/About___--inferBinderTypeFailed/index.html",
    "Error-Explanations/About___--inferDefTypeFailed/index.html",
    "Error-Explanations/About___--invalidDottedIdent/index.html",
    "Error-Explanations/About___--invalidField/index.html",
    "Error-Explanations/About___--projNonPropFromProp/index.html",
    "Error-Explanations/About___--propRecLargeElim/index.html",
    "Error-Explanations/About___--redundantMatchAlt/index.html",
    "Error-Explanations/About___--synthInstanceFailed/index.html",
    "Error-Explanations/About___--unknownIdentifier/index.html",
    "platforms/index.html",
    "Notations-and-Macros/index.html",
    "Notations-and-Macros/Custom-Operators/index.html",
    "Notations-and-Macros/Precedence/index.html",
    "Notations-and-Macros/Notations/index.html",
    "Notations-and-Macros/Defining-New-Syntax/index.html",
    "Notations-and-Macros/Macros/index.html",
    "Notations-and-Macros/Elaborators/index.html",
    "Notations-and-Macros/Extending--do--Notation/index.html",
    "Notations-and-Macros/Extending-Lean___s-Output/index.html",
    "Build-Tools-and-Distribution/index.html",
    "Build-Tools-and-Distribution/Lake/index.html",
    "Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/index.html",
    "releases/index.html",
    "releases/v4.0.0-m1/index.html",
    "releases/v4.0.0-m2/index.html",
    "releases/v4.0.0-m3/index.html",
    "releases/v4.0.0-m4/index.html",
    "releases/v4.0.0-m5/index.html",
    "releases/v4.0.0/index.html",
    "releases/v4.1.0/index.html",
    "releases/v4.10.0/index.html",
    "releases/v4.11.0/index.html",
    "releases/v4.12.0/index.html",
    "releases/v4.13.0/index.html",
    "releases/v4.14.0/index.html",
    "releases/v4.15.0/index.html",
    "releases/v4.16.0/index.html",
    "releases/v4.17.0/index.html",
    "releases/v4.18.0/index.html",
    "releases/v4.19.0/index.html",
    "releases/v4.2.0/index.html",
    "releases/v4.20.0/index.html",
    "releases/v4.21.0/index.html",
    "releases/v4.22.0/index.html",
    "releases/v4.23.0/index.html",
    "releases/v4.24.0/index.html",
    "releases/v4.25.0/index.html",
    "releases/v4.25.1/index.html",
    "releases/v4.26.0/index.html",
    "releases/v4.27.0/index.html",
    "releases/v4.28.0/index.html",
    "releases/v4.28.1/index.html",
    "releases/v4.29.0/index.html",
    "releases/v4.29.1/index.html",
    "releases/v4.3.0/index.html",
    "releases/v4.30.0/index.html",
    "releases/v4.31.0/index.html",
    "releases/v4.32.0/index.html",
    "releases/v4.32.1/index.html",
    "releases/v4.32.2/index.html",
    "releases/v4.33.0/index.html",
    "releases/v4.34.0/index.html",
    "releases/v4.4.0/index.html",
    "releases/v4.5.0/index.html",
    "releases/v4.6.0/index.html",
    "releases/v4.7.0/index.html",
    "releases/v4.8.0/index.html",
    "releases/v4.9.0/index.html",
)

# The newly translated chapters keep their upstream ASCII routes.
UPSTREAM_TRANSLATED_PREFIXES = (
    "IO/Async/",
    "External-Kernels/",
    "Lean-as-a-Library/",
    "Linters-and-Code-Quality/",
    "The--vcgen--tactic/",
    "The--mvcgen--tactic/",
    "The--grind--tactic/Homomorphism-Annotations/",
    "The--grind--tactic/Interactive-Mode/",
    "The--grind--tactic/Associativity-and-Commutativity/",
    "Build-Tools-and-Distribution/Lake/",
    "releases/v4.33.1/",
    "releases/v4.34.1/",
    "releases/v4.35.0/",
    "releases/v4.36.0/",
    "releases/v4.37.0/",
)

HOVER_ATTR_RE = re.compile(r'data-verso-hover="([^"]+)"')
VERSO_LINKS_RE = re.compile(r'data-verso-links="([^"]+)"')
NAMEDOCS_TEXT_RE = re.compile(
    r'(<div class="namedocs"[^>]*>.*?<div class="text">)(.*?)(</div>\s*</div>)',
    re.DOTALL,
)
DOCSTRING_RE = re.compile(
    r'(?:<span class="sep"></span>)?<code class="docstring">.*?</code>', re.DOTALL
)
# Verso 4.37 renders the Markdown body at the end of a hover as a div. Older
# tables and grammar annotations within the page use a code element instead.
HOVER_DOCSTRING_RE = re.compile(
    r'(?:<span class="sep"></span>)?(?:<code class="docstring">.*?</code>|<div class="docstring">.*</div>\Z)',
    re.DOTALL,
)
TITLE_REPLACEMENTS = (
    (re.compile(r'title="Documentation for ([^"]*)"'), r'title="文档：\1"'),
    (re.compile(r'title="Definition of ([^"]*)"'), r'title="定义：\1"'),
    (re.compile(r'title="Permalink"'), 'title="永久链接"'),
)
GENERATED_UI_REPLACEMENTS = (
    (">Inherited from <", ">继承自 <"),
    ('<span class="label">tactic</span>', '<span class="label">策略</span>'),
    ('<span class="label">conv tactic</span>', '<span class="label">conv 策略</span>'),
    ('title="文档：tactic"', 'title="文档：策略"'),
    ('title="文档：conv tactic"', 'title="文档：conv 策略"'),
    ('title="文档：syntax"', 'title="文档：语法"'),
    (
        '<span class="label">parser alias</span>',
        '<span class="label">解析器别名</span>',
    ),
)
FORBIDDEN_TITLES = ("Documentation for ", "Definition of ", "Permalink")
NO_ADDITIONAL_DOCS = "<span>无附加文档。</span>"
NAMEDOCS_TRANSLATIONS_PATHS = (
    Path(__file__).with_name("tactic-namedocs-zh.json"),
    Path(__file__).with_name("chapter23-namedocs-zh.json"),
)
VOID_TAGS = {
    "area",
    "base",
    "br",
    "col",
    "embed",
    "hr",
    "img",
    "input",
    "link",
    "meta",
    "param",
    "source",
    "track",
    "wbr",
}


class NamedDocsParser(HTMLParser):
    """Collect the translated body and declaration hover ID of each API card."""

    def __init__(self) -> None:
        super().__init__()
        self.depth = 0
        self.named_depth: int | None = None
        self.text_depth: int | None = None
        self.hover_id: str | None = None
        self.text: list[str] = []
        self.translations: dict[str, str] = {}

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag not in VOID_TAGS:
            self.depth += 1
        data = dict(attrs)
        classes = (data.get("class") or "").split()
        if self.named_depth is None and tag == "div" and "namedocs" in classes:
            self.named_depth = self.depth
            self.hover_id = None
            self.text = []
            return
        if self.named_depth is None:
            return
        if self.hover_id is None and data.get("data-verso-hover"):
            self.hover_id = data["data-verso-hover"]
        if self.text_depth is None and tag == "div" and "text" in classes:
            self.text_depth = self.depth

    def handle_endtag(self, tag: str) -> None:
        del tag
        if self.text_depth == self.depth:
            self.text_depth = None
        if self.named_depth == self.depth:
            text = " ".join("".join(self.text).split())
            if self.hover_id and text:
                self.translations.setdefault(self.hover_id, text)
            self.named_depth = None
            self.hover_id = None
            self.text = []
        self.depth -= 1

    def handle_data(self, data: str) -> None:
        if self.text_depth is not None:
            self.text.append(data)


def normalized_visible_text(fragment: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", fragment)).split())


def load_namedocs_translations() -> dict[str, str]:
    translations: dict[str, str] = {}
    for path in NAMEDOCS_TRANSLATIONS_PATHS:
        if not path.is_file():
            continue
        records = json.loads(path.read_text(encoding="utf-8"))
        for record in records:
            source = record["source"]
            translation = record["translation"]
            if source in translations and translations[source] != translation:
                raise SystemExit(
                    f"conflicting generated-doc translation: {source[:80]!r}"
                )
            translations[source] = translation
    return translations


def localize_link_metadata(text: str) -> str:
    replacements = {
        "Documentation for tactic": "策略文档",
        "Documentation for syntax": "语法文档",
    }

    def replace(match: re.Match[str]) -> str:
        links = json.loads(html.unescape(match.group(1)))
        for link in links:
            link["long"] = replacements.get(link.get("long"), link.get("long"))
        encoded = html.escape(
            json.dumps(links, ensure_ascii=False, separators=(",", ":")), quote=True
        )
        return f'data-verso-links="{encoded}"'

    return VERSO_LINKS_RE.sub(replace, text)


def localize_tactic_namedocs(text: str, translations: dict[str, str]) -> str:
    missing: list[str] = []

    def replace(match: re.Match[str]) -> str:
        source = normalized_visible_text(match.group(2))
        translation = translations.get(source)
        if translation is None and (
            not re.search(r"[A-Za-z]{3}", source)
            or re.search(r"[\u3400-\u9fff]", source)
        ):
            return match.group(0)
        if translation is None:
            missing.append(source)
            return match.group(0)
        anchors = "".join(
            f'<span id="{html.escape(anchor, quote=True)}"></span>'
            for anchor in dict.fromkeys(re.findall(r'\bid="([^"]+)"', match.group(2)))
        )
        body = (
            anchors
            + f"\n                  <p>{html.escape(translation)}</p>\n                  "
        )
        return match.group(1) + body + match.group(3)

    localized = NAMEDOCS_TEXT_RE.sub(replace, text)
    if missing:
        raise SystemExit(
            f"{len(missing)} generated documentation blocks lack translations; "
            f"first: {missing[0][:120]!r}"
        )
    return localized


def strip_english_inline_docstrings(text: str) -> str:
    def replace(match: re.Match[str]) -> str:
        return match.group(0) if re.search(r"[\u3400-\u9fff]", match.group(0)) else ""

    return DOCSTRING_RE.sub(replace, text)


def load_upstream_inline_translations() -> dict[str, str]:
    paths = (
        Path(__file__).resolve().parent.parent / "Manual/ZhDocString/UpstreamDocs.json",
        Path(__file__).with_name("upstream-inline-docs-zh.json"),
    )
    translations: dict[str, str] = {}
    for path in paths:
        for record in json.loads(path.read_text(encoding="utf-8")):
            key = record["source"].strip()
            value = record["translation"]
            if key in translations and translations[key] != value:
                raise SystemExit(
                    f"conflicting inline documentation translation: {key[:80]!r}"
                )
            translations[key] = value
    return translations


def localize_upstream_inline_docstrings(text: str, translations: dict[str, str]) -> str:
    def replace(match: re.Match[str]) -> str:
        source = html.unescape(re.sub(r"<[^>]+>", "", match.group(0))).strip()
        if re.search(r"[\u3400-\u9fff]", source) or not re.search(
            r"[A-Za-z]{3}", source
        ):
            return match.group(0)
        if source not in translations:
            raise SystemExit(
                f"untranslated upstream inline documentation: {source[:120]!r}"
            )
        separator = (
            '<span class="sep"></span>' if match.group(0).startswith("<span") else ""
        )
        return (
            separator
            + '<code class="docstring">'
            + html.escape(translations[source])
            + "</code>"
        )

    return DOCSTRING_RE.sub(replace, text)


def add_stable_alias_anchor(text: str, stable_id: str, generated_id: str) -> str:
    """Preserve an upstream fragment when duplicate definitions receive a `-next` ID."""
    if f'id="{stable_id}"' in text or f'id="{generated_id}"' not in text:
        return text
    marker = f'<code class="env-var" id="{generated_id}">'
    if marker not in text:
        raise SystemExit(
            f"cannot place stable alias for generated anchor {generated_id!r}"
        )
    replacement = f'<span id="{stable_id}"></span>' + marker
    return text.replace(marker, replacement, 1)


def localize_generated_html(root: Path) -> tuple[int, int, int, int]:
    docs_path = root / "-verso-docs.json"
    if not docs_path.is_file():
        raise SystemExit(f"missing Verso hover table: {docs_path}")
    docs: dict[str, str] = json.loads(docs_path.read_text(encoding="utf-8"))

    page_text: dict[Path, str] = {}
    namedocs_translations = load_namedocs_translations()
    upstream_inline_translations = load_upstream_inline_translations()
    records = json.loads(
        (
            Path(__file__).resolve().parent.parent
            / "Manual/ZhDocString/UpstreamDocs.json"
        ).read_text(encoding="utf-8")
    )
    declaration_translations = {r["name"]: r["translation"] for r in records}
    title_count = 0
    hover_ids: set[str] = set()
    translated_hovers: dict[str, str] = {}
    extra_pages = sorted(
        path.relative_to(root).as_posix()
        for path in root.rglob("index.html")
        if path.relative_to(root).as_posix().startswith(UPSTREAM_TRANSLATED_PREFIXES)
    )
    for rel in dict.fromkeys((*TARGET_PAGES, *extra_pages)):
        path = root / rel
        if not path.is_file():
            raise SystemExit(f"missing translated page: {path}")
        text = path.read_text(encoding="utf-8")
        text = text.replace(">Table of Contents<", ">目录<").replace(
            ">Tutorials<", ">教程<"
        )
        text = localize_link_metadata(text)
        text = add_stable_alias_anchor(text, "ELAN_HOME", "ELAN_HOME-next")
        if rel.startswith(UPSTREAM_TRANSLATED_PREFIXES):
            text = localize_upstream_inline_docstrings(
                text, upstream_inline_translations
            )
        if rel.startswith(
            ("Tactic-Proofs/", "Notations-and-Macros/", *UPSTREAM_TRANSLATED_PREFIXES)
        ):
            text = localize_tactic_namedocs(text, namedocs_translations)
        for source, replacement in GENERATED_UI_REPLACEMENTS:
            text = text.replace(source, replacement)
        parser = NamedDocsParser()
        parser.feed(text)
        translated_hovers.update(parser.translations)
        text = strip_english_inline_docstrings(text)
        for pattern, replacement in TITLE_REPLACEMENTS:
            text, count = pattern.subn(replacement, text)
            title_count += count
        page_text[path] = text
        hover_ids.update(HOVER_ATTR_RE.findall(text))

    clones: dict[str, str] = {}
    redirects: dict[str, str] = {}
    translated_count = 0
    for hover_id in sorted(hover_ids):
        payload = docs.get(hover_id)
        if payload is None:
            raise SystemExit(f"hover id {hover_id!r} is absent from {docs_path}")
        if hover_id.startswith("zh-"):
            if not payload.strip():
                docs[hover_id] = NO_ADDITIONAL_DOCS
            continue
        body = HOVER_DOCSTRING_RE.search(payload)
        if body is None:
            continue
        signature = re.match(r"<code>([^\s:<]+)", payload)
        translated = (
            declaration_translations.get(html.unescape(signature[1]))
            if signature
            else None
        )
        if not translated:
            translated = upstream_inline_translations.get(
                normalized_visible_text(body[0])
            )
        if not translated:
            translated = translated_hovers.get(hover_id)
        if translated and not re.search(r"[\u3400-\u9fff]", translated):
            translated = None
        replacement = ""
        if translated:
            replacement = (
                '<span class="sep"></span><code class="docstring">'
                + html.escape(translated)
                + "</code>"
            )
        stripped = payload[: body.start()] + replacement + payload[body.end() :]
        if not stripped.strip():
            stripped = NO_ADDITIONAL_DOCS
        if translated:
            translated_count += 1
        clone_id = f"zh-{hover_id}"
        if clone_id in docs and docs[clone_id] != stripped:
            raise SystemExit(f"conflicting localized hover id: {clone_id}")
        clones[clone_id] = stripped
        redirects[hover_id] = clone_id

    for path, text in page_text.items():
        text = HOVER_ATTR_RE.sub(
            lambda match: (
                f'data-verso-hover="{redirects.get(match.group(1), match.group(1))}"'
            ),
            text,
        )
        for forbidden in FORBIDDEN_TITLES:
            if f'title="{forbidden}' in text:
                raise SystemExit(f"unlocalized generated title in {path}: {forbidden}")
        path.write_text(text, encoding="utf-8")

    docs.update(clones)
    docs_path.write_text(
        json.dumps(docs, ensure_ascii=False, separators=(",", ":")), encoding="utf-8"
    )

    referenced = set()
    for path in page_text:
        referenced.update(HOVER_ATTR_RE.findall(path.read_text(encoding="utf-8")))
    missing = referenced.difference(docs)
    if missing:
        raise SystemExit(
            f"localized hover ids missing from table: {sorted(missing)[:5]}"
        )
    empty = [hover_id for hover_id in referenced if not docs[hover_id].strip()]
    if empty:
        raise SystemExit(f"empty localized hover payloads: {sorted(empty)[:5]}")
    english_docstrings = sum(
        1
        for hover_id in referenced
        if HOVER_DOCSTRING_RE.search(docs[hover_id])
        and not re.search(r"[\u3400-\u9fff]", docs[hover_id])
    )
    if english_docstrings:
        raise SystemExit(
            f"{english_docstrings} target-page hover docstrings remain unlocalized"
        )

    return title_count, len(redirects), translated_count, len(referenced)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, help="generated html-multi directory")
    args = parser.parse_args()
    titles, hovers, translated, referenced = localize_generated_html(args.root)
    print(
        f"Localized generated UI: {titles} titles, {hovers} hover docstrings "
        f"({translated} translated, {hovers - translated} signature-only), "
        f"{referenced} referenced hover entries"
    )


if __name__ == "__main__":
    main()
