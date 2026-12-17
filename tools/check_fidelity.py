#!/usr/bin/env python3
"""Check textual fidelity and audit logs for Alpoge bridge files.

The checker is deliberately source-oriented: it discovers bridge files on every
run, indexes the checked-out Formal Conjectures trees, and compares declarations
by name.  It does not import Lean or modify any input file.
"""

from __future__ import annotations

import argparse
import difflib
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Optional


DEFAULT_PROJ = Path(".")  # Lake project containing Bridges/
DEFAULT_UPSTREAM = Path("upstream")  # statements_only/ and Sutherland bridges/
DEFAULT_FC = Path("formal-conjectures")  # checkout at dafc97c4
DEFAULT_OUT = Path("fidelity-out")
EXPECTED_AXIOMS = "[propext, Classical.choice, Quot.sound]"


@dataclass
class Decl:
    path: Path
    namespace: tuple[str, ...]
    kind: str
    name: str
    start: int
    end: int
    depth: int
    core: str

    @property
    def leaf(self) -> str:
        return self.name.split(".")[-1]

    @property
    def qualified_name(self) -> str:
        return ".".join((*self.namespace, self.name))


@dataclass
class Issue:
    category: str
    message: str
    diff: str = ""


@dataclass
class FileResult:
    path: Path
    calibration: bool = False
    alpoge: bool = True
    fc: bool = True
    forbidden: bool = True
    log: bool = True
    issues: list[Issue] = field(default_factory=list)

    @property
    def verdict(self) -> str:
        return "PASS" if self.alpoge and self.fc and self.forbidden and self.log else "FAIL"


def mask_comments_and_strings(text: str) -> str:
    """Replace comments and strings with spaces, retaining newlines and offsets."""

    out = list(text)
    i = 0
    n = len(text)
    comment_depth = 0
    in_string = False
    while i < n:
        if comment_depth:
            if text.startswith("/-", i):
                out[i] = out[i + 1] = " "
                comment_depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i] = out[i + 1] = " "
                comment_depth -= 1
                i += 2
            else:
                if text[i] not in "\r\n":
                    out[i] = " "
                i += 1
            continue
        if in_string:
            if text[i] == "\\" and i + 1 < n:
                if text[i] not in "\r\n":
                    out[i] = " "
                i += 1
                if text[i] not in "\r\n":
                    out[i] = " "
                i += 1
            elif text[i] == '"':
                out[i] = " "
                in_string = False
                i += 1
            else:
                if text[i] not in "\r\n":
                    out[i] = " "
                i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] not in "\r\n":
                out[i] = " "
                i += 1
            continue
        if text.startswith("/-", i):
            out[i] = out[i + 1] = " "
            comment_depth = 1
            i += 2
            continue
        if text[i] == '"':
            out[i] = " "
            in_string = True
            i += 1
            continue
        i += 1
    return "".join(out)


def line_offsets(text: str) -> list[int]:
    offsets = [0]
    for match in re.finditer(r"\n", text):
        offsets.append(match.end())
    return offsets


DECL_RE = re.compile(
    r"^\s*(?P<prefix>(?:(?:noncomputable|partial|protected|private|scoped)\s+)*)"
    r"(?P<kind>def|theorem|lemma|abbrev|opaque|class|structure|inductive|instance|example)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)


def parse_declarations(text: str, path: Path) -> list[Decl]:
    """Parse enough Lean structure to locate declarations and their source spans."""

    masked = mask_comments_and_strings(text)
    offsets = line_offsets(text)
    masked_lines = masked.splitlines()
    stack: list[tuple[str, tuple[str, ...]]] = []
    declarations: list[Decl] = []
    closing_events: list[tuple[int, int]] = []

    for line_no, masked_line in enumerate(masked_lines):
        stripped = masked_line.strip()
        if not stripped:
            continue

        decl_match = DECL_RE.match(masked_line)
        if decl_match:
            namespace: list[str] = []
            for kind, value in stack:
                if kind == "namespace":
                    namespace.extend(value)
            start = offsets[line_no]
            declarations.append(
                Decl(
                    path=path,
                    namespace=tuple(namespace),
                    kind=decl_match.group("kind"),
                    name=decl_match.group("name"),
                    start=start,
                    end=len(text),
                    depth=len(stack),
                    core="",
                )
            )

        end_match = re.match(r"^\s*end(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)?\s*$", masked_line)
        if end_match:
            closing_events.append((offsets[line_no], len(stack)))
            if stack:
                stack.pop()
            continue

        namespace_match = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$", masked_line)
        if namespace_match:
            stack.append(("namespace", tuple(namespace_match.group(1).split("."))))
            continue

        # `noncomputable section` and ordinary anonymous/named sections both
        # contribute one structural level.  `section ... in` is not used as a
        # structural block by the bridge sources and is intentionally ignored.
        section_match = re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+[A-Za-z_][A-Za-z0-9_.]*)?\s*$", masked_line)
        if section_match:
            stack.append(("section", ()))

    declarations.sort(key=lambda d: d.start)
    for index, declaration in enumerate(declarations):
        end_candidates = [
            offset
            for offset, depth_before_end in closing_events
            if offset > declaration.start and depth_before_end > 0 and depth_before_end - 1 < declaration.depth
        ]
        declaration.end = min(end_candidates) if end_candidates else len(text)
        for following in declarations[index + 1 :]:
            if following.depth <= declaration.depth:
                declaration.end = min(declaration.end, following.start)
                break
        declaration.core = text[declaration.start : declaration.end].strip()
    return declarations


def normalize_whitespace(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def strip_comments_and_attributes(text: str) -> str:
    """Remove optional docstrings/comments and attributes from a declaration."""

    text = re.sub(r"(?s)/-.*?-/", "", text)
    text = re.sub(r"(?s)@\[.*?\]", "", text)
    return text.strip()


def normalized_declaration(text: str) -> str:
    # Copied namespaces are nested below `FC`, so references that were local in
    # the source can legitimately be written as `FC.X`.
    return normalize_whitespace(strip_comments_and_attributes(text)).replace("FC.", "")


def normalized_lines(text: str) -> list[str]:
    return [re.sub(r"\s+", " ", line).strip() for line in text.splitlines() if line.strip()]


def unified_diff(expected: str | Iterable[str], actual: str | Iterable[str], from_name: str, to_name: str) -> str:
    if isinstance(expected, str):
        expected_lines = normalized_lines(expected)
    else:
        expected_lines = list(expected)
    if isinstance(actual, str):
        actual_lines = normalized_lines(actual)
    else:
        actual_lines = list(actual)
    diff = difflib.unified_diff(
        expected_lines,
        actual_lines,
        fromfile=from_name,
        tofile=to_name,
        lineterm="",
    )
    return "\n".join(diff)


def source_without_statement(source: str) -> str:
    source = re.sub(r"(?m)^\s*import\s+Mathlib\s*\r?\n", "", source)
    source = re.sub(
        r"(?m)^\s*theorem\s+statement\s*:\s*Statement\s*:=\s*sorry\s*\r?\n?",
        "",
        source,
    )
    return source


def find_alpoge_block(text: str) -> Optional[tuple[str, str]]:
    """Return the interior and marker description of the Alpoge copy block."""

    masked = mask_comments_and_strings(text)
    lines = masked.splitlines(keepends=True)
    raw_lines = text.splitlines(keepends=True)
    offsets = line_offsets(masked)
    marker_line: Optional[int] = None
    for index, line in enumerate(lines):
        if re.match(r"^\s*section\s+AlpogeCopy\s*$", line.strip("\r\n")):
            marker_line = index
            break
    if marker_line is not None:
        depth = 1
        for index in range(marker_line + 1, len(lines)):
            line = lines[index].strip("\r\n")
            if re.match(r"^\s*end(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)?\s*$", line):
                depth -= 1
                if depth == 0:
                    start = offsets[marker_line] + len(lines[marker_line])
                    end = offsets[index]
                    return text[start:end], "section AlpogeCopy"
            elif re.match(r"^\s*namespace\s+[A-Za-z_][A-Za-z0-9_.]*\s*$", line):
                depth += 1
            elif re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+[A-Za-z_][A-Za-z0-9_.]*)?\s*$", line):
                depth += 1

    # Some future bridges may use a prose marker and an equivalent namespace
    # block rather than the literal section name.  Keep this fallback narrow:
    # it only accepts the namespace through its matching `end`.
    for index, line in enumerate(lines):
        raw_line = raw_lines[index] if index < len(raw_lines) else ""
        if "Alp" not in raw_line or "ge" not in raw_line or "##" not in raw_line:
            continue
        for namespace_index in range(index + 1, len(lines)):
            match = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$", lines[namespace_index].strip("\r\n"))
            if not match:
                continue
            depth = 1
            for end_index in range(namespace_index + 1, len(lines)):
                candidate = lines[end_index].strip("\r\n")
                if re.match(r"^\s*end(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)?\s*$", candidate):
                    depth -= 1
                    if depth == 0:
                        start = offsets[namespace_index]
                        end = offsets[end_index] + len(lines[end_index])
                        return text[start:end], "equivalent namespace block"
                elif re.match(r"^\s*namespace\s+[A-Za-z_][A-Za-z0-9_.]*\s*$", candidate):
                    depth += 1
                elif re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+[A-Za-z_][A-Za-z0-9_.]*)?\s*$", candidate):
                    depth += 1
            break
    return None


def first_namespace_name(text: str) -> Optional[str]:
    masked = mask_comments_and_strings(text)
    for line in masked.splitlines():
        match = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$", line)
        if match:
            return match.group(1).split(".")[0]
    return None


def remove_leading_attributes_and_docs(text: str) -> str:
    # Declaration spans start at the declaration keyword, so this is mainly a
    # safeguard for callers that pass a larger snippet.
    text = re.sub(r"(?s)^\s*(?:/-.*?-/\s*)+", "", text)
    text = re.sub(r"(?s)^\s*(?:@\[.*?\]\s*)+", "", text)
    return text.strip()


def top_level_assign(core: str) -> Optional[int]:
    masked = mask_comments_and_strings(core)
    paren = bracket = brace = 0
    i = 0
    while i + 1 < len(masked):
        char = masked[i]
        if char == "(":
            paren += 1
        elif char == ")":
            paren = max(0, paren - 1)
        elif char == "[":
            bracket += 1
        elif char == "]":
            bracket = max(0, bracket - 1)
        elif char == "{":
            brace += 1
        elif char == "}":
            brace = max(0, brace - 1)
        elif char == ":" and masked[i + 1] == "=" and paren == bracket == brace == 0:
            return i
        i += 1
    return None


def top_level_colon_before(core: str, stop: int) -> Optional[int]:
    masked = mask_comments_and_strings(core[:stop])
    paren = bracket = brace = 0
    positions: list[int] = []
    for index, char in enumerate(masked):
        if char == "(":
            paren += 1
        elif char == ")":
            paren = max(0, paren - 1)
        elif char == "[":
            bracket += 1
        elif char == "]":
            bracket = max(0, bracket - 1)
        elif char == "{":
            brace += 1
        elif char == "}":
            brace = max(0, brace - 1)
        elif char == ":" and paren == bracket == brace == 0:
            positions.append(index)
    return positions[0] if positions else None


def declaration_type(core: str) -> Optional[str]:
    assignment = top_level_assign(core)
    if assignment is None:
        return None
    colon = top_level_colon_before(core, assignment)
    if colon is None:
        return None
    return core[colon + 1 : assignment].strip()


def matching_delimiter(text: str, start: int) -> Optional[int]:
    pairs = {"(": ")", "[": "]", "{": "}"}
    opening = text[start]
    if opening not in pairs:
        return None
    closing = pairs[opening]
    depth = 0
    for index in range(start, len(text)):
        if text[index] == opening:
            depth += 1
        elif text[index] == closing:
            depth -= 1
            if depth == 0:
                return index
    return None


def leading_binders(text: str) -> tuple[list[tuple[str, str]], str]:
    """Parse leading `(x : T)`, `{x : T}`, `[x : T]` binders."""

    binders: list[tuple[str, str]] = []
    index = 0
    while index < len(text):
        while index < len(text) and text[index].isspace():
            index += 1
        if index >= len(text) or text[index] not in "([{":
            break
        end = matching_delimiter(text, index)
        if end is None:
            break
        binders.append((text[index], text[index + 1 : end].strip()))
        index = end + 1
    return binders, text[index:].strip()


def binder_type(content: str) -> Optional[str]:
    masked = mask_comments_and_strings(content)
    paren = bracket = brace = 0
    for index, char in enumerate(masked):
        if char == "(":
            paren += 1
        elif char == ")":
            paren = max(0, paren - 1)
        elif char == "[":
            bracket += 1
        elif char == "]":
            bracket = max(0, bracket - 1)
        elif char == "{":
            brace += 1
        elif char == "}":
            brace = max(0, brace - 1)
        elif char == ":" and paren == bracket == brace == 0:
            return content[index + 1 :].strip()
    return None


def binder_is_proof(content: str) -> bool:
    colon = binder_type(content)
    if colon is None:
        return False
    names = content.split(":", 1)[0].strip().split()
    # Formal Conjectures theorem hypotheses conventionally use h*, H, or
    # named propositions.  The bridge format turns these proof arguments into
    # implications, as in Sutherland's ABC bridge.
    return any(name == "H" or name.startswith("h") for name in names)


def arrow_premise(premise: str) -> str:
    """Render ``premise`` as the left side of ``→``, adding parentheses when needed.

    ``→`` is right-associative with precedence 25, so a premise that has a top-level
    ``→``, ``↔``, ``<|``/``$`` or a binder (``∀``, ``∃``, ``fun``, ``λ``, ``let``,
    ``have``, ``if``) must be parenthesized, or ``T → R`` changes meaning.
    """

    premise = premise.strip()
    if re.match(r"(∀|∃|∃!|fun|λ|let|have|if|Π|Σ)", premise):
        return f"({premise})"
    depth = 0
    index = 0
    while index < len(premise):
        char = premise[index]
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0:
            if char in "→↔$" or premise.startswith("<|", index) or premise.startswith("->", index):
                return f"({premise})"
            if char == "," :
                return f"({premise})"
        index += 1
    return premise


def canonical_forall_type(text: str) -> str:
    """Canonicalize binder spelling and proof binders for statement comparison."""

    text = normalize_whitespace(strip_comments_and_attributes(text))
    if not text.startswith("∀"):
        return text
    rest = text[1:].lstrip()
    binders: list[tuple[str, str]] = []
    while rest:
        if rest[0] in "([{":
            end = matching_delimiter(rest, 0)
            if end is None:
                return text
            content = rest[1:end].strip()
            binders.append((rest[0], content))
            rest = rest[end + 1 :].lstrip()
            # `∀ (a : α) (h : P a), Q` lists several bracketed binders before one comma.
            if rest and rest[0] in "([{":
                continue
            if not rest.startswith(","):
                return text
            rest = rest[1:].lstrip()
        else:
            comma = rest.find(",")
            if comma < 0:
                return text
            binders.append(("", rest[:comma].strip()))
            rest = rest[comma + 1 :].lstrip()
        if rest.startswith("∀"):
            rest = rest[1:].lstrip()
            continue
        break
    if not binders:
        return text
    if not rest:
        return text
    result = canonical_forall_type(rest)
    for delimiter, content in reversed(binders):
        if binder_is_proof(content):
            result = f"{arrow_premise(binder_type(content))} → {result}"
        else:
            result = f"∀ {content}, {result}"
    return normalize_whitespace(result)


def transformed_statement_type(theorem: Decl) -> Optional[str]:
    """Type produced by the bridge's theorem-to-Prop-def transformation."""

    core = strip_comments_and_attributes(theorem.core)
    assignment = top_level_assign(core)
    if assignment is None:
        return None
    colon = top_level_colon_before(core, assignment)
    if colon is None:
        return None
    declaration_match = DECL_RE.match(core)
    if declaration_match is None:
        return None
    binders_text = core[declaration_match.end() : colon]
    binders, _ = leading_binders(binders_text)
    result = core[colon + 1 : assignment].strip()
    result = canonical_forall_type(result)
    for delimiter, content in reversed(binders):
        if binder_is_proof(content):
            result = f"{arrow_premise(binder_type(content))} → {result}"
        else:
            result = f"∀ {content}, {result}"
    return normalize_whitespace(result)


def declaration_body(core: str) -> Optional[str]:
    assignment = top_level_assign(core)
    if assignment is None:
        return None
    return core[assignment + 2 :].strip()


def declaration_is_statement_theorem(declaration: Decl) -> bool:
    return declaration.kind in {"theorem", "lemma"} and bool(re.search(r"\bsorry\b", mask_comments_and_strings(declaration.core)))


def build_source_index(fc_root: Path) -> list[Decl]:
    paths = sorted(fc_root.joinpath("FormalConjectures").rglob("*.lean"))
    fm = fc_root.joinpath("FormalConjecturesForMathlib")
    if fm.exists():
        paths.extend(sorted(fm.rglob("*.lean")))
    declarations: list[Decl] = []
    for path in paths:
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            continue
        declarations.extend(parse_declarations(text, path))
    return declarations


def namespace_matches(source: Decl, target: tuple[str, ...]) -> bool:
    if not target:
        return True
    return source.namespace == target or source.namespace[-len(target) :] == target


def source_candidates(index: list[Decl], bridge: Decl, source_name: str, kinds: set[str]) -> list[Decl]:
    target = bridge.namespace[1:] if bridge.namespace and bridge.namespace[0] == "FC" else bridge.namespace
    exact = [
        d
        for d in index
        if d.name == source_name and d.kind in kinds and namespace_matches(d, target)
    ]
    if exact:
        return exact
    return [
        d
        for d in index
        if d.leaf == source_name and d.kind in kinds and namespace_matches(d, target)
    ]


def statement_candidates(index: list[Decl], bridge: Decl) -> list[Decl]:
    base = bridge.name[: -len("_statement")]
    target = bridge.namespace[1:] if bridge.namespace and bridge.namespace[0] == "FC" else bridge.namespace

    def matches(d: Decl) -> bool:
        if d.kind not in {"theorem", "lemma"} or not namespace_matches(d, target):
            return False
        names = {d.name, d.leaf, d.name.replace(".", "_")}
        return base in names or d.name.replace(".", "_").endswith("_" + base)

    return [d for d in index if matches(d) and declaration_is_statement_theorem(d)]


def compare_alpoge(result: FileResult, text: str, statements_dir: Path) -> None:
    found = find_alpoge_block(text)
    if found is None:
        result.alpoge = False
        result.issues.append(Issue("Alpoge", "No AlpogeCopy or equivalent namespace block found."))
        return
    block, marker = found
    root = first_namespace_name(block)
    if root is None:
        result.alpoge = False
        result.issues.append(Issue("Alpoge", f"{marker} contains no namespace root."))
        return
    source_path = statements_dir / f"{root}.lean"
    if not source_path.exists():
        result.alpoge = False
        result.issues.append(Issue("Alpoge", f"No statement source found for namespace {root}: {source_path}"))
        return
    try:
        source = source_path.read_text(encoding="utf-8")
    except OSError as error:
        result.alpoge = False
        result.issues.append(Issue("Alpoge", f"Could not read {source_path}: {error}"))
        return
    expected = source_without_statement(source)
    expected_lines = normalized_lines(expected)
    actual_lines = normalized_lines(block)
    if expected_lines != actual_lines:
        result.alpoge = False
        result.issues.append(
            Issue(
                "Alpoge",
                f"Copied block differs from {source_path} after removing import Mathlib and theorem statement.",
                unified_diff(expected_lines, actual_lines, str(source_path), f"{result.path} [{marker} interior]"),
            )
        )


def compare_fc(result: FileResult, text: str, source_index: list[Decl], path: Path) -> None:
    declarations = parse_declarations(text, path)
    fc_declarations = [d for d in declarations if d.namespace and d.namespace[0] == "FC"]
    for bridge in fc_declarations:
        if bridge.kind == "def" and bridge.name.endswith("_statement"):
            candidates = statement_candidates(source_index, bridge)
            if not candidates:
                result.fc = False
                result.issues.append(Issue("FC", f"No sorry'd source theorem found for {bridge.qualified_name}."))
                continue
            actual_body = declaration_body(bridge.core)
            actual_type = declaration_type(bridge.core)
            matches = [
                source
                for source in candidates
                if actual_body is not None
                and declaration_type(bridge.core) is not None
                and normalized_declaration(actual_type or "") == "Prop"
                and canonical_forall_type(normalized_declaration(actual_body))
                == canonical_forall_type(normalized_declaration(transformed_statement_type(source) or ""))
            ]
            if matches:
                continue
            source = candidates[0]
            expected = f"def {bridge.name} : Prop := {transformed_statement_type(source) or '<unable to parse theorem type>'}"
            result.fc = False
            result.issues.append(
                Issue(
                    "FC",
                    f"Transformed theorem {bridge.qualified_name} does not match {source.qualified_name} in {source.path}.",
                    unified_diff(expected, bridge.core, f"{source.path} theorem type", f"{path} copied def"),
                )
            )
            continue

        source_name = bridge.name
        kinds = {bridge.kind}
        if bridge.kind == "theorem":
            kinds = {"theorem", "lemma"}
        candidates = source_candidates(source_index, bridge, source_name, kinds)
        matches = [source for source in candidates if normalized_declaration(source.core) == normalized_declaration(bridge.core)]
        if matches:
            continue
        result.fc = False
        if not candidates:
            result.issues.append(Issue("FC", f"No source declaration found for {bridge.qualified_name}."))
        else:
            source = candidates[0]
            result.issues.append(
                Issue(
                    "FC",
                    f"Copied declaration {bridge.qualified_name} differs from {source.qualified_name} in {source.path}.",
                    unified_diff(source.core, bridge.core, str(source.path), str(path)),
                )
            )


FORBIDDEN_PATTERNS = [
    ("sorries", re.compile(r"\bsorry\b")),
    ("axiom declarations", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("set_option debug", re.compile(r"\bset_option\s+debug(?:\.|\s)")),
    ("macro redefinition", re.compile(r"\bmacro\b")),
    ("notation redefinition", re.compile(r"\bnotation\b")),
    ("local instance redefinition", re.compile(r"\blocal\s+instance\b")),
]


def check_forbidden(result: FileResult, text: str) -> None:
    masked = mask_comments_and_strings(text)
    for label, pattern in FORBIDDEN_PATTERNS:
        matches = list(pattern.finditer(masked))
        if not matches:
            continue
        result.forbidden = False
        lines = [masked.count("\n", 0, match.start()) + 1 for match in matches]
        result.issues.append(Issue("Forbidden", f"{label} found on line(s) {', '.join(map(str, lines))}."))


def check_log(result: FileResult) -> None:
    log_path = result.path.with_suffix(".log")
    if not log_path.exists():
        result.log = False
        result.issues.append(Issue("Log", f"Missing adjacent log: {log_path}"))
        return
    try:
        lines = log_path.read_text(encoding="utf-8").splitlines()
    except OSError as error:
        result.log = False
        result.issues.append(Issue("Log", f"Could not read {log_path}: {error}"))
        return

    axiom_lines = [line for line in lines if "depends on axioms:" in line]
    for line in axiom_lines:
        observed = line.split("depends on axioms:", 1)[1].strip()
        if observed != EXPECTED_AXIOMS:
            result.log = False
            result.issues.append(Issue("Log", f"Unexpected axiom line in {log_path}: {line}"))
    if not axiom_lines:
        result.log = False
        result.issues.append(Issue("Log", f"No '#print axioms' compiler-output lines found in {log_path}."))
    if not lines or not lines[-1].startswith("exit=0"):
        result.log = False
        result.issues.append(Issue("Log", f"{log_path} does not end with exit=0."))


def discover_project_bridges(project_root: Path) -> list[Path]:
    return sorted(project_root.joinpath("Bridges").rglob("*.lean"))


def run(args: argparse.Namespace) -> tuple[list[FileResult], Path]:
    project_bridges = discover_project_bridges(args.project_root)
    reference_bridges = [
        args.upstream_root / "bridges" / "ABCBridge.lean",
        args.upstream_root / "bridges" / "ERHBridge.lean",
    ]
    paths = project_bridges + [p for p in reference_bridges if p.exists()]
    source_index = build_source_index(args.fc_root)
    results: list[FileResult] = []
    for path in paths:
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as error:
            result = FileResult(path=path, calibration=path in reference_bridges)
            result.alpoge = result.fc = result.forbidden = result.log = False
            result.issues.append(Issue("File", f"Could not read bridge: {error}"))
            results.append(result)
            continue
        result = FileResult(path=path, calibration=path in reference_bridges)
        compare_alpoge(result, text, args.upstream_root / "statements" / "statements_only")
        compare_fc(result, text, source_index, path)
        check_forbidden(result, text)
        check_log(result)
        results.append(result)

    args.output_dir.mkdir(parents=True, exist_ok=True)
    report_path = args.output_dir / "REPORT.md"
    report_path.write_text(render_report(results, args), encoding="utf-8")
    return results, report_path


def render_report(results: list[FileResult], args: argparse.Namespace) -> str:
    lines = [
        "# Fidelity checker report",
        "",
        "## Verdicts",
        "",
        "| File | Alpoge copy | FC copy | Forbidden constructs | Log | Verdict |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for result in results:
        label = f"`{result.path}`" + (" (calibration)" if result.calibration else "")
        values = [
            "PASS" if result.alpoge else "FAIL",
            "PASS" if result.fc else "FAIL",
            "PASS" if result.forbidden else "FAIL",
            "PASS" if result.log else "FAIL",
            result.verdict,
        ]
        lines.append(f"| {label} | " + " | ".join(values) + " |")

    lines.extend(
        [
            "",
            "## Method",
            "",
            "Alpoge copies are compared after removing only `import Mathlib` and the exact `theorem statement : Statement := sorry` line, with whitespace normalized. FC declarations are indexed from both `FormalConjectures` and `FormalConjecturesForMathlib`; copied declarations are compared by namespace/name, and sorry'd theorem statements are checked against the permitted `_statement : Prop := BODY` transformation. Comments and attributes are ignored only for declaration discovery; no bridge file is modified.",
            "",
            "## Details and diffs",
            "",
        ]
    )
    for result in results:
        lines.append(f"### {result.path} — {result.verdict}")
        if not result.issues:
            lines.append("\nNo issues.")
            lines.append("")
            continue
        for issue in result.issues:
            lines.append(f"\n**{issue.category}:** {issue.message}")
            if issue.diff:
                lines.extend(["", "```diff", issue.diff, "```"])
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def parse_args(argv: Optional[list[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project-root", type=Path, default=DEFAULT_PROJ)
    parser.add_argument("--upstream-root", type=Path, default=DEFAULT_UPSTREAM)
    parser.add_argument("--fc-root", type=Path, default=DEFAULT_FC)
    parser.add_argument("--output-dir", type=Path, default=DEFAULT_OUT)
    return parser.parse_args(argv)


def main(argv: Optional[list[str]] = None) -> int:
    args = parse_args(argv)
    results, report_path = run(args)
    print(f"Wrote {report_path}")
    for result in results:
        print(f"{result.verdict}  {result.path}")
    return 0 if all(result.verdict == "PASS" for result in results) else 1


if __name__ == "__main__":
    sys.exit(main())
