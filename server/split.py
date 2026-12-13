import re
from collections.abc import Iterator
from dataclasses import dataclass


@dataclass(frozen=True)
class SplitSnippet:
    header: str
    body: str
    header_line_count: int


# Scan just the tokens in Lean.Parser.Module.header. Leaving doc comments as
# tokens keeps module documentation and declaration docstrings with the body.
# Let Lean validate Unicode identifiers. Some valid letters, e.g. ℘, are
# mathematical symbols in Unicode and aren't matched by Python's \w.
_NON_ASCII = r"[^\x00-\x7f\s«»]"
_NAME_PART = rf"(?:«[^»]*»|(?:[a-zA-Z_]|{_NON_ASCII})(?:[a-zA-Z0-9_'!?]|{_NON_ASCII})*)"
_NAME = rf"{_NAME_PART}(?:\.{_NAME_PART})*"
_TOKEN = re.compile(rf"\s+|--[^\n]*|/-|{_NAME}|.", re.DOTALL)
_BLOCK_MARKER = re.compile(r"/-|-/")


def _tokens(code: str) -> Iterator[re.Match[str]]:
    pos = 0
    while match := _TOKEN.match(code, pos):
        pos = match.end()
        token = match.group()
        if token.isspace() or token.startswith("--"):
            continue
        if token == "/-" and not code.startswith(("/--", "/-!"), match.start()):
            depth = 1
            for marker in _BLOCK_MARKER.finditer(code, pos):
                depth += 1 if marker.group() == "/-" else -1
                if depth == 0:
                    pos = marker.end()
                    break
            else:
                yield match  # Let Lean diagnose the unterminated comment.
            continue
        yield match


def _body_start(code: str) -> int:
    tokens = _tokens(code)
    token = next(tokens, None)
    have_header = False
    for keyword in ("module", "prelude"):
        if token and token.group() == keyword:
            have_header = True
            token = next(tokens, None)
    while token:
        start = token.start()
        for modifier in ("public", "meta"):
            if token and token.group() == modifier:
                token = next(tokens, None)
        if not token or token.group() != "import":
            return start if have_header else 0
        token = next(tokens, None)
        if token and token.group() == "all":
            token = next(tokens, None)
        if not token or not re.fullmatch(_NAME, token.group()):
            return start if have_header else 0
        have_header = True
        token = next(tokens, None)
    return len(code) if have_header else 0


def split_snippet(code: str) -> SplitSnippet:
    """Split Lean's module header from its commands, retaining body positions."""
    lines = code.splitlines()
    code = "\n".join(lines)
    start = _body_start(code)
    if start == 0:
        first = next((i for i, line in enumerate(lines) if line.strip()), len(lines))
        return SplitSnippet("", "\n".join(lines[first:]), first)
    line_start = code.rfind("\n", 0, start) + 1
    prefix = code[:start]
    if start == len(code):
        body = ""
        line_count = len(lines)
    else:
        # A command may share a line with an import or trailing block comment.
        # Pad to its original column; the router adds the original line offset.
        body = code[line_start:]
        if code[line_start:start].strip():
            body = " " * (start - line_start) + code[start:]
        line_count = code.count("\n", 0, start)

    import_lines = [line.strip() for line in prefix.splitlines() if line.strip()]
    # The historical Mathlib shortcut applies only to plain imports. Reordering
    # or widening a public, meta, or all import can change what Lean exposes.
    if any(not re.fullmatch(rf"import {_NAME}", line) for line in import_lines):
        return SplitSnippet(prefix.rstrip(), body, line_count)
    imports: list[str] = []
    seen: set[str] = set()
    has_mathlib = False
    for line in import_lines:
        if line == "import Mathlib" or line.startswith("import Mathlib."):
            has_mathlib = True
        else:
            if line not in seen:
                seen.add(line)
                imports.append(line)

    # Build final header
    result_header: list[str] = []
    if has_mathlib:
        result_header.append("import Mathlib")
    result_header.extend(imports)

    header = "\n".join(result_header)
    return SplitSnippet(header=header, body=body, header_line_count=line_count)
