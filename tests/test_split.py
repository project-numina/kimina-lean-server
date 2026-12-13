from server.split import split_snippet


def test_only_imports() -> None:
    code = "import A\nimport Mathlib\nimport B"
    result = split_snippet(code)
    assert result.header.splitlines() == ["import Mathlib", "import A", "import B"]
    assert result.body == ""
    assert result.header_line_count == 3


def test_imports_and_body() -> None:
    code = "import X\n\nimport Mathlib\nimport Y\n\ndef foo():\n    pass"
    result = split_snippet(code)
    assert result.header.splitlines() == ["import Mathlib", "import X", "import Y"]
    assert result.body.splitlines() == ["def foo():", "    pass"]
    assert result.header_line_count == 5


def test_no_imports() -> None:
    code = "def bar():\n    return 1"
    result = split_snippet(code)
    assert result.header == ""
    assert result.body == code
    assert result.header_line_count == 0


def test_duplicate_imports() -> None:
    code = "import Mathlib\nimport Mathlib\nimport Z\nimport Z\nZ"
    result = split_snippet(code)
    assert result.header.splitlines() == ["import Mathlib", "import Z"]
    assert result.body.splitlines() == ["Z"]
    assert result.header_line_count == 4


def test_single_mathlib_import() -> None:
    code = "import Mathlib"
    result = split_snippet(code)
    assert result.header == code
    assert result.body == ""
    assert result.header_line_count == 1


def test_single_mathlib_import_with_trailing_spaces() -> None:
    code = """import Mathlib  

theorem one_plus_one : 1 + 1 = 2 := by rfl"""

    result = split_snippet(code)
    assert result.header == "import Mathlib"
    assert result.body == "theorem one_plus_one : 1 + 1 = 2 := by rfl"
    assert result.header_line_count == 2


def test_multiple_imports() -> None:
    code = """import Mathlib
import Aesop

theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""

    result = split_snippet(code)
    assert result.header == "import Mathlib\nimport Aesop"
    assert (
        result.body
        == """theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""
    )
    assert result.header_line_count == 3


def test_multiple_imports_preceded_by_eols() -> None:
    code = """

import Mathlib
import Aesop
theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""

    result = split_snippet(code)
    assert result.header == "import Mathlib\nimport Aesop"
    assert (
        result.body
        == """theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""
    )
    assert result.header_line_count == 4


def test_multiple_separated_imports() -> None:
    code = """import Mathlib

import Aesop

theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""

    result = split_snippet(code)
    assert result.header == "import Mathlib\nimport Aesop"
    assert (
        result.body
        == """theorem one_plus_one : 1 + 1 = 2 := by
  sorry"""
    )
    assert result.header_line_count == 4


def test_multiple_mathlib_imports() -> None:
    code = """import Mathlib.Tactic
import Aesop
import Mathlib.Data.Nat"""
    result = split_snippet(code)
    assert result.header == "import Mathlib\nimport Aesop"
    assert result.body == ""
    assert result.header_line_count == 3


def test_module_header_preserves_import_modifiers() -> None:
    header = (
        "module\nprelude\npublic import Std\n"
        "public meta import all Mathlib.Tactic\nmeta import Lean.Parser.Module"
    )
    body = "public section\n#check Nat"
    result = split_snippet(f"{header}\n\n{body}")
    assert result.header == header
    assert result.body == body
    assert result.header_line_count == 6


def test_comments_and_quoted_imports_keep_source_positions() -> None:
    header = (
        "-- imports\n/- ignore /- import Wrong -/\nmodule -/\n"
        "import\n  «Foo--Bar».Basic /- trailing comment -/"
    )
    body = "/-! Module docs -/\n/-- Declaration docs -/\ndef f := 0"
    result = split_snippet(f"{header}\r\n{body}")
    assert result.header == header
    assert result.body == body
    assert result.header_line_count == 5


def test_leading_comment_before_plain_import() -> None:
    result = split_snippet("-- header\nimport Std\n#check Nat")
    assert result.header == "-- header\nimport Std"
    assert result.body == "#check Nat"
    assert result.header_line_count == 2


def test_body_sharing_last_header_line_keeps_its_column() -> None:
    before = "import Std /- header -/ "
    result = split_snippet(f"module\n{before}#check Nat")
    assert result.header == f"module\n{before.rstrip()}"
    assert result.body == " " * len(before) + "#check Nat"
    assert result.header_line_count == 1


def test_declaration_doc_and_unclosed_comment_stay_in_body() -> None:
    for body in ("/-- first declaration -/\ndef f := 0", "/- still open\nimport B"):
        result = split_snippet("import A\n" + body)
        assert result.header == "import A"
        assert result.body == body
        assert result.header_line_count == 1


def test_unicode_module_name_is_not_split_into_the_body() -> None:
    result = split_snippet("meta import Foo.℘\n#check Nat")
    assert result.header == "meta import Foo.℘"
    assert result.body == "#check Nat"
    assert result.header_line_count == 1
