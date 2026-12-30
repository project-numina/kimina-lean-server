from kimina_client import CommandResponse, ReplResponse
from kimina_client.models import SnippetStatus, is_sorry, is_valid


def make_response(data: str) -> CommandResponse:
    return {
        "env": 0,
        "messages": [
            {
                "severity": "warning",
                "pos": {"line": 1, "column": 8},
                "endPos": {"line": 1, "column": 9},
                "data": data,
            }
        ],
    }


def test_analyze_sorry_warning_without_sorries() -> None:
    response = ReplResponse(
        id="synthetic-sorry",
        time=0.01,
        response=make_response("declaration uses 'sorry'"),
    )
    assert response.analyze().status == SnippetStatus.sorry


def test_analyze_sorry_warning_with_backticks() -> None:
    response = ReplResponse(
        id="synthetic-sorry-backticks",
        time=0.01,
        response=make_response("declaration uses `sorry`"),
    )
    assert response.analyze().status == SnippetStatus.sorry


def test_valid_response_with_no_warnings() -> None:
    response = ReplResponse(id="valid", time=0.01, response={"env": 0})
    assert response.analyze().status == SnippetStatus.valid


def test_unrelated_warning_stays_valid() -> None:
    response = ReplResponse(
        id="unrelated-warning",
        time=0.01,
        response=make_response("unused variable `x`"),
    )
    assert response.analyze().status == SnippetStatus.valid


def test_sorry_warning_helpers() -> None:
    response = make_response("declaration uses 'sorry'")
    assert is_sorry(response)
    assert not is_valid(response)
