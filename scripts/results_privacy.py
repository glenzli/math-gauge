"""Project public benchmark displays from evaluator-owned evidence."""
from html.parser import HTMLParser
from pathlib import PurePosixPath
import re

from scripts.results_harness import WRAPPED_CLI


_CLOCK = re.compile(r"\b(\d{4}-\d{2}-\d{2})[T ]\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:?\d{2})?")
_COMPACT_CLOCK = re.compile(r"\b(20\d{6})T\d{6}(?:\.\d+)?Z\b")
_LOCAL_PATH = re.compile(r"(?:file://)?/(?:Users|home|tmp|private/tmp|var/folders|Volumes)/[^\s<>\"'`),。；；]+")
_RECORD_ASSET = re.compile(r"assets/(?:versioned/)?record(?:\.[0-9a-f]{12})?\.txt")
_SECRET_FIELDS = {
    "api_key", "authorization", "access_token", "refresh_token", "environment_variables",
    "raw_transcript", "raw_answer", "raw_response", "candidate_prompt", "reference_answer",
    "hidden_reasoning", "reasoning_content", "private_case_paths", "private_answer",
    "physical_attempt_timings", "physical_requests", "process_environment", "stdout",
    "stderr", "session_id", "native_session_id", "provider_session_id", "request_id",
    "source_session_id", "stream_events", "wrapper_versions", "transport_calls",
    "time_binding", "request_argv", "native_events_member",
}
_CLOCK_FIELDS = {
    "started_at", "ended_at", "finished_at", "created_at", "recorded_at", "reviewed_at",
    "accepted_at", "timestamp", "started_utc", "finished_utc", "dispatch_utc",
    "deadline_utc", "sealed_utc", "observed_utc", "timestamp_utc", "attached_utc",
    "cleanup_exit_utc", "trigger_observed_utc", "request_utc", "first_cli_result_utc",
    "submitted_at", "sealed_at", "completed_at", "first_token_at", "last_event_at",
}
_REVIEW_TEXT = {"reason", "finding", "claim", "quote", "statement", "counterexample", "proof_review",
                "nontrivial_step", "observation_note", "source_text", "prompt_text"}
_ANSWER_TEXT = {"answer_markdown", "raw_reply", "raw_final", "assistant_message", "reference_solution",
                "candidate_response", "answer_text", "delivered_answer", "reviewer_prompt", "case_text"}
_VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta",
         "param", "source", "track", "wbr"}


def evaluator_asset(name):
    """Identify source downloads that are available only in the evaluator archive."""
    return bool(_RECORD_ASSET.fullmatch(name) or re.match(
        r"(?:versions/[^/]+/)?downloads/(?:engineering|baselines)/", name
    ))


def display_text(text):
    text = _LOCAL_PATH.sub("[local path]", text)
    text = _CLOCK.sub(r"\1", text)
    text = _COMPACT_CLOCK.sub(r"\1", text)
    return WRAPPED_CLI.sub("CLI", text)


def display_data(value, *, in_review=False):
    """Keep scores and delivery summaries, including confirmed numeric zeroes."""
    if isinstance(value, list):
        return [display_data(item, in_review=in_review) for item in value]
    if isinstance(value, dict):
        projected = {}
        for name, item in value.items():
            key = re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()
            if key in _SECRET_FIELDS or key in _ANSWER_TEXT or (in_review and key in _REVIEW_TEXT):
                continue
            if key in _CLOCK_FIELDS and isinstance(item, (str, int, float)):
                continue
            if key in {"answer", "response", "reference", "transcript"} and isinstance(item, str) and (
                "\n" in item or len(item) > 160
            ):
                continue
            projected[name] = display_data(item, in_review=in_review or key in {
                "findings", "public_claims", "review_items", "case_reviews",
                "audit_evidence", "public_cases", "review_evidence",
            })
        return projected
    if isinstance(value, str):
        return display_text(value)
    return value


class EvidenceFragments(HTMLParser):
    """Locate evaluator-only nodes without reserializing the surrounding document."""

    def __init__(self, text, page):
        super().__init__(convert_charrefs=False)
        self.text = text
        self.model_page = PurePosixPath(page).parts[0] == "models"
        self.method = page == "method.html"
        self.line_offsets = [0, *(m.end() for m in re.finditer("\n", text))]
        self.stack = []
        self.fragments = []
        self.feed(text)

    def position(self):
        line, column = self.getpos()
        return self.line_offsets[line - 1] + column

    def handle_starttag(self, tag, attrs):
        if tag in _VOID:
            return
        attrs = dict(attrs)
        classes = set((attrs.get("class") or "").split())
        start = self.position()
        tag_end = start + len(self.get_starttag_text())
        follows = self.text[tag_end:tag_end + 150] if tag == "details" else ""
        public_prompt = (bool(self.stack and self.stack[-1][3])
                         or follows.lstrip().startswith("<summary>题目与要求</summary>"))
        drop = (
            bool(classes & {"initiative-public", "initiative-evidence", "original-answer", "evidence-condition"})
            or "data-lazy-record" in attrs
            or attrs.get("id") in {"carbon-original-comparison", "carbon-high-optimistic-followup"}
            or ("data-lazy-prose" in attrs and not (self.method or public_prompt) and "prose" in classes)
            or (self.model_page and tag in {"details", "section"} and bool(classes & {"evidence-fold"})
                and not public_prompt and not re.match(
                    r"\s*<summary>(?:比较三种计分口径|形式化初答 · 逐题核实数)</summary>", follows))
            or (tag == "pre" and not (self.method or public_prompt))
        )
        self.stack.append((tag, start, drop, public_prompt))

    def handle_startendtag(self, tag, attrs):
        return

    def handle_endtag(self, tag):
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i][0] != tag:
                continue
            _, start, drop, _ = self.stack[i]
            del self.stack[i:]
            if drop:
                end = self.text.index(">", self.position()) + 1
                self.fragments.append((start, end))
            return


def display_html(page, html):
    parts = []
    end = 0
    for first, last in sorted(EvidenceFragments(html, page).fragments):
        if first >= end:
            parts.append(html[end:first])
            end = last
    parts.append(html[end:])
    return display_text("".join(parts))
