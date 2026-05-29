import tkinter as tk
from tkinter import messagebox, simpledialog
from tkinter import ttk  # Import ttk for Notebook and Treeview
import json
import os
import re
import socket
import sqlite3
import threading
import time
import urllib.error
import urllib.request
import uuid


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
RESOURCE_DIR = os.path.join(BASE_DIR, "sql_resources")
ENV_FILE = os.path.join(BASE_DIR, ".env")
SVG_PLACEHOLDER = "<SVG Content>"
DEFAULT_OPENAI_MODEL = "gpt-4o-mini"
OPENAI_CHAT_COMPLETIONS_URL = "https://api.openai.com/v1/chat/completions"
DEFAULT_OPENAI_TIMEOUT_SECONDS = 180
DEFAULT_OPENAI_MAX_RETRIES = 3
DEFAULT_AI_CONTEXT_ROWS = 40
DEFAULT_AI_PRIORITY_BATCH_SIZE = 8
MAX_AI_CELL_CHARS = 700
OPENAI_RETRY_STATUS_CODES = {408, 409, 429, 500, 502, 503, 504}
AI_SEARCH_EXCLUDED_COLUMNS = {"svg_template"}
INTEGER_COLUMNS = {"is_mutcd", "priority"}
PRIORITY_VALUE_KEYS = {
    "priority",
    "priorityLevel",
    "priority_level",
    "priority_score",
    "priorityScore",
}
AI_OPERATION_TYPE_ALIASES = {
    "add": "add_row",
    "add_field": "add_column",
    "add_column": "add_column",
    "add_priority": "add_column",
    "add_priority_column": "add_column",
    "create": "add_row",
    "create_column": "add_column",
    "create_field": "add_column",
    "create_priority_column": "add_column",
    "delete": "delete_row",
    "insert": "add_row",
    "insert_row": "add_row",
    "modify_row": "update_row",
    "remove": "delete_row",
    "remove_row": "delete_row",
    "set": "update_cell",
    "set_cell": "update_cell",
    "set_priority": "update_cell",
    "update": "update_cell",
    "update_priority": "update_cell",
    "update_record": "update_row",
    "update_row": "update_row",
}

AI_OPERATION_WRAPPER_KEYS = set(AI_OPERATION_TYPE_ALIASES.keys()) | {
    "add_column",
    "add_row",
    "delete_row",
    "update_cell",
    "update_row",
}
AI_SEARCH_STOP_WORDS = {
    "a",
    "an",
    "and",
    "as",
    "by",
    "cell",
    "change",
    "column",
    "columns",
    "field",
    "for",
    "from",
    "in",
    "into",
    "is",
    "make",
    "of",
    "on",
    "please",
    "record",
    "row",
    "rows",
    "set",
    "sign",
    "table",
    "the",
    "this",
    "to",
    "update",
    "value",
    "values",
    "with",
}
AI_SEARCH_WORD_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")
INSERT_TABLE_RE = re.compile(
    r'(?im)^(\s*insert\s+into\s+)("[^"]+"|[A-Za-z_][A-Za-z0-9_]*)',
)
INSERT_COLUMNS_RE = re.compile(
    r'(?ims)^\s*insert\s+into\s+("[^"]+"|[A-Za-z_][A-Za-z0-9_]*)\s*\((.*?)\)\s*values'
)
DEFAULT_COLUMNS = [
    "category",
    "code",
    "created_at",
    "id",
    "is_mutcd",
    "itis_sequence",
    "literal_sequence",
    "phrase",
    "svg_template",
    "updated_at",
    "variables",
]


def quote_identifier(identifier):
    return '"' + identifier.replace('"', '""') + '"'


def table_name_for_file(file_name):
    return os.path.splitext(file_name)[0]


def unquote_identifier(identifier):
    if identifier.startswith('"') and identifier.endswith('"'):
        return identifier[1:-1].replace('""', '"')
    return identifier


def original_table_name(sql_content, fallback):
    match = INSERT_TABLE_RE.search(sql_content)
    if not match:
        return fallback
    return unquote_identifier(match.group(2))


def split_sql_identifiers(identifier_list):
    return [
        unquote_identifier(identifier.strip())
        for identifier in identifier_list.split(",")
        if identifier.strip()
    ]


def source_columns(sql_content):
    match = INSERT_COLUMNS_RE.search(sql_content)
    if not match:
        return DEFAULT_COLUMNS
    return split_sql_identifiers(match.group(2))


def column_definition(column_name, data_type=None):
    normalized_type = str(data_type or "").strip().lower()
    if column_name == "id":
        return f"{quote_identifier(column_name)} TEXT PRIMARY KEY"
    if normalized_type in {"int", "integer"} or column_name in INTEGER_COLUMNS:
        return f"{quote_identifier(column_name)} INTEGER"
    return f"{quote_identifier(column_name)} TEXT"


def sql_literal(value, column_name=None):
    if value is None:
        return "NULL"
    if column_name == "is_mutcd":
        return "true" if value else "false"
    if column_name in INTEGER_COLUMNS:
        if value == "":
            return "NULL"
        return str(int(value))
    return "'" + str(value).replace("'", "''") + "'"


def normalize_edit_value(column_name, value):
    if column_name == "is_mutcd":
        normalized = value.strip().lower()
        if normalized in {"1", "true", "yes", "y", "on"}:
            return 1
        if normalized in {"0", "false", "no", "n", "off"}:
            return 0
        raise ValueError("is_mutcd must be true/false or 1/0")

    if column_name == "priority":
        if value is None or str(value).strip() == "":
            return None
        try:
            priority = int(str(value).strip())
        except ValueError:
            raise ValueError("priority must be an integer from 1 to 5")
        if priority < 1 or priority > 5:
            raise ValueError("priority must be an integer from 1 to 5")
        return priority

    return value


def display_value(column_name, value):
    if column_name == "svg_template" and value:
        return SVG_PLACEHOLDER
    return value


def default_value_for_column(column_name):
    if column_name == "id":
        return str(uuid.uuid4())
    if column_name == "is_mutcd":
        return 0
    if column_name == "priority":
        return None
    if column_name in {"itis_sequence", "literal_sequence"}:
        return "[]"
    if column_name == "variables":
        return "{}"
    return ""


def validate_column_name(column_name):
    if not column_name:
        return "Column name is required."
    if "\x00" in column_name or "\n" in column_name or "," in column_name:
        return "Column names cannot contain commas, line breaks, or null bytes."
    return None


def load_env_file(env_path=ENV_FILE, override=False):
    if not os.path.exists(env_path):
        return {}

    loaded = {}
    with open(env_path, "r", encoding="utf-8") as env_file:
        for line in env_file:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue

            key, value = line.split("=", 1)
            key = key.strip()
            value = value.strip()
            if not key:
                continue
            if len(value) >= 2 and value[0] == value[-1] and value[0] in {"'", '"'}:
                value = value[1:-1]

            loaded[key] = value
            if override or key not in os.environ:
                os.environ[key] = value

    return loaded


def openai_timeout_seconds():
    try:
        configured = int(
            os.environ.get("OPENAI_TIMEOUT_SECONDS", DEFAULT_OPENAI_TIMEOUT_SECONDS)
        )
    except (TypeError, ValueError):
        configured = DEFAULT_OPENAI_TIMEOUT_SECONDS
    return max(30, min(configured, 600))


def openai_max_retries():
    try:
        configured = int(
            os.environ.get("OPENAI_MAX_RETRIES", DEFAULT_OPENAI_MAX_RETRIES)
        )
    except (TypeError, ValueError):
        configured = DEFAULT_OPENAI_MAX_RETRIES
    return max(0, min(configured, 10))


def openai_retry_delay_seconds(attempt, retry_after=None):
    if retry_after:
        try:
            return max(1, min(int(retry_after), 30))
        except (TypeError, ValueError):
            pass
    return min(2 ** attempt, 10)


def ai_priority_batch_size():
    try:
        configured = int(
            os.environ.get("OPENAI_PRIORITY_BATCH_SIZE", DEFAULT_AI_PRIORITY_BATCH_SIZE)
        )
    except (TypeError, ValueError):
        configured = DEFAULT_AI_PRIORITY_BATCH_SIZE
    return max(1, min(configured, 25))


def storage_value_for_column(column_name, value):
    if value is None:
        return None

    if column_name == "is_mutcd":
        if isinstance(value, bool):
            return 1 if value else 0
        if isinstance(value, int) and value in {0, 1}:
            return value
        return normalize_edit_value(column_name, str(value))

    if column_name == "priority":
        if isinstance(value, int):
            return normalize_edit_value(column_name, str(value))
        return normalize_edit_value(column_name, str(value))

    if isinstance(value, (dict, list)):
        return json.dumps(value, separators=(",", ":"))
    return str(value)


def shorten_text(value, limit=90):
    if value is None:
        return "NULL"
    value = str(value).replace("\n", "\\n")
    if len(value) <= limit:
        return value
    return value[:limit - 3] + "..."


def unique_values(values):
    seen = set()
    result = []
    for value in values:
        if value in seen:
            continue
        seen.add(value)
        result.append(value)
    return result


def ai_search_terms(question):
    terms = []
    for token in AI_SEARCH_WORD_RE.findall(question.lower()):
        token = token.strip("_-")
        if len(token) < 2 or token in AI_SEARCH_STOP_WORDS:
            continue
        terms.append(token)
    return unique_values(terms)


def ai_question_words(question):
    words = []
    for token in AI_SEARCH_WORD_RE.findall((question or "").lower()):
        token = token.strip("_-")
        if len(token) >= 2:
            words.append(token)
    return set(unique_values(words))


def ai_row_search_text(row):
    return "\n".join(
        str(value).lower()
        for column, value in row.items()
        if column not in AI_SEARCH_EXCLUDED_COLUMNS and value is not None
    )


def ai_row_match_score(row, terms, question):
    if not terms:
        return 0

    question = question.lower()
    text = ai_row_search_text(row)
    code = str(row.get("code", "") or "").lower()
    phrase = str(row.get("phrase", "") or "").lower()
    literal_sequence = str(row.get("literal_sequence", "") or "").lower()
    score = 0

    if code and code in terms:
        score += 80
    elif code and code in question:
        score += 15
    if phrase and phrase in question:
        score += 50

    for term in terms:
        if code and term == code:
            score += 30
        elif code and term in code:
            score += 12

        if phrase and term in phrase:
            score += 6
        if literal_sequence and term in literal_sequence:
            score += 4
        if term in text:
            score += 1

    return score


def broad_ai_context_requested(question):
    question = (question or "").lower()
    terms = set(ai_search_terms(question))
    if "free reign" in question or "free rein" in question:
        return True
    return bool(
        terms
        & {
            "all",
            "assign",
            "bulk",
            "classify",
            "every",
            "implement",
            "populate",
            "prioritize",
            "prioirity",
            "priority",
        }
    )


def priority_batch_requested(question):
    question = (question or "").lower()
    words = ai_question_words(question)
    priority_terms = {
        "prioirity",
        "priorities",
        "prioritise",
        "prioritised",
        "prioritises",
        "prioritising",
        "prioritize",
        "prioritized",
        "prioritizes",
        "prioritizing",
        "priority",
    }
    rank_terms = {"rank", "ranked", "ranking", "score", "scored", "scoring"}
    commonness_terms = {
        "common",
        "commonness",
        "frequency",
        "frequent",
        "importance",
        "important",
        "usage",
    }
    if not (
        words & priority_terms
        or (words & rank_terms and words & commonness_terms)
    ):
        return False
    if "free reign" in question or "free rein" in question:
        return True
    if any(
        phrase in question
        for phrase in (
            "all rows",
            "all signs",
            "each row",
            "each sign",
            "entire table",
            "every row",
            "every sign",
            "whole table",
        )
    ):
        return True
    return bool(words & {
        "all",
        "assign",
        "batch",
        "batches",
        "bulk",
        "classify",
        "classifying",
        "each",
        "every",
        "everything",
        "fill",
        "generate",
        "implement",
        "populate",
        "rows",
        "set",
        "signs",
        "update",
    })


def normalize_ai_operation_wrapper(operation):
    if not isinstance(operation, dict) or len(operation) != 1:
        return operation

    wrapper_type, wrapped_value = next(iter(operation.items()))
    normalized_type = str(wrapper_type).strip().lower()
    if normalized_type not in AI_OPERATION_WRAPPER_KEYS:
        return operation

    if isinstance(wrapped_value, dict):
        normalized = dict(wrapped_value)
    else:
        normalized = {"value": wrapped_value}
    normalized.setdefault("operation", normalized_type)
    return normalized


def parse_ai_json_response(content):
    try:
        payload = json.loads(content)
    except json.JSONDecodeError:
        start = content.find("{")
        end = content.rfind("}")
        if start == -1 or end == -1 or end <= start:
            raise ValueError("AI response was not valid JSON.")
        payload = json.loads(content[start:end + 1])

    if not isinstance(payload, dict):
        raise ValueError("AI response must be a JSON object.")

    answer = payload.get("answer", "")
    operations = payload.get("operations", [])
    if operations is None:
        operations = []
    if not isinstance(operations, list):
        raise ValueError("AI response operations must be a list.")

    return {
        "answer": "" if answer is None else str(answer),
        "operations": operations,
        "raw_response": content,
    }


def json_payload_from_ai_response(content):
    try:
        payload = json.loads(content)
    except json.JSONDecodeError:
        start = content.find("{")
        end = content.rfind("}")
        if start == -1 or end == -1 or end <= start:
            raise ValueError("AI response was not valid JSON.")
        payload = json.loads(content[start:end + 1])

    if not isinstance(payload, dict):
        raise ValueError("AI response must be a JSON object.")
    return payload


def parse_priority_batch_response(content, batch_rows):
    payload = json_payload_from_ai_response(content)
    answer = "" if payload.get("answer") is None else str(payload.get("answer", ""))
    items = (
        payload.get("priorities")
        or payload.get("rows")
        or payload.get("results")
        or payload.get("operations")
        or []
    )
    if not isinstance(items, list):
        raise ValueError("AI priority response must include a list.")

    row_ids = [str(row["id"]) for row in batch_rows]
    rows_by_id = {
        str(row["id"]): row
        for row in batch_rows
    }
    allowed_row_ids = set(row_ids)
    operations = []
    errors = []
    skipped_unchanged = 0
    seen_row_ids = set()

    for index, item in enumerate(items):
        if isinstance(item, (int, str)):
            item = {"priority": item}
        elif isinstance(item, dict):
            item = normalize_ai_operation_wrapper(item)
        else:
            errors.append(f"Priority item {index + 1}: expected an object or integer.")
            continue

        row_id = str(
            item.get("row_id")
            or item.get("id")
            or item.get("target_row_id")
            or ""
        ).strip()
        if not row_id and index < len(row_ids):
            row_id = row_ids[index]
        if row_id not in allowed_row_ids:
            if index < len(row_ids):
                expected_row_id = row_ids[index]
                errors.append(
                    f"Priority item {index + 1}: row_id not in this batch: "
                    f"{row_id}; using batch row order {expected_row_id}"
                )
                row_id = expected_row_id
            else:
                errors.append(f"Priority item {index + 1}: row_id not in this batch: {row_id}")
                continue
        if row_id in seen_row_ids:
            if index < len(row_ids) and row_ids[index] not in seen_row_ids:
                expected_row_id = row_ids[index]
                errors.append(
                    f"Priority item {index + 1}: duplicate row_id: "
                    f"{row_id}; using batch row order {expected_row_id}"
                )
                row_id = expected_row_id
            else:
                errors.append(f"Priority item {index + 1}: duplicate row_id: {row_id}")
                continue

        raw_priority = (
            item.get("priority")
            if "priority" in item
            else item.get(
                "value",
                item.get("new_value", item.get("newValue")),
            )
        )
        if raw_priority is None:
            errors.append(f"Priority item {index + 1}: priority is required")
            continue
        try:
            priority = storage_value_for_column("priority", raw_priority)
        except ValueError as error:
            errors.append(f"Priority item {index + 1}: {error}")
            continue

        seen_row_ids.add(row_id)
        current_row = rows_by_id.get(row_id, {})
        if "priority" in current_row:
            try:
                current_priority = storage_value_for_column(
                    "priority",
                    current_row.get("priority"),
                )
            except ValueError:
                current_priority = current_row.get("priority")
            if current_priority == priority:
                skipped_unchanged += 1
                continue

        operations.append(
            {
                "operation": "update_cell",
                "row_id": row_id,
                "column": "priority",
                "value": priority,
                "reason": str(item.get("reason", "") or "").strip(),
            }
        )

    return {
        "answer": answer,
        "operations": operations,
        "errors": errors,
        "skipped_unchanged": skipped_unchanged,
        "raw_response": content,
    }


def format_ai_debug_response(answer, operations, errors, raw_response):
    sections = [answer or "(No answer returned.)"]

    if errors:
        sections.append(
            "Validation errors:\n" + "\n".join(errors)
        )

    sections.append(
        "Parsed operations:\n"
        + json.dumps(operations, indent=2, ensure_ascii=False)
    )

    if raw_response:
        sections.append(f"Raw AI response:\n{raw_response}")

    return "\n\n".join(sections)


def openai_chat_completion(api_key, model, messages, retry_callback=None):
    payload = {
        "model": model,
        "messages": messages,
        "temperature": 0.1,
        "response_format": {"type": "json_object"},
    }
    request = urllib.request.Request(
        os.environ.get("OPENAI_API_URL", OPENAI_CHAT_COMPLETIONS_URL),
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
        },
        method="POST",
    )

    timeout_seconds = openai_timeout_seconds()
    max_retries = openai_max_retries()
    response_payload = None

    for attempt in range(max_retries + 1):
        try:
            with urllib.request.urlopen(request, timeout=timeout_seconds) as response:
                response_payload = json.loads(response.read().decode("utf-8"))
            break
        except urllib.error.HTTPError as error:
            try:
                detail = error.read().decode("utf-8", "replace")
            except Exception:
                detail = str(error.reason or error.msg or "No error detail returned.")
            try:
                detail_payload = json.loads(detail)
                detail = detail_payload.get("error", {}).get("message", detail)
            except json.JSONDecodeError:
                pass

            if error.code in OPENAI_RETRY_STATUS_CODES and attempt < max_retries:
                delay = openai_retry_delay_seconds(
                    attempt,
                    error.headers.get("Retry-After"),
                )
                if retry_callback:
                    retry_callback(
                        f"OpenAI API error {error.code}; retrying in {delay}s "
                        f"({attempt + 1}/{max_retries})."
                    )
                time.sleep(delay)
                continue

            if error.code in OPENAI_RETRY_STATUS_CODES:
                raise RuntimeError(
                    f"OpenAI API error {error.code} after {attempt + 1} attempt(s): "
                    f"{detail}"
                )
            raise RuntimeError(f"OpenAI API error {error.code}: {detail}")
        except (TimeoutError, socket.timeout):
            if attempt < max_retries:
                delay = openai_retry_delay_seconds(attempt)
                if retry_callback:
                    retry_callback(
                        f"OpenAI API request timed out; retrying in {delay}s "
                        f"({attempt + 1}/{max_retries})."
                    )
                time.sleep(delay)
                continue
            raise RuntimeError(
                f"OpenAI API request timed out after {timeout_seconds} seconds. "
                "For large table edits, try a smaller prompt or increase "
                "OPENAI_TIMEOUT_SECONDS in .env."
            )
        except urllib.error.URLError as error:
            if attempt < max_retries:
                delay = openai_retry_delay_seconds(attempt)
                if retry_callback:
                    retry_callback(
                        f"Could not reach OpenAI API; retrying in {delay}s "
                        f"({attempt + 1}/{max_retries})."
                    )
                time.sleep(delay)
                continue
            if "timed out" in str(error.reason).lower():
                raise RuntimeError(
                    f"OpenAI API request timed out after {timeout_seconds} seconds. "
                    "For large table edits, try a smaller prompt or increase "
                    "OPENAI_TIMEOUT_SECONDS in .env."
                )
            raise RuntimeError(f"Could not reach OpenAI API: {error.reason}")
        except json.JSONDecodeError:
            raise RuntimeError("OpenAI API returned invalid JSON.")

    try:
        return response_payload["choices"][0]["message"]["content"]
    except (KeyError, IndexError, TypeError):
        raise RuntimeError("OpenAI API response did not include message content.")


def create_resource_table(conn, table_name, columns=None):
    columns = columns or DEFAULT_COLUMNS
    definitions = ",\n            ".join(
        column_definition(column_name)
        for column_name in columns
    )
    conn.execute(f"""
        CREATE TABLE {quote_identifier(table_name)} (
            {definitions}
        )
    """)


def rewrite_dump_table_name(sql_content, table_name):
    return INSERT_TABLE_RE.sub(
        lambda match: f"{match.group(1)}{quote_identifier(table_name)}",
        sql_content,
    )


def import_sql_dump(conn, file_path, table_name):
    with open(file_path, "r", encoding="utf-8") as sql_file:
        sql_content = sql_file.read()

    source_table_name = original_table_name(sql_content, table_name)
    columns = source_columns(sql_content)
    create_resource_table(conn, table_name, columns)
    conn.executescript(rewrite_dump_table_name(sql_content, table_name))
    row = conn.execute(
        f"SELECT COUNT(*) FROM {quote_identifier(table_name)}"
    ).fetchone()
    return row[0], source_table_name


def build_resource_database(sql_files, resource_dir=RESOURCE_DIR):
    conn = sqlite3.connect(":memory:")
    imported_tables = {}
    try:
        for file_name in sql_files:
            table_name = table_name_for_file(file_name)
            file_path = os.path.join(resource_dir, file_name)
            row_count, source_table_name = import_sql_dump(conn, file_path, table_name)
            imported_tables[file_name] = {
                "table": table_name,
                "source_table": source_table_name,
                "rows": row_count,
            }
        conn.commit()
    except Exception:
        conn.close()
        raise

    return conn, imported_tables


def dump_table_sql(conn, table_name, output_table_name=None):
    output_table_name = output_table_name or table_name
    columns = [
        row[1]
        for row in conn.execute(f"PRAGMA table_info({quote_identifier(table_name)})")
    ]
    quoted_columns = ", ".join(quote_identifier(column) for column in columns)
    query_columns = ", ".join(quote_identifier(column) for column in columns)
    rows = conn.execute(
        f"SELECT {query_columns} FROM {quote_identifier(table_name)}"
    ).fetchall()

    lines = []
    for row in rows:
        values = ", ".join(
            sql_literal(value, column)
            for column, value in zip(columns, row)
        )
        lines.append(
            f"insert into {quote_identifier(output_table_name)} "
            f"({quoted_columns}) values ({values});"
        )

    return "\n".join(lines) + ("\n" if lines else "")


class Application(tk.Frame):
    def __init__(self, master=None):
        load_env_file()
        super().__init__(master)
        self.master = master
        self.pack(fill=tk.BOTH, expand=True)
        self.db = None
        self.imported_tables = {}
        self.resource_dir = RESOURCE_DIR
        self.selected_sql_file = None
        self.selected_table_name = None
        self.current_columns = []
        self.table_item_ids = {}
        self.cell_editor = None
        self.output_table_name = tk.StringVar()
        self.ai_model = tk.StringVar(
            value=os.environ.get("OPENAI_MODEL", DEFAULT_OPENAI_MODEL)
        )
        self.ai_status = tk.StringVar(value=self.ai_api_status_text())
        self.ai_progress_value = tk.DoubleVar(value=0)
        self.ai_progress_detail = tk.StringVar(value="")
        self.ai_pending_status = tk.StringVar(value="No pending AI changes.")
        self.ai_auto_apply = tk.BooleanVar(value=True)
        self.ai_request_running = False
        self.pending_ai_changes = []
        self.pending_ai_table_name = None
        self.create_widgets()
        self.sql_files = []
        self.load_sql_files()

    def create_widgets(self):
        # Frame for file list and buttons
        file_frame = tk.Frame(self)
        file_frame.pack(side=tk.LEFT, fill=tk.Y, padx=5, pady=5)

        self.sql_listbox = tk.Listbox(file_frame)
        self.sql_listbox.pack(side=tk.TOP, fill=tk.Y, expand=True)
        self.sql_listbox.bind('<<ListboxSelect>>', self.on_sql_file_select)

        refresh_button = tk.Button(file_frame, text="Refresh SQL Files", command=self.load_sql_files)
        refresh_button.pack(side=tk.TOP, pady=5)

        # Notebook for tabs
        content_frame = tk.Frame(self)
        content_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=5, pady=5)

        button_menu = tk.Frame(content_frame)
        button_menu.pack(side=tk.TOP, fill=tk.X, pady=(0, 5))

        tk.Label(button_menu, text="Output table").pack(side=tk.LEFT)
        output_table_entry = tk.Entry(button_menu, textvariable=self.output_table_name)
        output_table_entry.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(5, 8))

        save_button = tk.Button(button_menu, text="Save", command=self.save_selected_sql_dump)
        save_button.pack(side=tk.RIGHT)

        remove_column_button = tk.Button(button_menu, text="Remove Column", command=self.remove_column)
        remove_column_button.pack(side=tk.RIGHT, padx=(0, 5))

        remove_row_button = tk.Button(button_menu, text="Remove Row", command=self.remove_selected_rows)
        remove_row_button.pack(side=tk.RIGHT, padx=(0, 5))

        add_column_button = tk.Button(button_menu, text="Add Column", command=self.add_column)
        add_column_button.pack(side=tk.RIGHT, padx=(0, 5))

        add_row_button = tk.Button(button_menu, text="Add Row", command=self.add_row)
        add_row_button.pack(side=tk.RIGHT, padx=(0, 5))

        self.notebook = ttk.Notebook(content_frame)
        self.notebook.pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        table_view_frame = tk.Frame(self.notebook)
        self.notebook.add(table_view_frame, text="Table View")

        self.table_status = tk.StringVar(value="Loading SQL resources...")
        tk.Label(table_view_frame, textvariable=self.table_status, anchor=tk.W).pack(
            side=tk.TOP,
            fill=tk.X,
            padx=5,
            pady=(5, 0),
        )

        table_frame = tk.Frame(table_view_frame)
        table_frame.pack(side=tk.TOP, fill=tk.BOTH, expand=True, padx=5, pady=5)

        self.table = ttk.Treeview(table_frame, show="headings")
        ysb = ttk.Scrollbar(table_frame, orient=tk.VERTICAL, command=self.table.yview)
        xsb = ttk.Scrollbar(table_frame, orient=tk.HORIZONTAL, command=self.table.xview)
        self.table.configure(yscrollcommand=ysb.set, xscrollcommand=xsb.set)
        self.table.bind("<Double-1>", self.start_cell_edit)

        xsb.pack(side=tk.BOTTOM, fill=tk.X)
        ysb.pack(side=tk.RIGHT, fill=tk.Y)
        self.table.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.table.tag_configure("ai_pending", background="#d8f5df", foreground="#14532d")

        ai_frame = tk.Frame(self.notebook)
        self.notebook.add(ai_frame, text="AI Assistant")
        self.create_ai_widgets(ai_frame)

    def create_ai_widgets(self, parent):
        question_frame = tk.Frame(parent)
        question_frame.pack(side=tk.TOP, fill=tk.X, padx=8, pady=(8, 4))

        tk.Label(question_frame, text="Question").pack(side=tk.TOP, anchor=tk.W)
        self.ai_question_text = tk.Text(question_frame, height=5, wrap=tk.WORD)
        self.ai_question_text.pack(side=tk.TOP, fill=tk.X, expand=True, pady=(2, 6))

        controls = tk.Frame(question_frame)
        controls.pack(side=tk.TOP, fill=tk.X)

        tk.Label(controls, text="Model").pack(side=tk.LEFT)
        model_entry = tk.Entry(controls, textvariable=self.ai_model, width=24)
        model_entry.pack(side=tk.LEFT, padx=(5, 8))

        self.ask_ai_button = tk.Button(controls, text="Ask AI", command=self.ask_ai)
        self.ask_ai_button.pack(side=tk.LEFT)

        tk.Checkbutton(
            controls,
            text="Apply automatically",
            variable=self.ai_auto_apply,
        ).pack(side=tk.LEFT, padx=(8, 0))

        tk.Label(controls, textvariable=self.ai_status, anchor=tk.W).pack(
            side=tk.LEFT,
            fill=tk.X,
            expand=True,
            padx=(10, 0),
        )

        progress_frame = tk.Frame(question_frame)
        progress_frame.pack(side=tk.TOP, fill=tk.X, pady=(4, 0))
        self.ai_progress_bar = ttk.Progressbar(
            progress_frame,
            mode="determinate",
            maximum=100,
            variable=self.ai_progress_value,
        )
        self.ai_progress_bar.pack(side=tk.LEFT, fill=tk.X, expand=True)
        tk.Label(
            progress_frame,
            textvariable=self.ai_progress_detail,
            width=12,
            anchor=tk.E,
        ).pack(side=tk.RIGHT, padx=(8, 0))

        answer_frame = tk.Frame(parent)
        answer_frame.pack(side=tk.TOP, fill=tk.BOTH, expand=True, padx=8, pady=4)

        tk.Label(answer_frame, text="Answer").pack(side=tk.TOP, anchor=tk.W)
        self.ai_answer_text = tk.Text(answer_frame, height=8, wrap=tk.WORD, state=tk.DISABLED)
        answer_scrollbar = ttk.Scrollbar(
            answer_frame,
            orient=tk.VERTICAL,
            command=self.ai_answer_text.yview,
        )
        self.ai_answer_text.configure(yscrollcommand=answer_scrollbar.set)
        answer_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.ai_answer_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        changes_frame = tk.Frame(parent)
        changes_frame.pack(side=tk.BOTTOM, fill=tk.BOTH, padx=8, pady=(4, 8))

        header = tk.Frame(changes_frame)
        header.pack(side=tk.TOP, fill=tk.X)
        tk.Label(header, text="Pending changes").pack(side=tk.LEFT)
        tk.Label(header, textvariable=self.ai_pending_status, anchor=tk.E).pack(
            side=tk.RIGHT,
            fill=tk.X,
            expand=True,
        )

        self.ai_changes_table = ttk.Treeview(
            changes_frame,
            columns=("operation", "target", "change", "reason"),
            show="headings",
            height=7,
        )
        self.ai_changes_table.heading("operation", text="Operation")
        self.ai_changes_table.heading("target", text="Target")
        self.ai_changes_table.heading("change", text="Change")
        self.ai_changes_table.heading("reason", text="Reason")
        self.ai_changes_table.column("operation", width=90, stretch=False)
        self.ai_changes_table.column("target", width=180, stretch=False)
        self.ai_changes_table.column("change", width=360, stretch=True)
        self.ai_changes_table.column("reason", width=220, stretch=True)
        self.ai_changes_table.tag_configure("pending", foreground="#0f7b2f")

        changes_scrollbar = ttk.Scrollbar(
            changes_frame,
            orient=tk.VERTICAL,
            command=self.ai_changes_table.yview,
        )
        self.ai_changes_table.configure(yscrollcommand=changes_scrollbar.set)
        changes_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.ai_changes_table.pack(side=tk.TOP, fill=tk.BOTH, expand=True, pady=(4, 6))

        action_frame = tk.Frame(changes_frame)
        action_frame.pack(side=tk.BOTTOM, fill=tk.X)
        self.deny_ai_button = tk.Button(
            action_frame,
            text="Deny",
            command=self.deny_ai_changes,
            state=tk.DISABLED,
        )
        self.deny_ai_button.pack(side=tk.RIGHT)
        self.approve_ai_button = tk.Button(
            action_frame,
            text="Approve",
            command=self.approve_ai_changes,
            state=tk.DISABLED,
        )
        self.approve_ai_button.pack(side=tk.RIGHT, padx=(0, 5))

    def ai_api_status_text(self):
        if os.environ.get("OPENAI_API_KEY"):
            return "OPENAI_API_KEY loaded"
        if os.path.exists(ENV_FILE):
            return "OPENAI_API_KEY missing from .env"
        return "Create .env with OPENAI_API_KEY"

    def set_ai_answer(self, text):
        self.ai_answer_text.configure(state=tk.NORMAL)
        self.ai_answer_text.delete("1.0", tk.END)
        self.ai_answer_text.insert("1.0", text)
        self.ai_answer_text.configure(state=tk.DISABLED)

    def set_ai_busy(self, busy):
        self.ai_request_running = busy
        state = tk.DISABLED if busy else tk.NORMAL
        self.ask_ai_button.configure(state=state)
        if not busy:
            self.stop_ai_progress()

    def start_ai_progress(self, status, total=None):
        self.ai_status.set(status)
        self.ai_progress_bar.stop()
        self.ai_progress_value.set(0)
        if total:
            self.ai_progress_bar.configure(mode="determinate", maximum=total)
            self.ai_progress_detail.set(f"0/{total}")
        else:
            self.ai_progress_bar.configure(mode="indeterminate", maximum=100)
            self.ai_progress_detail.set("Working")
            self.ai_progress_bar.start(12)

    def update_ai_progress(self, status=None, current=None, total=None):
        if status:
            self.ai_status.set(status)
        if total:
            self.ai_progress_bar.stop()
            self.ai_progress_bar.configure(mode="determinate", maximum=total)
            if current is None:
                current = self.ai_progress_value.get()
            self.ai_progress_detail.set(f"{int(current)}/{total}")
        elif current is not None:
            self.ai_progress_detail.set(str(int(current)))

        if current is not None:
            self.ai_progress_value.set(current)
            self.update_idletasks()

    def stop_ai_progress(self):
        if not hasattr(self, "ai_progress_bar"):
            return
        self.ai_progress_bar.stop()
        self.ai_progress_bar.configure(mode="determinate", maximum=100)
        self.ai_progress_value.set(0)
        self.ai_progress_detail.set("")

    def ask_ai(self):
        if self.ai_request_running:
            return
        if not self.require_selected_table("Ask AI"):
            return

        load_env_file(override=True)
        self.ai_status.set(self.ai_api_status_text())
        api_key = os.environ.get("OPENAI_API_KEY")
        if not api_key:
            messagebox.showwarning(
                "Ask AI",
                "Set OPENAI_API_KEY in .env before asking AI.",
            )
            return

        question = self.ai_question_text.get("1.0", tk.END).strip()
        if not question:
            messagebox.showwarning("Ask AI", "Enter a question first.")
            return

        model = self.ai_model.get().strip()
        if not model:
            messagebox.showwarning("Ask AI", "Enter an OpenAI model name.")
            return

        if priority_batch_requested(question):
            self.set_ai_busy(True)
            self.start_ai_progress("Preparing priority batches...")
            self.set_ai_answer("Collecting rows for priority batch assignment...")
            self.update_idletasks()
            try:
                priority_rows = self.current_priority_batch_rows()
            except sqlite3.Error as error:
                self.set_ai_busy(False)
                messagebox.showerror("Ask AI", f"Could not build priority rows: {error}")
                return
            if not priority_rows:
                self.set_ai_busy(False)
                messagebox.showwarning("Ask AI", "No rows are available for priority assignment.")
                return

            batch_size = ai_priority_batch_size()
            batch_count = (len(priority_rows) + batch_size - 1) // batch_size
            self.start_ai_progress(
                f"Asking AI for priorities in {batch_count} batch(es)...",
                total=batch_count,
            )
            self.set_ai_answer(
                f"Preparing priority updates for {len(priority_rows)} row(s) "
                f"in {batch_count} batch(es)."
            )
            worker = threading.Thread(
                target=self.request_ai_priority_batches,
                args=(
                    api_key,
                    model,
                    question,
                    priority_rows,
                    batch_size,
                    self.selected_table_name,
                    "priority" in self.current_columns,
                ),
                daemon=True,
            )
            worker.start()
            return

        try:
            messages = self.build_ai_messages(question)
        except sqlite3.Error as error:
            messagebox.showerror("Ask AI", f"Could not build table context: {error}")
            return

        self.set_ai_busy(True)
        self.start_ai_progress("Asking AI...")
        self.set_ai_answer("AI request is running...")
        worker = threading.Thread(
            target=self.request_ai_response,
            args=(api_key, model, messages),
            daemon=True,
        )
        worker.start()

    def request_ai_response(self, api_key, model, messages):
        try:
            content = openai_chat_completion(
                api_key,
                model,
                messages,
                retry_callback=lambda status: self.after(
                    0,
                    self.update_ai_progress,
                    status,
                ),
            )
            payload = parse_ai_json_response(content)
        except Exception as error:
            self.after(0, self.handle_ai_error, str(error))
            return

        self.after(0, self.handle_ai_response, payload)

    def request_ai_priority_batches(
        self,
        api_key,
        model,
        question,
        rows,
        batch_size,
        table_name,
        priority_column_exists,
    ):
        operations = []
        answers = []
        raw_responses = []
        parse_errors = []
        skipped_unchanged_count = 0

        if not priority_column_exists:
            operations.append(
                {
                    "operation": "add_column",
                    "column": "priority",
                    "data_type": "integer",
                    "default_value": None,
                    "reason": "Add priority column for batch priority assignment.",
                }
            )

        batch_count = (len(rows) + batch_size - 1) // batch_size
        try:
            for batch_index, start in enumerate(range(0, len(rows), batch_size), start=1):
                batch_rows = rows[start:start + batch_size]
                self.after(
                    0,
                    self.update_ai_progress,
                    f"Asking AI for priorities batch {batch_index}/{batch_count}...",
                    batch_index - 1,
                    batch_count,
                )
                messages = self.build_ai_priority_batch_messages(
                    question,
                    batch_rows,
                    batch_index,
                    batch_count,
                )
                content = openai_chat_completion(
                    api_key,
                    model,
                    messages,
                    retry_callback=lambda status, current_batch=batch_index: self.after(
                        0,
                        self.update_ai_progress,
                        f"Batch {current_batch}/{batch_count}: {status}",
                        current_batch - 1,
                        batch_count,
                    ),
                )
                parsed = parse_priority_batch_response(content, batch_rows)
                operations.extend(parsed["operations"])
                if parsed["answer"]:
                    answers.append(f"Batch {batch_index}: {parsed['answer']}")
                if parsed["errors"]:
                    parse_errors.extend(
                        f"Batch {batch_index}: {error}"
                        for error in parsed["errors"]
                    )
                skipped_unchanged_count += parsed.get("skipped_unchanged", 0)
                raw_responses.append(f"Batch {batch_index} raw response:\n{content}")
                self.after(
                    0,
                    self.update_ai_progress,
                    f"Parsed priorities batch {batch_index}/{batch_count}.",
                    batch_index,
                    batch_count,
                )
        except Exception as error:
            self.after(0, self.handle_ai_error, str(error))
            return

        if not any(operation.get("operation") == "update_cell" for operation in operations):
            operations = []

        answer = (
            f"Prepared priority updates for {len(rows)} row(s) "
            f"in {batch_count} batch(es)."
        )
        if skipped_unchanged_count:
            answer += f"\nSkipped {skipped_unchanged_count} unchanged priority value(s)."
        if answers:
            answer += "\n\n" + "\n".join(answers)
        if parse_errors:
            answer += "\n\nBatch parse notes:\n" + "\n".join(parse_errors)

        payload = {
            "answer": answer,
            "operations": operations,
            "raw_response": "\n\n".join(raw_responses),
            "table_name": table_name,
        }
        self.after(
            0,
            self.update_ai_progress,
            "Staging AI priority changes...",
            batch_count,
            batch_count,
        )
        self.after(0, self.handle_ai_response, payload)

    def handle_ai_error(self, error_message):
        self.set_ai_busy(False)
        self.ai_status.set("AI request failed")
        messagebox.showerror("Ask AI", error_message)

    def handle_ai_response(self, payload):
        self.set_ai_busy(False)
        payload_table_name = payload.get("table_name")
        if payload_table_name and payload_table_name != self.selected_table_name:
            self.ai_status.set("AI response ignored because the selected table changed.")
            messagebox.showwarning(
                "Ask AI",
                "The selected table changed before the AI response returned. "
                "Ask again on the current table.",
            )
            return

        answer = payload.get("answer", "").strip()
        self.set_ai_answer(answer or "(No answer returned.)")

        operations = payload.get("operations", [])
        raw_response = payload.get("raw_response", "")
        if not operations:
            self.ai_status.set(
                "AI returned no table changes. Select rows or mention a code/phrase."
            )
            return

        changes, errors = self.stage_ai_operations(operations)
        if changes:
            status = f"AI proposed {len(changes)} valid change(s)."
            if errors:
                status += f" {len(errors)} operation(s) skipped."
            self.ai_status.set(status)
            if self.ai_auto_apply.get():
                self.approve_ai_changes(show_message=False)
        else:
            self.ai_status.set("AI did not produce any valid table changes.")

        if errors:
            self.set_ai_answer(
                format_ai_debug_response(
                    answer,
                    operations,
                    errors,
                    raw_response,
                )
            )
            messagebox.showwarning(
                "AI Change Validation",
                "\n".join(errors[:8])
                + "\n\nFull AI response is shown in the Answer box.",
            )

    def build_ai_messages(self, question):
        context = self.current_ai_table_context(question)
        system_prompt = (
            "You are an assistant embedded in a local SQLite table editor. "
            "Answer the user's question and, when the user clearly asks for data edits, "
            "return table changes as JSON operations for the app to apply. "
            "Return JSON only with this shape: "
            '{"answer":"string","operations":[...]}. '
            "Valid operation types are add_column, update_cell, update_row, add_row, and delete_row. "
            "For add_column use column or name, optional data_type, optional default_value, and optional reason. "
            "For update_cell use row_id, column, value, and optional reason. "
            "For update_row use row_id, values, and optional reason. "
            "For add_row use values and optional reason; values must use existing column names. "
            "For delete_row use row_id and optional reason. "
            "Never return SQL. Never invent row ids for updates or deletes. "
            "Only update or delete row_ids present in table_context.rows. "
            "When the user asks for a new field such as priority, first return an add_column "
            "operation and then update_cell or update_row operations for the provided rows. "
            "Priority values must be integers from 1 to 5. "
            "For add_row, omit id or set id to an empty string when a new id should be generated. "
            "When the user gives discretion, says free reign/free rein, or asks you to assign/classify/populate, "
            "make reasonable choices yourself and return the edit operations; do not ask the user for values. "
            "Do not wrap operations inside keys like add_column; each operation object must include an operation field. "
            "If you are not certain, return an answer with an empty operations list."
        )
        user_payload = {
            "question": question,
            "table_context": context,
        }
        return [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": json.dumps(user_payload, indent=2)},
        ]

    def build_ai_priority_batch_messages(self, question, rows, batch_index, batch_count):
        system_prompt = (
            "You assign priority values for rows in a local SQLite table editor. "
            "Return JSON only with this exact shape: "
            '{"answer":"string","priorities":[{"row_id":"string","priority":1,"reason":"string"}]}. '
            "Use only row_id values from the provided rows. Do not invent, edit, shorten, "
            "or reformat row_id values. Return one priority item for each provided row. "
            "Priority must be an integer from 1 to 5. Follow the user's scale exactly; "
            "if the user did not define the scale, use 1 for least common and 5 for most common. "
            "The application will update the database using only the priorities list you return; "
            "priority values written only in answer text will not change the table. "
            "Do not return SQL or generic table edit operations."
        )
        user_payload = {
            "original_task": question,
            "batch": batch_index,
            "batch_count": batch_count,
            "rows": rows,
        }
        return [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": json.dumps(user_payload, indent=2)},
        ]

    def current_ai_table_context(self, question=""):
        columns = list(self.current_columns)
        row_limit = self.ai_context_row_limit()
        if broad_ai_context_requested(question):
            row_limit = max(row_limit, min(self.current_row_count(), 200))
        selected_row_ids = [
            self.table_item_ids[item_id]
            for item_id in self.table.selection()
            if item_id in self.table_item_ids
        ]

        rows = []
        scope = "selected_rows" if selected_row_ids else "first_rows"
        if selected_row_ids:
            for row_id in selected_row_ids[:row_limit]:
                row_dict = self.fetch_row_dict(row_id, columns=columns)
                if row_dict is not None:
                    rows.append(row_dict)
        elif broad_ai_context_requested(question):
            rows = self.first_ai_rows(columns, row_limit)
            scope = "broad_first_rows"
        else:
            rows = self.prompt_matched_ai_rows(question, columns, row_limit)
            if rows:
                scope = "prompt_matches"
            else:
                rows = self.first_ai_rows(columns, row_limit)

        return {
            "table_name": self.selected_table_name,
            "columns": columns,
            "row_count": self.current_row_count(),
            "context_scope": scope,
            "included_row_count": len(rows),
            "rows": [
                {
                    column: self.ai_context_cell_value(column, value)
                    for column, value in row.items()
                }
                for row in rows
            ],
        }

    def current_priority_batch_rows(self):
        if "id" not in self.current_columns:
            return []

        priority_columns = [
            column for column in [
                "id",
                "category",
                "code",
                "phrase",
                "literal_sequence",
                "itis_sequence",
                "variables",
                "priority",
            ]
            if column in self.current_columns
        ]

        selected_row_ids = [
            self.table_item_ids[item_id]
            for item_id in self.table.selection()
            if item_id in self.table_item_ids
        ]
        if selected_row_ids:
            rows = []
            for row_id in selected_row_ids:
                row = self.fetch_row_dict(row_id, columns=priority_columns)
                if row is not None:
                    rows.append(row)
            return rows

        query_columns = ", ".join(
            quote_identifier(column)
            for column in priority_columns
        )
        fetched_rows = self.db.execute(
            f"""
            SELECT {query_columns}
            FROM {quote_identifier(self.selected_table_name)}
            """
        ).fetchall()
        return [dict(zip(priority_columns, row)) for row in fetched_rows]

    def first_ai_rows(self, columns, row_limit):
        if not columns:
            return []

        query_columns = ", ".join(quote_identifier(column) for column in columns)
        fetched_rows = self.db.execute(
            f"""
            SELECT {query_columns}
            FROM {quote_identifier(self.selected_table_name)}
            LIMIT ?
            """,
            (row_limit,),
        ).fetchall()
        return [dict(zip(columns, row)) for row in fetched_rows]

    def prompt_matched_ai_rows(self, question, columns, row_limit):
        terms = ai_search_terms(question or "")
        if not terms or "id" not in columns:
            return []

        search_columns = [
            column for column in columns
            if column not in AI_SEARCH_EXCLUDED_COLUMNS
        ]
        query_columns = ", ".join(
            quote_identifier(column)
            for column in search_columns
        )
        fetched_rows = self.db.execute(
            f"""
            SELECT {query_columns}
            FROM {quote_identifier(self.selected_table_name)}
            """
        ).fetchall()

        scored_rows = []
        for row in fetched_rows:
            row_dict = dict(zip(search_columns, row))
            score = ai_row_match_score(row_dict, terms, question or "")
            if score > 0:
                scored_rows.append((score, row_dict))

        scored_rows.sort(
            key=lambda item: (
                -item[0],
                str(item[1].get("code", "") or ""),
                str(item[1].get("phrase", "") or ""),
            )
        )

        rows = []
        seen_row_ids = set()
        for _, row_dict in scored_rows:
            if len(rows) >= row_limit:
                break
            row_id = row_dict.get("id")
            if row_id in seen_row_ids:
                continue
            seen_row_ids.add(row_id)
            full_row = self.fetch_row_dict(row_id, columns=columns)
            if full_row is not None:
                rows.append(full_row)

        return rows

    def ai_context_row_limit(self):
        try:
            configured = int(
                os.environ.get("OPENAI_MAX_CONTEXT_ROWS", DEFAULT_AI_CONTEXT_ROWS)
            )
        except (TypeError, ValueError):
            configured = DEFAULT_AI_CONTEXT_ROWS
        return max(1, min(configured, 200))

    def ai_context_cell_value(self, column_name, value):
        if value is None:
            return None
        if column_name == "svg_template" and value:
            return f"[SVG omitted: {len(str(value))} chars]"
        if isinstance(value, (int, float)):
            return value

        value = str(value)
        if len(value) > MAX_AI_CELL_CHARS:
            return value[:MAX_AI_CELL_CHARS - 3] + "..."
        return value

    def fetch_row_dict(self, row_id, table_name=None, columns=None):
        table_name = table_name or self.selected_table_name
        columns = columns or self.current_columns
        if not table_name or "id" not in columns:
            return None

        query_columns = ", ".join(quote_identifier(column) for column in columns)
        row = self.db.execute(
            f"""
            SELECT {query_columns}
            FROM {quote_identifier(table_name)}
            WHERE {quote_identifier("id")} = ?
            """,
            (row_id,),
        ).fetchone()
        if row is None:
            return None
        return dict(zip(columns, row))

    def stage_ai_operations(self, operations):
        if self.pending_ai_changes:
            replace = messagebox.askyesno(
                "Replace Pending AI Changes",
                "Discard the current pending AI changes and stage the new proposal?",
            )
            if not replace:
                return [], ["Existing pending AI changes were kept."]
            self.clear_ai_pending_changes(refresh=True)

        changes = []
        errors = []
        staged_add_row_ids = set()
        staged_columns = {}
        for index, operation in enumerate(operations, start=1):
            try:
                built_changes = self.build_ai_change(
                    operation,
                    staged_add_row_ids,
                    staged_columns,
                )
            except (KeyError, TypeError, ValueError) as error:
                errors.append(f"Operation {index}: {error}")
                continue
            if isinstance(built_changes, list):
                changes.extend(built_changes)
            else:
                changes.append(built_changes)

        self.pending_ai_changes = changes
        self.pending_ai_table_name = self.selected_table_name if changes else None
        self.render_pending_ai_changes()
        self.apply_pending_ai_preview()
        return changes, errors

    def build_ai_change(self, operation, staged_add_row_ids, staged_columns):
        if not isinstance(operation, dict):
            raise ValueError("operation must be an object")
        operation = dict(normalize_ai_operation_wrapper(operation))
        priority_key = next(
            (key for key in PRIORITY_VALUE_KEYS if key in operation),
            None,
        )
        if priority_key and "priority" not in operation:
            operation["priority"] = operation[priority_key]

        raw_operation_type = str(
            operation.get("operation")
            or operation.get("action")
            or operation.get("type")
            or ""
        ).strip().lower()
        if (
            raw_operation_type in {"int", "integer", "text"}
            and any(key in operation for key in {"column", "column_name", "field", "name"})
            and not any(key in operation for key in {"code", "phrase", "row_id", "sign", "target_phrase"})
        ):
            operation_type = "add_column"
        elif raw_operation_type:
            operation_type = AI_OPERATION_TYPE_ALIASES.get(
                raw_operation_type,
                raw_operation_type,
            )
        else:
            operation_type = self.infer_ai_operation_type(operation)
        reason = str(operation.get("reason", "") or "").strip()

        if operation_type in {"assign_priority", "set_priority", "update_priority"}:
            operation = dict(operation)
            operation.setdefault("column", "priority")
            if "value" not in operation and "priority" in operation:
                operation["value"] = operation["priority"]
            operation_type = "update_cell"

        if operation_type == "add_column":
            column = str(
                operation.get("column")
                or operation.get("name")
                or operation.get("field")
                or operation.get("column_name")
                or ""
            ).strip()
            if not column and "priority" in raw_operation_type:
                column = "priority"
            if not column and "priority" in operation:
                column = "priority"
            column = unquote_identifier(column)

            data_type = str(operation.get("data_type") or operation.get("type_hint") or "").strip()
            type_value = str(operation.get("type") or "").strip().lower()
            if (
                not data_type
                and raw_operation_type != type_value
                and type_value in {"int", "integer", "text"}
            ):
                data_type = type_value
            if column == "priority" and not data_type:
                data_type = "integer"

            return self.build_ai_add_column_change(
                column,
                data_type,
                operation.get(
                    "default_value",
                    operation.get("default", default_value_for_column(column)),
                ),
                (
                    "default_value" in operation
                    or "default" in operation
                    or default_value_for_column(column) is not None
                ),
                reason,
                staged_columns,
            )

        if operation_type == "update_cell":
            row_id = self.resolve_ai_row_id(operation)
            column = str(
                operation.get("column")
                or operation.get("field")
                or operation.get("column_name")
                or ""
            ).strip()
            if not column and "priority" in raw_operation_type:
                column = "priority"
            if not column and "priority" in operation:
                column = "priority"
            column = unquote_identifier(column)
            prelude_changes = []
            if column == "priority" and column not in self.current_columns and column not in staged_columns:
                prelude_changes.append(
                    self.build_ai_add_column_change(
                        "priority",
                        "integer",
                        None,
                        False,
                        "Add priority column for AI priority updates.",
                        staged_columns,
                    )
                )
            if column not in self.current_columns and column not in staged_columns:
                raise ValueError(f"unknown column: {column}")
            if column == "id":
                raise ValueError("AI cannot update id values")

            raw_value = operation.get(
                "value",
                operation.get(
                    "new_value",
                    operation.get("newValue", operation.get(column)),
                ),
            )
            update_change = self.build_ai_update_cell_change(
                row_id,
                column,
                raw_value,
                reason,
                staged_columns,
            )
            return prelude_changes + [update_change] if prelude_changes else update_change

        if operation_type == "update_row":
            row_id = self.resolve_ai_row_id(operation)
            raw_values = (
                operation.get("values")
                or operation.get("updates")
                or operation.get("fields")
                or {}
            )
            if raw_values is None:
                raw_values = {}
            if not isinstance(raw_values, dict):
                raise ValueError("update_row values must be an object")
            raw_values = {
                unquote_identifier(str(column).strip()): value
                for column, value in raw_values.items()
            }

            prelude_changes = []
            if (
                "priority" in raw_values
                and "priority" not in self.current_columns
                and "priority" not in staged_columns
            ):
                prelude_changes.append(
                    self.build_ai_add_column_change(
                        "priority",
                        "integer",
                        None,
                        False,
                        "Add priority column for AI priority updates.",
                        staged_columns,
                    )
                )

            valid_columns = set(self.current_columns) | set(staged_columns.keys())
            if not raw_values:
                raw_values = {
                    column: operation[column]
                    for column in valid_columns
                    if column in operation and column != "id"
                }
            unknown_columns = [
                column for column in raw_values.keys()
                if column not in valid_columns
            ]
            if unknown_columns:
                raise ValueError(f"unknown update_row column(s): {', '.join(unknown_columns)}")

            changes = []
            for column, raw_value in raw_values.items():
                if column == "id":
                    raise ValueError("AI cannot update id values")
                changes.append(
                    self.build_ai_update_cell_change(
                        row_id,
                        unquote_identifier(column),
                        raw_value,
                        reason,
                        staged_columns,
                    )
                )
            if not changes:
                raise ValueError("update_row requires at least one value")
            return prelude_changes + changes

        if operation_type == "add_row":
            if "id" not in self.current_columns:
                raise ValueError("add_row requires an id column")

            raw_values = operation.get("values", operation.get("row", {}))
            if raw_values is None:
                raw_values = {}
            if not isinstance(raw_values, dict):
                raise ValueError("add_row values must be an object")
            raw_values = {
                unquote_identifier(str(column).strip()): value
                for column, value in raw_values.items()
            }

            allowed_columns = set(self.current_columns) | set(staged_columns.keys())
            unknown_columns = [
                column for column in raw_values.keys()
                if column not in allowed_columns
            ]
            if unknown_columns:
                raise ValueError(f"unknown add_row column(s): {', '.join(unknown_columns)}")

            row_columns = list(self.current_columns) + [
                column for column in staged_columns.keys()
                if column not in self.current_columns
            ]
            values = {}
            for column in row_columns:
                raw_value = raw_values.get(column, default_value_for_column(column))
                if column == "id" and (raw_value is None or str(raw_value).strip() == ""):
                    raw_value = str(uuid.uuid4())
                values[column] = storage_value_for_column(column, raw_value)

            row_id = str(values["id"]).strip()
            if not row_id:
                row_id = str(uuid.uuid4())
                values["id"] = row_id
            if self.fetch_row_dict(row_id) is not None or row_id in staged_add_row_ids:
                raise ValueError(f"add_row id already exists: {row_id}")
            staged_add_row_ids.add(row_id)

            return {
                "type": "add_row",
                "table": self.selected_table_name,
                "row_id": row_id,
                "values": values,
                "columns": row_columns,
                "reason": reason,
            }

        if operation_type == "delete_row":
            row_id = self.resolve_ai_row_id(operation)

            row = self.fetch_row_dict(row_id)
            if row is None:
                raise ValueError(f"row not found: {row_id}")

            return {
                "type": "delete_row",
                "table": self.selected_table_name,
                "columns": list(self.current_columns),
                "row_id": row_id,
                "row_values": row,
                "reason": reason,
            }

        raise ValueError(f"unsupported operation type: {operation_type}")

    def infer_ai_operation_type(self, operation):
        target_keys = {
            "code",
            "id",
            "name",
            "phrase",
            "row_id",
            "sign",
            "target_code",
            "target_phrase",
            "target_row_id",
        }
        has_target = any(operation.get(key) for key in target_keys)
        if has_target and "priority" in operation:
            return "update_cell"
        if has_target and any(key in operation for key in {"values", "updates", "fields"}):
            return "update_row"
        if has_target:
            editable_columns = (
                set(self.current_columns)
                | set(INTEGER_COLUMNS)
                | {"priority"}
            )
            inferred_columns = [
                key for key in operation.keys()
                if key in editable_columns and key != "id"
            ]
            if len(inferred_columns) == 1:
                return "update_cell"
            if inferred_columns:
                return "update_row"
        if any(key in operation for key in {"column", "column_name", "field", "name"}):
            return "add_column"
        if any(key in operation for key in {"row", "values"}):
            return "add_row"
        return ""

    def build_ai_add_column_change(
        self,
        column,
        data_type,
        raw_default,
        default_was_provided,
        reason,
        staged_columns,
    ):
        column = unquote_identifier(str(column or "").strip())
        validation_error = validate_column_name(column)
        if validation_error:
            raise ValueError(validation_error)
        if column in self.current_columns:
            raise ValueError(f"column already exists: {column}")
        if column in staged_columns:
            raise ValueError(f"column already staged: {column}")

        if column == "priority" and not data_type:
            data_type = "integer"

        default_value = (
            storage_value_for_column(column, raw_default)
            if default_was_provided or raw_default is not None
            else None
        )
        staged_columns[column] = {
            "data_type": data_type,
            "default_value": default_value,
        }
        return {
            "type": "add_column",
            "table": self.selected_table_name,
            "column": column,
            "data_type": data_type,
            "default_value": default_value,
            "reason": reason,
        }

    def resolve_ai_row_id(self, operation):
        row_id = str(
            operation.get("row_id")
            or operation.get("id")
            or operation.get("target_row_id")
            or ""
        ).strip()
        if row_id:
            return row_id

        code = str(operation.get("code") or operation.get("target_code") or "").strip()
        if code:
            row_id = self.find_unique_row_id("code", code)
            if row_id:
                return row_id

        phrase = str(
            operation.get("phrase")
            or operation.get("target_phrase")
            or operation.get("sign")
            or operation.get("name")
            or ""
        ).strip()
        if phrase:
            row_id = self.find_unique_row_id("phrase", phrase)
            if row_id:
                return row_id

        raise ValueError("operation requires row_id, code, or exact phrase")

    def find_unique_row_id(self, column, value):
        if "id" not in self.current_columns or column not in self.current_columns:
            return None
        rows = self.db.execute(
            f"""
            SELECT {quote_identifier("id")}
            FROM {quote_identifier(self.selected_table_name)}
            WHERE lower({quote_identifier(column)}) = lower(?)
            """,
            (value,),
        ).fetchall()
        if not rows:
            return None
        if len(rows) > 1:
            raise ValueError(f"{column} matched multiple rows: {value}")
        return rows[0][0]

    def build_ai_update_cell_change(self, row_id, column, raw_value, reason, staged_columns):
        column_exists = column in self.current_columns
        if not column_exists and column not in staged_columns:
            raise ValueError(f"unknown column: {column}")

        row = self.fetch_row_dict(row_id)
        if row is None:
            raise ValueError(f"row not found: {row_id}")

        new_value = storage_value_for_column(column, raw_value)
        old_value = (
            row[column]
            if column_exists
            else staged_columns[column].get("default_value")
        )
        if new_value == old_value:
            raise ValueError(f"{column} on {row_id} is already unchanged")

        return {
            "type": "update_cell",
            "table": self.selected_table_name,
            "columns": list(self.current_columns),
            "row_id": row_id,
            "column": column,
            "column_exists": column_exists,
            "old_value": old_value,
            "new_value": new_value,
            "reason": reason,
        }

    def render_pending_ai_changes(self):
        if not hasattr(self, "ai_changes_table"):
            return

        items = self.ai_changes_table.get_children()
        if items:
            self.ai_changes_table.delete(*items)

        for index, change in enumerate(self.pending_ai_changes):
            self.ai_changes_table.insert(
                "",
                tk.END,
                iid=str(index),
                values=self.describe_ai_change(change),
                tags=("pending",),
            )

        if self.pending_ai_changes:
            self.ai_pending_status.set(
                f"{len(self.pending_ai_changes)} change(s) awaiting approval"
            )
            self.approve_ai_button.configure(state=tk.NORMAL)
            self.deny_ai_button.configure(state=tk.NORMAL)
        else:
            self.ai_pending_status.set("No pending AI changes.")
            self.approve_ai_button.configure(state=tk.DISABLED)
            self.deny_ai_button.configure(state=tk.DISABLED)

    def describe_ai_change(self, change):
        row_id = shorten_text(change.get("row_id", ""), 18)
        reason = shorten_text(change.get("reason", ""), 90)
        if change["type"] == "add_column":
            column = change["column"]
            data_type = change.get("data_type") or "text"
            default_value = shorten_text(change.get("default_value"), 70)
            return ("Add column", column, f"{data_type}; default {default_value}", reason)
        if change["type"] == "update_cell":
            column = change["column"]
            old_value = shorten_text(change.get("old_value"), 70)
            new_value = shorten_text(change.get("new_value"), 70)
            return ("Update", f"{row_id} / {column}", f"{old_value} -> {new_value}", reason)
        if change["type"] == "add_row":
            phrase = change.get("values", {}).get("phrase", "")
            return ("Add", row_id, shorten_text(phrase, 120), reason)
        if change["type"] == "delete_row":
            phrase = change.get("row_values", {}).get("phrase", "")
            return ("Delete", row_id, shorten_text(phrase, 120), reason)
        return (change["type"], row_id, "", reason)

    def apply_pending_ai_preview(self):
        if (
            not self.pending_ai_changes
            or self.pending_ai_table_name != self.selected_table_name
        ):
            return

        row_items = {
            str(row_id): item_id
            for item_id, row_id in self.table_item_ids.items()
        }
        for change in self.pending_ai_changes:
            if change["type"] == "update_cell":
                if change["column"] not in self.current_columns:
                    continue
                item_id = row_items.get(change["row_id"])
                if not item_id:
                    continue
                values = list(self.table.item(item_id, "values"))
                column_index = self.current_columns.index(change["column"])
                values[column_index] = display_value(
                    change["column"],
                    change["new_value"],
                )
                self.table.item(item_id, values=values, tags=("ai_pending",))

            elif change["type"] == "add_row":
                row_id = change["row_id"]
                values = [
                    display_value(column, change["values"].get(column))
                    for column in self.current_columns
                ]
                item_id = row_items.get(row_id)
                if item_id:
                    self.table.item(item_id, values=values, tags=("ai_pending",))
                else:
                    item_id = self.table.insert(
                        "",
                        tk.END,
                        values=values,
                        tags=("ai_pending",),
                    )
                    self.table_item_ids[item_id] = row_id
                    row_items[row_id] = item_id

            elif change["type"] == "delete_row":
                item_id = row_items.get(change["row_id"])
                if item_id:
                    self.table.item(item_id, tags=("ai_pending",))

    def approve_ai_changes(self, show_message=True):
        if not self.pending_ai_changes:
            return False

        table_name = self.pending_ai_table_name
        change_count = len(self.pending_ai_changes)
        try:
            self.db.execute("BEGIN")
            for change in self.pending_ai_changes:
                self.apply_ai_change_to_db(change)
            self.db.commit()
        except (sqlite3.Error, ValueError) as error:
            self.db.rollback()
            messagebox.showerror("Approve AI Changes", f"Could not approve changes: {error}")
            return False

        self.update_imported_row_count_for_table(table_name)
        self.clear_ai_pending_changes(refresh=False)
        self.refresh_selected_table()
        action = "approved" if show_message else "applied"
        self.table_status.set(
            f"{table_name} - {action} {change_count} AI change(s); Save to write SQL file"
        )
        self.ai_status.set(f"AI {action} {change_count} table change(s).")
        if show_message:
            messagebox.showinfo(
                "AI Changes Approved",
                f"Approved {change_count} AI change(s). Use Save to write them to the SQL file.",
            )
        return True

    def apply_ai_change_to_db(self, change):
        table_name = change["table"]
        if change["type"] == "add_column":
            column = change["column"]
            if column in self.table_columns(table_name):
                raise ValueError(f"column already exists: {column}")

            self.db.execute(
                f"""
                ALTER TABLE {quote_identifier(table_name)}
                ADD COLUMN {column_definition(column, change.get("data_type"))}
                """
            )
            if change.get("default_value") is not None:
                self.db.execute(
                    f"""
                    UPDATE {quote_identifier(table_name)}
                    SET {quote_identifier(column)} = ?
                    """,
                    (change["default_value"],),
                )
            return

        if change["type"] == "update_cell":
            if change["column"] not in self.table_columns(table_name):
                raise ValueError(f"column does not exist: {change['column']}")

            check_columns = (
                change["columns"]
                if change.get("column_exists", True)
                else ["id"]
            )
            current_row = self.fetch_row_dict(
                change["row_id"],
                table_name=table_name,
                columns=check_columns,
            )
            if current_row is None:
                raise ValueError(f"row no longer exists: {change['row_id']}")
            if (
                change.get("column_exists", True)
                and current_row[change["column"]] != change["old_value"]
            ):
                raise ValueError(
                    f"{change['column']} on {change['row_id']} changed since AI proposal"
                )

            self.db.execute(
                f"""
                UPDATE {quote_identifier(table_name)}
                SET {quote_identifier(change["column"])} = ?
                WHERE {quote_identifier("id")} = ?
                """,
                (change["new_value"], change["row_id"]),
            )
            return

        if change["type"] == "add_row":
            columns = change["columns"]
            values = [change["values"].get(column) for column in columns]
            columns_sql = ", ".join(quote_identifier(column) for column in columns)
            placeholders = ", ".join("?" for _ in columns)
            self.db.execute(
                f"""
                INSERT INTO {quote_identifier(table_name)}
                ({columns_sql})
                VALUES ({placeholders})
                """,
                values,
            )
            return

        if change["type"] == "delete_row":
            current_row = self.fetch_row_dict(
                change["row_id"],
                table_name=table_name,
                columns=change["columns"],
            )
            if current_row is None:
                raise ValueError(f"row no longer exists: {change['row_id']}")
            self.db.execute(
                f"""
                DELETE FROM {quote_identifier(table_name)}
                WHERE {quote_identifier("id")} = ?
                """,
                (change["row_id"],),
            )
            return

        raise ValueError(f"unsupported operation type: {change['type']}")

    def table_columns(self, table_name):
        return [
            row[1]
            for row in self.db.execute(
                f"PRAGMA table_info({quote_identifier(table_name)})"
            )
        ]

    def deny_ai_changes(self):
        if not self.pending_ai_changes:
            return

        table_name = self.pending_ai_table_name
        change_count = len(self.pending_ai_changes)
        self.clear_ai_pending_changes(refresh=True)
        self.table_status.set(f"{table_name} - denied {change_count} AI change(s)")

    def clear_ai_pending_changes(self, refresh=False):
        table_name = self.pending_ai_table_name
        self.pending_ai_changes = []
        self.pending_ai_table_name = None
        self.render_pending_ai_changes()
        if refresh and table_name == self.selected_table_name:
            self.refresh_selected_table()

    def update_imported_row_count_for_table(self, table_name):
        if not table_name:
            return
        row = self.db.execute(
            f"SELECT COUNT(*) FROM {quote_identifier(table_name)}"
        ).fetchone()
        for imported in self.imported_tables.values():
            if imported.get("table") == table_name:
                imported["rows"] = row[0]
                return

    def load_sql_files(self):
        selected_file = self.selected_sql_file
        selected_index = self.sql_listbox.curselection()
        if selected_index:
            selected_file = self.sql_listbox.get(selected_index[0])

        self.sql_listbox.delete(0, tk.END)
        if not os.path.isdir(self.resource_dir):
            self.sql_files = []
            self.imported_tables = {}
            if self.db is not None:
                self.db.close()
                self.db = None
            messagebox.showwarning(
                "Missing SQL Resources",
                f"Could not find SQL resource directory: {self.resource_dir}",
            )
            return

        self.sql_files = sorted(
            f for f in os.listdir(self.resource_dir) if f.endswith(".sql")
        )
        for f in self.sql_files:
            self.sql_listbox.insert(tk.END, f)

        try:
            db, imported_tables = build_resource_database(
                self.sql_files,
                self.resource_dir,
            )
        except (OSError, sqlite3.Error) as error:
            messagebox.showerror(
                "SQL Import Error",
                f"Could not load SQL resources into SQLite: {error}",
            )
            return

        if self.db is not None:
            self.db.close()
        self.db = db
        self.imported_tables = imported_tables
        if self.pending_ai_changes:
            self.clear_ai_pending_changes(refresh=False)

        if not self.sql_files:
            self.selected_sql_file = None
            self.selected_table_name = None
            self.output_table_name.set("")
            self.clear_table("No SQL files found.")
            return

        if selected_file not in self.sql_files:
            selected_file = self.sql_files[0]

        selected_index = self.sql_files.index(selected_file)
        self.sql_listbox.selection_set(selected_index)
        self.sql_listbox.activate(selected_index)
        self.show_table_for_file(selected_file)

    def on_sql_file_select(self, event):
        selected_index = self.sql_listbox.curselection()
        if selected_index:
            file_name = self.sql_listbox.get(selected_index[0])
            self.show_table_for_file(file_name)

    def clear_table(self, status):
        items = self.table.get_children()
        if items:
            self.table.delete(*items)
        self.table["columns"] = []
        self.current_columns = []
        self.table_item_ids = {}
        self.table_status.set(status)

    def show_table_for_file(self, file_name):
        if self.db is None:
            self.clear_table("SQL resources have not been loaded.")
            return

        table_name = table_name_for_file(file_name)
        self.selected_sql_file = file_name
        self.selected_table_name = table_name

        try:
            rows = self.db.execute(
                f"SELECT * FROM {quote_identifier(table_name)}"
            ).fetchall()
            columns = [
                row[1]
                for row in self.db.execute(
                    f"PRAGMA table_info({quote_identifier(table_name)})"
                )
            ]
        except sqlite3.Error as error:
            self.clear_table(f"Could not read {table_name}: {error}")
            return

        self.update_table_view(columns, rows)
        imported = self.imported_tables.get(file_name, {})
        row_count = imported.get("rows", len(rows))
        self.output_table_name.set(imported.get("source_table", table_name))
        self.table_status.set(f"{table_name} - {row_count} rows")
        self.apply_pending_ai_preview()

    def update_table_view(self, columns, rows):
        items = self.table.get_children()
        if items:
            self.table.delete(*items)
        self.table["columns"] = columns
        self.current_columns = columns
        self.table_item_ids = {}

        for column in columns:
            width = 140
            if column == "id":
                width = 260
            elif column in {"phrase", "literal_sequence", "itis_sequence", "variables"}:
                width = 220
            elif column == "svg_template":
                width = 120

            self.table.heading(column, text=column)
            self.table.column(column, width=width, minwidth=80, stretch=False)

        id_index = columns.index("id") if "id" in columns else None
        for row in rows:
            values = [
                display_value(column, value)
                for column, value in zip(columns, row)
            ]
            item_id = self.table.insert("", tk.END, values=values)
            if id_index is not None:
                self.table_item_ids[item_id] = row[id_index]

    def start_cell_edit(self, event):
        if self.db is None or not self.selected_table_name:
            return

        item_id = self.table.identify_row(event.y)
        column_id = self.table.identify_column(event.x)
        if not item_id or not column_id:
            return

        column_index = int(column_id[1:]) - 1
        if column_index < 0 or column_index >= len(self.current_columns):
            return

        column_name = self.current_columns[column_index]
        row_id = self.table_item_ids.get(item_id)
        if row_id is None:
            messagebox.showwarning("Edit Error", "This row does not have an id value.")
            return

        found, value = self.read_cell_value(row_id, column_name)
        if not found:
            return

        if column_name == "svg_template" or "\n" in str(value) or len(str(value)) > 180:
            self.open_large_cell_editor(item_id, column_name, value)
            return

        self.open_inline_cell_editor(item_id, column_id, column_name, value)

    def read_cell_value(self, row_id, column_name):
        try:
            row = self.db.execute(
                f"""
                SELECT {quote_identifier(column_name)}
                FROM {quote_identifier(self.selected_table_name)}
                WHERE {quote_identifier("id")} = ?
                """,
                (row_id,),
            ).fetchone()
        except sqlite3.Error as error:
            messagebox.showerror("Edit Error", f"Could not read cell value: {error}")
            return False, None

        if row is None:
            messagebox.showwarning("Edit Error", "Could not find the selected row.")
            return False, None
        return True, row[0]

    def open_inline_cell_editor(self, item_id, column_id, column_name, value):
        self.close_cell_editor()
        bbox = self.table.bbox(item_id, column_id)
        if not bbox:
            return

        x, y, width, height = bbox
        editor = tk.Entry(self.table)
        editor.insert(0, "" if value is None else str(value))
        editor.select_range(0, tk.END)
        editor.focus_set()
        editor.place(x=x, y=y, width=width, height=height)

        def commit(event=None):
            if self.cell_editor is not editor:
                return "break"
            if self.commit_cell_edit(item_id, column_name, editor.get()):
                self.close_cell_editor()
            return "break"

        def cancel(event=None):
            if self.cell_editor is editor:
                self.cell_editor = None
            if editor.winfo_exists():
                editor.destroy()
            return "break"

        editor.bind("<Return>", commit)
        editor.bind("<FocusOut>", commit)
        editor.bind("<Escape>", cancel)
        self.cell_editor = editor

    def open_large_cell_editor(self, item_id, column_name, value):
        self.close_cell_editor()

        editor = tk.Toplevel(self)
        editor.title(f"Edit {column_name}")
        editor.geometry("700x420")

        text_frame = tk.Frame(editor)
        text_frame.pack(side=tk.TOP, fill=tk.BOTH, expand=True, padx=8, pady=8)

        text = tk.Text(text_frame, wrap=tk.NONE)
        ysb = ttk.Scrollbar(text_frame, orient=tk.VERTICAL, command=text.yview)
        xsb = ttk.Scrollbar(text_frame, orient=tk.HORIZONTAL, command=text.xview)
        text.configure(yscrollcommand=ysb.set, xscrollcommand=xsb.set)

        xsb.pack(side=tk.BOTTOM, fill=tk.X)
        ysb.pack(side=tk.RIGHT, fill=tk.Y)
        text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        text.insert("1.0", "" if value is None else str(value))
        text.focus_set()

        button_frame = tk.Frame(editor)
        button_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=(0, 8))

        def commit():
            new_value = text.get("1.0", tk.END)
            if new_value.endswith("\n"):
                new_value = new_value[:-1]
            if self.commit_cell_edit(item_id, column_name, new_value):
                editor.destroy()
                self.cell_editor = None

        def cancel():
            editor.destroy()
            self.cell_editor = None

        tk.Button(button_frame, text="Cancel", command=cancel).pack(side=tk.RIGHT)
        tk.Button(button_frame, text="Save", command=commit).pack(side=tk.RIGHT, padx=(0, 5))
        editor.protocol("WM_DELETE_WINDOW", cancel)
        self.cell_editor = editor

    def close_cell_editor(self):
        if self.cell_editor is None:
            return
        if self.cell_editor.winfo_exists():
            self.cell_editor.destroy()
        self.cell_editor = None

    def commit_cell_edit(self, item_id, column_name, raw_value):
        if not self.db or not self.selected_table_name:
            return False

        row_id = self.table_item_ids.get(item_id)
        if row_id is None:
            return False

        try:
            value = normalize_edit_value(column_name, raw_value)
            self.db.execute(
                f"""
                UPDATE {quote_identifier(self.selected_table_name)}
                SET {quote_identifier(column_name)} = ?
                WHERE {quote_identifier("id")} = ?
                """,
                (value, row_id),
            )
            self.db.commit()
        except ValueError as error:
            messagebox.showwarning("Invalid Value", str(error))
            return False
        except sqlite3.Error as error:
            messagebox.showerror("Edit Error", f"Could not save edit: {error}")
            return False

        values = list(self.table.item(item_id, "values"))
        column_index = self.current_columns.index(column_name)
        values[column_index] = display_value(column_name, value)
        self.table.item(item_id, values=values)

        if column_name == "id":
            self.table_item_ids[item_id] = value
        self.table_status.set(f"{self.selected_table_name} edited")
        return True

    def require_selected_table(self, action):
        if self.db is None or not self.selected_sql_file or not self.selected_table_name:
            messagebox.showwarning(action, "Select a SQL resource first.")
            return False
        return True

    def current_row_count(self):
        row = self.db.execute(
            f"SELECT COUNT(*) FROM {quote_identifier(self.selected_table_name)}"
        ).fetchone()
        return row[0]

    def update_row_count_metadata(self):
        row_count = self.current_row_count()
        if self.selected_sql_file in self.imported_tables:
            self.imported_tables[self.selected_sql_file]["rows"] = row_count
        return row_count

    def refresh_selected_table(self):
        if self.selected_sql_file:
            self.show_table_for_file(self.selected_sql_file)

    def add_row(self):
        if not self.require_selected_table("Add Row"):
            return
        if "id" not in self.current_columns:
            messagebox.showwarning("Add Row", "An id column is required to add editable rows.")
            return

        values = [
            default_value_for_column(column_name)
            for column_name in self.current_columns
        ]
        columns_sql = ", ".join(
            quote_identifier(column_name)
            for column_name in self.current_columns
        )
        placeholders = ", ".join("?" for _ in self.current_columns)

        try:
            self.db.execute(
                f"""
                INSERT INTO {quote_identifier(self.selected_table_name)}
                ({columns_sql})
                VALUES ({placeholders})
                """,
                values,
            )
            self.db.commit()
            row_count = self.update_row_count_metadata()
        except sqlite3.Error as error:
            messagebox.showerror("Add Row", f"Could not add row: {error}")
            return

        self.refresh_selected_table()
        self.table_status.set(f"{self.selected_table_name} - row added ({row_count} rows)")

    def add_column(self):
        if not self.require_selected_table("Add Column"):
            return

        column_name = simpledialog.askstring(
            "Add Column",
            "Column name:",
            parent=self,
        )
        if column_name is None:
            return
        column_name = unquote_identifier(column_name.strip())
        validation_error = validate_column_name(column_name)
        if validation_error:
            messagebox.showwarning("Add Column", validation_error)
            return
        if column_name in self.current_columns:
            messagebox.showwarning("Add Column", f"{column_name} already exists.")
            return

        try:
            self.db.execute(
                f"""
                ALTER TABLE {quote_identifier(self.selected_table_name)}
                ADD COLUMN {column_definition(column_name)}
                """
            )
            self.db.commit()
        except sqlite3.Error as error:
            messagebox.showerror("Add Column", f"Could not add column: {error}")
            return

        self.refresh_selected_table()
        self.table_status.set(f"{self.selected_table_name} - column added: {column_name}")

    def remove_selected_rows(self):
        if not self.require_selected_table("Remove Row"):
            return

        selected_items = self.table.selection()
        if not selected_items:
            messagebox.showwarning("Remove Row", "Select one or more rows to remove.")
            return

        row_ids = [
            self.table_item_ids[item_id]
            for item_id in selected_items
            if item_id in self.table_item_ids
        ]
        if not row_ids:
            messagebox.showwarning("Remove Row", "Selected rows do not have id values.")
            return

        confirmed = messagebox.askyesno(
            "Confirm Row Removal",
            f"Remove {len(row_ids)} selected row(s) from {self.selected_table_name}?",
        )
        if not confirmed:
            return

        try:
            self.db.executemany(
                f"""
                DELETE FROM {quote_identifier(self.selected_table_name)}
                WHERE {quote_identifier("id")} = ?
                """,
                [(row_id,) for row_id in row_ids],
            )
            self.db.commit()
            row_count = self.update_row_count_metadata()
        except sqlite3.Error as error:
            messagebox.showerror("Remove Row", f"Could not remove row: {error}")
            return

        self.refresh_selected_table()
        self.table_status.set(f"{self.selected_table_name} - row removed ({row_count} rows)")

    def remove_column(self):
        if not self.require_selected_table("Remove Column"):
            return

        column_name = simpledialog.askstring(
            "Remove Column",
            "Column name to remove:",
            parent=self,
        )
        if column_name is None:
            return
        column_name = unquote_identifier(column_name.strip())
        validation_error = validate_column_name(column_name)
        if validation_error:
            messagebox.showwarning("Remove Column", validation_error)
            return
        if column_name not in self.current_columns:
            messagebox.showwarning("Remove Column", f"{column_name} does not exist.")
            return
        if column_name == "id":
            messagebox.showwarning("Remove Column", "The id column is required for editing rows.")
            return

        confirmed = messagebox.askyesno(
            "Confirm Column Removal",
            f"Remove column {column_name} from {self.selected_table_name}?",
        )
        if not confirmed:
            return

        try:
            self.db.execute(
                f"""
                ALTER TABLE {quote_identifier(self.selected_table_name)}
                DROP COLUMN {quote_identifier(column_name)}
                """
            )
            self.db.commit()
        except sqlite3.Error as error:
            messagebox.showerror("Remove Column", f"Could not remove column: {error}")
            return

        self.refresh_selected_table()
        self.table_status.set(f"{self.selected_table_name} - column removed: {column_name}")

    def save_selected_sql_dump(self):
        if not self.require_selected_table("Nothing to Save"):
            return

        output_table_name = unquote_identifier(self.output_table_name.get().strip())
        if not output_table_name:
            messagebox.showwarning("Missing Table Name", "Enter an output table name before saving.")
            return

        file_path = os.path.join(self.resource_dir, self.selected_sql_file)
        try:
            sql_dump = dump_table_sql(
                self.db,
                self.selected_table_name,
                output_table_name,
            )
            row_count = self.db.execute(
                f"SELECT COUNT(*) FROM {quote_identifier(self.selected_table_name)}"
            ).fetchone()[0]
            with open(file_path, "w", encoding="utf-8") as sql_file:
                sql_file.write(sql_dump)
        except (OSError, sqlite3.Error) as error:
            messagebox.showerror(
                "Save Error",
                f"Could not save {self.selected_sql_file}: {error}",
            )
            return

        if self.selected_sql_file in self.imported_tables:
            self.imported_tables[self.selected_sql_file]["rows"] = row_count
            self.imported_tables[self.selected_sql_file]["source_table"] = output_table_name
        self.table_status.set(
            f"{self.selected_table_name} - {row_count} rows saved to {output_table_name}"
        )
        messagebox.showinfo(
            "Saved",
            f"Replaced {self.selected_sql_file} with {row_count} rows for {output_table_name}.",
        )


if __name__ == "__main__":
    root = tk.Tk()
    root.title("SQL Phrase Builder")
    root.geometry("1000x700") # Increased window size
    app = Application(master=root)
    app.mainloop()
