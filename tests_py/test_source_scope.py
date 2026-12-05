import json
from pathlib import Path
import unittest

from arena import source_scope_refutation


class SourceScopeTests(unittest.TestCase):
    def setUp(self):
        root = Path(__file__).resolve().parents[1]
        source = root / "tests/fixtures/native32-projection-permission/unused.ndjson"
        self.rows = [json.loads(line) for line in source.read_text().splitlines()]
        self.expr_id = 1 + max(row["ie"] for row in self.rows if "ie" in row)
        self.definition = next(row["def"] for row in reversed(self.rows) if "def" in row)
        self.declaration_position = next(i for i, row in enumerate(self.rows) if row.get("def") is self.definition)

    def check(self):
        raw = b"".join(json.dumps(row).encode() + b"\n" for row in self.rows)
        return source_scope_refutation(raw)

    def test_unused_loose_variable_has_no_scope_authority(self):
        self.rows.append({"ie": self.expr_id, "bvar": 999})
        self.assertIsNone(self.check())

    def test_used_loose_variable_is_refuted(self):
        self.rows.insert(self.declaration_position, {"ie": self.expr_id, "bvar": 999})
        self.definition["value"] = self.expr_id
        self.assertEqual(self.check(), "loose-bound-variable")

    def test_lambda_body_uses_its_own_binder_scope(self):
        self.assertIsNone(self.check())

    def test_universe_arity_is_checked_only_in_used_roots(self):
        family = next(row["inductive"]["types"][0]["name"]
                      for row in self.rows if "inductive" in row)
        expr = {"ie": self.expr_id, "const": {"name": family, "us": [0]}}
        self.rows.insert(self.declaration_position, expr)
        self.assertIsNone(self.check())
        self.definition["value"] = self.expr_id
        self.assertEqual(self.check(), "constant-universe-arity")
