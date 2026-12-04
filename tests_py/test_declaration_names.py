import copy
import json
from pathlib import Path
import unittest

from arena import membership_refutation


class DeclarationNameTests(unittest.TestCase):
    def setUp(self):
        root = Path(__file__).resolve().parents[1]
        source = root / "tests/fixtures/native32-projection-permission/used.ndjson"
        self.rows = [json.loads(line) for line in source.read_text().splitlines()]
        self.definition = next(row for row in reversed(self.rows) if "def" in row)
        self.name = self.definition["def"]["name"]
        self.name_row = next(row for row in self.rows if row.get("in") == self.name)
        self.next_name = 1 + max(row["in"] for row in self.rows if "in" in row)

    def declaration(self, name):
        declaration = copy.deepcopy(self.definition)
        declaration["def"]["name"] = name
        declaration["def"]["all"] = [name]
        return declaration

    def refutation(self, extra):
        raw = b"".join(json.dumps(row).encode() + b"\n" for row in self.rows + extra)
        return membership_refutation(raw)

    def test_repeated_declarations_and_name_aliases_are_rejected(self):
        self.assertEqual(self.refutation([self.definition]), "duplicate-declaration-name")
        alias = {"in": self.next_name, "str": copy.deepcopy(self.name_row["str"])}
        self.assertEqual(self.refutation([alias, self.declaration(self.next_name)]),
                         "duplicate-declaration-name")

    def test_equal_leaf_names_in_distinct_namespaces_are_distinct(self):
        namespace = {"in": self.next_name, "str": {"pre": 0, "str": "Alternate"}}
        name = {"in": self.next_name + 1,
                "str": {"pre": self.next_name, "str": self.name_row["str"]["str"]}}
        self.assertIsNone(self.refutation([namespace, name, self.declaration(self.next_name + 1)]))

    def test_string_and_numeric_name_components_are_distinct(self):
        parent = self.name_row["str"]["pre"]
        string = {"in": self.next_name, "str": {"pre": parent, "str": "0"}}
        number = {"in": self.next_name + 1, "num": {"pre": parent, "i": 0}}
        self.assertIsNone(self.refutation([
            string, self.declaration(self.next_name),
            number, self.declaration(self.next_name + 1),
        ]))

    def test_unresolved_names_supply_no_refutation(self):
        self.assertIsNone(self.refutation([{"def": {"name": 999999}}]))
