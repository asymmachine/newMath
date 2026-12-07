#!/usr/bin/env python3
"""Check the published research inventory. Never execute archived research scripts."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "inventory.json").read_text())
expected = {row["path"]: row["sha256"] for row in manifest["files"]}
actual = {}
for path in root.rglob("*"):
    if path.is_symlink():
        raise SystemExit(f"Unexpected symlink: {path.relative_to(root)}")
    if path.is_file() and path != root / "inventory.json" and "__pycache__" not in path.parts:
        actual[path.relative_to(root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
different = sorted(key for key in expected.keys() | actual.keys() if expected.get(key) != actual.get(key))
if different:
    raise SystemExit("Inventory mismatch: " + ", ".join(different))
print(f"Research inventory verified: {len(actual)} files")
