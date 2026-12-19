"""Wrap the generated certificate files in Lean's module system."""

import re


def as_module(text: str, *, expose_data: bool = False) -> str:
    """Keep the original licence and expose the data used by downstream checkers."""
    if expose_data:
        # The cell lookup elaborators inspect the literal rows in imported modules.
        text = re.sub(r"^private def ", "def ", text, flags=re.MULTILINE)
    imports = list(re.finditer(r"^import [^\n]+\n", text, re.MULTILINE))
    if not imports:
        raise ValueError("expected imports in the generated certificate")
    start, end = imports[0].start(), imports[-1].end()
    header = re.sub(r"^import ", "public import ", text[start:end], flags=re.MULTILINE)
    return (text[:start] + "module\n\n" + header
            + "\n@[expose] public section\n\n" + text[end:].lstrip("\n"))
