"""The mathematical claim, reference binding and mutations for one check."""
from dataclasses import dataclass


@dataclass(frozen=True)
class NegativeControl:
    original: str
    replacement: str
    refusal: tuple[str, ...]


@dataclass(frozen=True)
class Port:
    name: str
    lean_file: str
    lean_theorem: str
    controls: list[NegativeControl]
    source_name: str = "law.omg"
    axiom_dependencies: tuple[str, ...] = ()
    replay: bool = True
    source_directory: str = ""
    mathlib_module: str = ""
    compiled_boolean_form: str = ""
    source_dependencies: tuple[str, ...] = ()
    lean_type: str = ""
    run_source: bool = False
    inventory_module: str = ""
    compiled_integer_form: str = ""
    saved_caller: str = "main.omg"
    local_reference: bool = False
