"""The mathematical claim, reference binding and mutations for one check."""
from dataclasses import dataclass
from pathlib import Path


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

    @property
    def omega_path(self) -> Path:
        return Path("mathematics") / (self.source_directory or self.name) / self.source_name

    @property
    def lean_path(self) -> Path:
        return Path("lean") / (self.lean_file + ".lean")

    @property
    def lean_declaration(self) -> str:
        if self.compiled_boolean_form or self.compiled_integer_form:
            return self.name
        return f"OmegaProofs.{self.lean_theorem}"

    @property
    def dependency_paths(self) -> tuple[Path, ...]:
        return tuple(self.omega_path.parent / filename for filename in self.source_dependencies)

    @property
    def execution_path(self) -> Path | None:
        if self.run_source:
            return self.omega_path
        if self.replay:
            return self.omega_path.parent / self.saved_caller
        return None
