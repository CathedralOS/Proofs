"""Reference bindings and negative controls for order."""
from ..model import NegativeControl, Port


PORTS = (
    Port("Std.IsPreorder.le_refl", "StdPreorder", "StdPreorder.reflexivity", [
        NegativeControl("a: A\n): r(a, a) = order", "a: A, b: A\n): r(a, b) = order",
                        ("`project_refl` is not well formed", "TypeMismatch")),
        NegativeControl("): r(a, a) = reflexive(a);", "): r(a, a) = a;",
                        ("`use_refl` is not well formed", "TypeMismatch")),
    ], source_directory="order/preorder", source_name="le_refl.omg",
         source_dependencies=("operations.omg",), replay=False),
    Port("Std.IsPreorder.le_trans", "StdPreorder", "StdPreorder.transitivity", [
        NegativeControl("): r(a, c) = order", "): r(c, a) = order",
                        ("`project_trans` is not well formed", "TypeMismatch")),
        NegativeControl("transitive(a, b, c, ab, bc);", "transitive(a, b, c, ab, ab);",
                        ("`use_trans` is not well formed", "ArgumentTypeMismatch")),
        NegativeControl("bc: r(b, c)\n): r(a, c) = order", "bc: r(c, b)\n): r(a, c) = order",
                        ("`project_trans` is not well formed", "ArgumentTypeMismatch")),
    ], source_directory="order/preorder", source_name="le_trans.omg",
         source_dependencies=("operations.omg",), replay=False),
)
