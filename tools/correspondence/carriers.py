"""Lower applications to earlier Lean helpers with explicit carrier arguments."""
from dependent import Application
from lower import Lowering


class CarrierLowering(Lowering):
    def term(self, sig, node, scope, *, lifting=False):
        # Lean's elaborator inserts implicit X before the ordinary arguments.
        # Accept only earlier checked helpers and carriers in the current telescope.
        if node.keys() == {"fn", "args"} and node["fn"].keys() == {"const"}:
            name = self.globals.get(node["fn"]["const"])
            if name and self.helpers[name].generics.carriers:
                generic = self.helpers[name].generics
                args = [self.term(sig, child, scope, lifting=lifting) for child in node["args"]]
                count = len(generic.carriers)
                if any(arg.types or arg.args for arg in args[:count]):
                    raise ValueError("expected plain carrier arguments")
                carriers = tuple(arg.head for arg in args[:count])
                generic.static_args(sig.generics, carriers)
                return Application(name, carriers, tuple(args[count:]))
        return super().term(sig, node, scope, lifting=lifting)
