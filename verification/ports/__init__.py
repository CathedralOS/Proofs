"""Collect the source families that the verifier can check."""
from . import algebra, arithmetic, data, distance, fixed_width, integers, lists, logic, order

PORTS = (
    *algebra.PORTS,
    *arithmetic.PORTS,
    *data.PORTS,
    *distance.PORTS,
    *fixed_width.PORTS,
    *integers.PORTS,
    *lists.PORTS,
    *logic.PORTS,
    *order.PORTS,
)
