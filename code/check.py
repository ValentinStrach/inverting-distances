"""Exact check of the criterion for four points of small integer grids, one point on the left side.

Up to a similarity, a linear map only matters through |Tv|^2 = |v|^2 + x (a^2 - b^2) + 2 y a b, for v = (a, b),
with x^2 + y^2 <= 1. Reversing the distances is a system of linear conditions on (x, y), solved with fractions.
Usage: python3 code/check.py [--small]
"""
import sys
from fractions import Fraction
from itertools import combinations, product


def reversible(points):
    """True if some (x, y) with x^2 + y^2 <= 1 reverses the order of the six distances."""
    groups = {}
    for (a, b), (c, d) in combinations(points, 2):
        u, v = a - c, b - d
        groups.setdefault(u * u + v * v, []).append((u * u + v * v, u * u - v * v, 2 * u * v))
    groups = [groups[k] for k in sorted(groups)]
    minus = lambda p, q: tuple(i - j for i, j in zip(p, q))
    equal = [e for g in groups for h in g[1:] if any(e := minus(g[0], h))]
    positive = [minus(groups[i][0], groups[i + 1][0]) for i in range(len(groups) - 1)]
    if equal:
        return reversible_on_line(equal, positive)
    # Open convex polygon: clip the square [-1, 1]^2, then compare with the unit disc.
    polygon = [(Fraction(s), Fraction(t)) for s, t in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    for a, b, c in positive:
        values = [a + b * x + c * y for x, y in polygon]
        clipped = []
        for i, p in enumerate(polygon):
            j = (i + 1) % len(polygon)
            if values[i] >= 0:
                clipped.append(p)
            if values[i] * values[j] < 0:
                t = values[i] / (values[i] - values[j])
                clipped.append(tuple(m + t * (n - m) for m, n in zip(p, polygon[j])))
        polygon = clipped
        if len(polygon) < 3:
            return False
    crosses = [polygon[i - 1][0] * polygon[i][1] - polygon[i - 1][1] * polygon[i][0] for i in range(len(polygon))]
    if sum(crosses) == 0:
        return False
    if min(crosses) >= 0:
        return True
    for i, (u, v) in enumerate(polygon):
        x, y = polygon[i - 1]
        dx, dy = u - x, v - y
        n = dx * dx + dy * dy
        t = min(Fraction(1), max(Fraction(0), -(x * dx + y * dy) / n)) if n else 0
        if (x + t * dx) ** 2 + (y + t * dy) ** 2 < 1:
            return True
    return False


def reversible_on_line(equal, positive):
    """Same question when equal distances force (x, y) onto a line or a point."""
    a, b, c = equal[0]
    for p, q, r in equal[1:]:
        delta = b * r - c * q
        if delta:
            x, y = Fraction(c * p - a * r, delta), Fraction(a * q - b * p, delta)
            return (x * x + y * y <= 1 and all(e[0] + e[1] * x + e[2] * y == 0 for e in equal)
                    and all(e[0] + e[1] * x + e[2] * y > 0 for e in positive))
        if a * q - b * p or a * r - c * p:
            return False
    n = b * b + c * c
    if not n:
        return False
    x0, y0 = Fraction(-a * b, n), Fraction(-a * c, n)
    room = 1 - x0 * x0 - y0 * y0  # points (x0 - c t, y0 + b t) with n t^2 <= room
    if room < 0:
        return False
    low = high = None
    for p, q, r in positive:
        k, m = p + q * x0 + r * y0, r * b - q * c
        if m == 0:
            if k <= 0:
                return False
        elif m > 0:
            low = -k / m if low is None else max(low, -k / m)
        else:
            high = -k / m if high is None else min(high, -k / m)
    if low is not None and high is not None and low >= high:
        return False
    if room == 0:
        return (low is None or low < 0) and (high is None or high > 0)
    return not (low is not None and low >= 0 and low * low * n >= room) and not (
        high is not None and high <= 0 and high * high * n >= room)


def criterion(points):
    """Non-flat parallelogram with a diagonal shorter than all sides."""
    square = lambda u, v: (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2
    a = points[0]
    for i in (1, 2, 3):
        c = points[i]
        b, d = [points[j] for j in (1, 2, 3) if j != i]
        flat = (b[0] - a[0]) * (c[1] - a[1]) == (b[1] - a[1]) * (c[0] - a[0])
        if a[0] + c[0] == b[0] + d[0] and a[1] + c[1] == b[1] + d[1] and not flat:
            return min(square(a, c), square(b, d)) < min(square(a, b), square(b, c))
    return False


def main():
    failures = 0
    for width, height in ((6, 6),) if "--small" in sys.argv else ((6, 6), (11, 4), (31, 3)):
        total = found = gaps = 0
        for points in combinations(product(range(width), range(height)), 4):
            if points[0][0]:
                break
            answer = reversible(points)
            total += 1
            found += answer
            gaps += answer != criterion(points)
        failures += gaps
        print(f"grid {width} x {height}: {total} quadruples, {found} reversible, {gaps} disagreements")
    sys.exit(failures > 0)


if __name__ == "__main__":
    main()
