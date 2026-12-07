"""Exact certificate for perfect Roman domination in P(n,3). Run: python verify.py.

Uses only the Python standard library (Python 3.10+). States, arcs, and all
matrix entries are regenerated from the two local neighbourhood rules.
"""

from itertools import product
from math import inf


def require(condition, message):
    """Keep all verification active even when Python is invoked with -O."""
    if not condition:
        raise RuntimeError(message)


def brute_force_graph(n):
    """Optimize over every subset of the 2n vertices of the explicit graph."""
    neighbours = []
    for i in range(n):
        neighbours.append(((i - 1) % n, (i + 1) % n, n + i))
    for i in range(n):
        neighbours.append((n + (i - 3) % n, n + (i + 3) % n, i))
    require(all(len(set(row)) == 3 for row in neighbours), "graph is not cubic")
    masks = [sum(1 << j for j in row) for row in neighbours]
    vertices = [(1 << i, mask) for i, mask in enumerate(masks)]
    best = 2 * n
    count = 0
    for twos in range(1 << (2 * n)):
        # Outside the prescribed set of twos the cheapest legal label is
        # zero exactly at vertices with a unique neighbour in that set.
        cost = 2 * twos.bit_count() + sum(
            (twos & mask).bit_count() != 1
            for bit, mask in vertices if not (twos & bit)
        )
        if cost < best:
            best, count = cost, 1
        elif cost == best:
            count += 1
    return best, count


def transfer_predecessors():
    """For each state give the (predecessor, arc weight) pairs."""
    states = list(product((0, 1), repeat=8))
    index = {state: i for i, state in enumerate(states)}
    incoming = [[] for _ in states]
    for start, (xm1, x0, ym3, ym2, ym1, y0, yp1, yp2) in enumerate(states):
        for xp1, yp3 in product((0, 1), repeat=2):
            successor = (x0, xp1, ym2, ym1, y0, yp1, yp2, yp3)
            outer = 2 if x0 else int(xm1 + xp1 + y0 != 1)
            inner = 2 if y0 else int(ym3 + yp3 + x0 != 1)
            incoming[index[successor]].append((start, outer + inner))
    require(len(states) == 256, "wrong number of states")
    require(all(len(arcs) == 4 for arcs in incoming), "wrong number of arcs")
    return incoming


def extend(distances, incoming):
    """Right-multiply by the one-step transition matrix over (min,+)."""
    next_distances = []
    for old in distances:
        row = [min(old[p] + cost for p, cost in arcs) for arcs in incoming]
        next_distances.append(row)
    return next_distances


def verify():
    # These counts treat graph vertices as indexed, without dividing by symmetry.
    brute_cases = {7: (8, 7), 8: (8, 4), 9: (10, 9)}
    for n, expected in brute_cases.items():
        result = brute_force_graph(n)
        require(result == expected, f"exhaustive graph search failed at n={n}: {result}")
        print(f"n={n}: exhausted {1 << (2*n)} choices of twos; "
              f"minimum {result[0]}, optimal choices {result[1]}.")

    incoming = transfer_predecessors()
    size = len(incoming)
    distances = [[0 if i == j else inf for j in range(size)] for i in range(size)]
    traces = {}
    previous = None
    for n in range(1, 27):
        distances = extend(distances, incoming)
        if n >= 7:
            optimum = min(distances[s][s] for s in range(size))
            expected = 10 if n == 9 else 4 * ((n + 3) // 4)
            require(optimum == expected, f"minimum diagonal at n={n} is {optimum}")
            traces[n] = optimum
        if n == 22:
            previous = distances
    require(previous is not None, "missing length-22 matrix")
    for i in range(size):
        for j in range(size):
            require(previous[i][j] != inf, f"no length-22 walk for entry {(i, j)}")
            require(distances[i][j] == previous[i][j] + 4,
                    f"entry {(i, j)} fails the length-26 identity")
    print("Minimum diagonal entries for n=7,...,26:")
    print(" ".join(str(v) for v in traces.values()))
    print(f"All {size**2} entries verify D_26 = D_22 + 4.")


if __name__ == "__main__":
    verify()
