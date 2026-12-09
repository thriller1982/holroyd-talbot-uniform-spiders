#!/usr/bin/env python3
"""Independent, bounded exact checks on the graph defined in PROOF.md."""
# SPDX-License-Identifier: MIT

from itertools import combinations
from math import comb

MAX_VERTICES = 28
MAX_FAMILIES = 180
MAX_CLIQUE_NODES = 30_000


def graph(m, ell):
    """Vertex 0 is the centre; every arm has ell new vertices."""
    adjacency = [0] * (1 + m * ell)
    for i in range(m):
        previous = 0
        for offset in range(ell):
            u = 1 + i * ell + offset
            adjacency[previous] |= 1 << u
            adjacency[u] |= 1 << previous
            previous = u
    return adjacency


def independent_masks(adjacency, rank):
    for sites in combinations(range(len(adjacency)), rank):
        mask = 0
        for v in sites:
            if mask & adjacency[v]:
                break
            mask |= 1 << v
        else:
            yield mask


def ceil3(n):
    return (n + 2) // 3


def expected_mu(m, ell):
    return min(1 + m * ceil3(ell - 1), m * ceil3(ell) + (ell % 3 == 0))


def exact_mu(adjacency, expected):
    for rank in range(expected + 1):
        for mask in independent_masks(adjacency, rank):
            covered = mask
            for u, neighbors in enumerate(adjacency):
                if mask & (1 << u):
                    covered |= neighbors
            if covered == (1 << len(adjacency)) - 1:
                return rank
    raise AssertionError("there is no maximal independent set of the claimed size")


def coefficient(lengths, rank):
    if rank < 0:
        return 0
    values = [1] + [0] * rank
    for length in lengths:
        part = [comb(length + 1 - j, j)
                if length + 1 - j >= j else 0 for j in range(rank + 1)]
        values = [sum(values[k - j] * part[j] for j in range(k + 1))
                  for k in range(rank + 1)]
    return values[rank]


def star_formula(m, ell, rank):
    return (coefficient([ell - 2] + [ell] * (m - 1), rank - 1),
            coefficient([max(0, ell - 3)] + [ell - 1] * (m - 1), rank - 2))


def strict_upper_test(masks, bound):
    """Colouring branch-and-bound: rule out an intersecting family of bound+1.

    A clique in the graph on masks with adjacency 'has a common vertex'
    is precisely an intersecting family. Limit work explicitly, and report
    an interrupted search as unresolved, not as evidence.
    """
    next_to = [
        sum(1 << j for j, b in enumerate(masks) if i != j and a & b)
        for i, a in enumerate(masks)
    ]
    nodes = 0

    def go(vertices, chosen):
        nonlocal nodes
        nodes += 1
        if nodes > MAX_CLIQUE_NODES:
            raise TimeoutError
        if chosen > bound:
            return False
        order, counts = [], []
        remainder = vertices
        colour = 0
        while remainder:
            colour += 1
            same_colour = remainder
            while same_colour:
                one = same_colour & -same_colour
                v = one.bit_length() - 1
                order.append(v)
                counts.append(colour)
                remainder ^= one
                same_colour = (same_colour ^ one) & ~next_to[v]
        for v, colours in zip(reversed(order), reversed(counts)):
            if chosen + colours <= bound:
                return True
            if not go(vertices & next_to[v], chosen + 1):
                return False
            vertices ^= 1 << v
        return True

    try:
        return go((1 << len(masks)) - 1, 0)
    except TimeoutError:
        return None


def main():
    mu_checks = rank_checks = maxima = limited = 0
    for m in range(1, 6):
        for ell in range(1, 14):
            if 1 + m * ell > MAX_VERTICES:
                continue
            adjacency = graph(m, ell)
            mu = expected_mu(m, ell)
            assert exact_mu(adjacency, mu) == mu, (m, ell, mu)
            mu_checks += 1
            if ell == 1:
                assert mu == 1
                continue
            for rank in range(1, mu // 2 + 1):
                masks = list(independent_masks(adjacency, rank))
                off, on = star_formula(m, ell, rank)
                counts = [sum(bool(s & (1 << u)) for s in masks)
                          for u in range(len(adjacency))]
                assert counts[ell] == max(counts) == off + on, (m, ell, rank)
                assert off == sum(bool(s & (1 << ell)) and not (s & 1) for s in masks)
                assert on == sum(bool(s & (1 << ell)) and bool(s & 1) for s in masks)
                assert all(counts[(i + 1) * ell] == off + on for i in range(m))
                if m == 1:
                    assert counts[0] == off + on
                rank_checks += 1
                if len(masks) <= MAX_FAMILIES:
                    result = strict_upper_test(masks, off + on)
                    assert result is not False, (m, ell, rank)
                    maxima += result is True
                    limited += result is None

    # An out-of-range rank is rejected by the hypothesis, not declared false.
    assert exact_mu(graph(3, 5), 6) == 6 and 2 * 4 > 6
    # Positive / negative controls for exact clique verifier.
    assert strict_upper_test([0b011, 0b110, 0b101], 3) is True
    assert strict_upper_test([0b011, 0b110, 0b101], 2) is False
    assert strict_upper_test([0b001, 0b010, 0b100], 1) is True
    print(f"PASS {mu_checks} exact mu checks; {rank_checks} leaf-star formula ranks; "
          f"{maxima} exact intersecting maxima; {limited} capped clique searches.")
    print("PASS out-of-range hypothesis and independent verifier controls.")


if __name__ == "__main__":
    main()
