#!/usr/bin/env python3
"""Check columns of integer x y pairs against the all-slopes rules."""
import argparse
from itertools import combinations, product
from pathlib import Path


def aligned(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1]) ==
            (b[1] - a[1]) * (c[0] - a[0]))


def assess(points, n=13):
    """Return the sorted list of remaining moves. Illegal inputs raise ValueError."""
    grid = set(product(range(1, n + 1), repeat=2))
    if len(set(points)) != len(points):
        raise ValueError("Repeated coordinates")
    if not set(points) <= grid:
        raise ValueError("Expected two integers per point in the board range")
    for triple in combinations(points, 3):
        if aligned(*triple):
            raise ValueError(f"Collinear triple {triple}")
    return sorted(c for c in grid.difference(points)
                  if not any(aligned(a, b, c) for a, b in combinations(points, 2)))


def read(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip()]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    parser.add_argument('--side', type=int, default=13)
    args = parser.parse_args()
    if args.side < 2:
        parser.error("Use a side length of at least two.")
    try:
        dots = read(args.file)
        moves = assess(dots, args.side)
    except (ValueError, OSError) as err:
        parser.error(str(err))
    print(f"{len(dots)} legal dots on a {args.side} by {args.side} grid")
    if moves:
        print(f"{len(moves)} positions still open", *moves)
        raise SystemExit(1)
    print("Complete. Every unoccupied site lies on a line through two dots.")
