"""Small, exact graph primitives for the Erdős #64 investigation.

Graphs are simple, undirected, and use vertices 0,...,n-1.  No heuristic
answer is ever used as evidence that a cycle is absent.
"""
from __future__ import annotations

import json
import time
from collections import deque
from pathlib import Path


class SearchTimeout(RuntimeError):
    pass


def adjacency(n, edges):
    if not isinstance(n, int) or n <= 0:
        raise ValueError("A graph must have a positive integer order")
    adj = [set() for _ in range(n)]
    seen = set()
    for u, v in edges:
        if not (isinstance(u, int) and isinstance(v, int)):
            raise ValueError("Integer endpoints required")
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("Invalid endpoint or loop")
        edge = tuple(sorted((u, v)))
        if edge in seen:
            raise ValueError("Duplicate edge")
        seen.add(edge)
        adj[u].add(v)
        adj[v].add(u)
    return tuple(tuple(sorted(row)) for row in adj)


def edges_of(adj):
    return [(u, v) for u, row in enumerate(adj) for v in row if u < v]


def connected(adj):
    seen = {0}
    stack = [0]
    while stack:
        for w in adj[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(adj)


def power_lengths(n):
    length = 4
    while length <= n:
        yield length
        length *= 2


def verify_cycle(adj, vertices):
    return (len(vertices) >= 3 and len(set(vertices)) == len(vertices)
            and all(0 <= x < len(adj) for x in vertices)
            and all(v in adj[u] for u, v in
                    zip(vertices, vertices[1:] + vertices[:1])))


def cycles_of_length(adj, length, *, limit=None, seconds=None):
    """Canonical rooted DFS: each unoriented simple cycle occurs once.

    Timeout raises rather than silently returning an incomplete enumeration.
    With a limit, the caller must not interpret the result as exhaustive.
    """
    n = len(adj)
    if length < 3 or length > n:
        return
    deadline = None if seconds is None else time.monotonic() + seconds
    masks = [sum(1 << v for v in row) for row in adj]
    states = 0
    emitted = 0
    for root in range(n - length + 1):
        # The root is the smallest vertex of the cycle.
        allowed = ((1 << n) - 1) ^ ((1 << (root + 1)) - 1)
        dist = [n + 1] * n
        dist[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v >= root and dist[v] > dist[u] + 1:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        path = [root]

        def dfs(u, used):
            nonlocal states, emitted
            states += 1
            if states & 4095 == 0 and deadline is not None:
                if time.monotonic() >= deadline:
                    raise SearchTimeout(f"Cycle enumeration C{length} timed out")
            remaining_edges = length - len(path) + 1
            if dist[u] > remaining_edges:
                return
            if len(path) == length:
                if masks[u] & (1 << root) and path[1] < u:
                    emitted += 1
                    yield list(path)
                return
            candidates = masks[u] & allowed & ~used
            while candidates:
                bit = candidates & -candidates
                candidates ^= bit
                v = bit.bit_length() - 1
                path.append(v)
                yield from dfs(v, used | bit)
                path.pop()
                if limit is not None and emitted >= limit:
                    return

        yield from dfs(root, 1 << root)
        if limit is not None and emitted >= limit:
            return


def first_cycle(adj, length, *, seconds=None):
    return next(cycles_of_length(adj, length, limit=1, seconds=seconds), None)


def spanning_tree_chords(adj):
    tree = set()
    seen = {0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                tree.add(tuple(sorted((u, v))))
                queue.append(v)
    if len(seen) != len(adj):
        raise ValueError("Connected base required")
    return sorted(tree), [edge for edge in edges_of(adj) if edge not in tree]


def voltage_coefficients(cycle, chords, modulus):
    chord_index = {edge: i for i, edge in enumerate(chords)}
    coeff = [0] * len(chords)
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        key = tuple(sorted((u, v)))
        if key in chord_index:
            coeff[chord_index[key]] += 1 if u < v else -1
    return [value % modulus for value in coeff]


def cyclic_lift(adj, modulus, chord_values):
    """Tree edges have voltage zero; u<v edges point from u to v."""
    _, chords = spanning_tree_chords(adj)
    if len(chord_values) != len(chords):
        raise ValueError("One voltage per non-tree edge required")
    values = dict(zip(chords, chord_values))
    edges = []
    for u, v in edges_of(adj):
        shift = values.get((u, v), 0)
        for layer in range(modulus):
            edges.append((modulus * u + layer,
                          modulus * v + (layer + shift) % modulus))
    return adjacency(len(adj) * modulus, edges)


def make_h7():
    # Ports: u=0, v=1, w=2; internal vertices: a=3,b=4,c=5,d=6.
    edges = [(1, 3), (3, 4), (4, 2), (5, 1), (2, 6),
             (3, 5), (5, 0), (0, 6), (6, 4)]
    return adjacency(7, edges), [0, 1, 2]


def markstrom_construction(orientations):
    """Replace three vertices of K4 by H7 and the fourth by a triangle.

    At H7 vertex i, orientations[i] is the K4 neighbor facing port u.
    Ports v,w are interchangeable under an automorphism of H7.
    """
    h7, ports = make_h7()
    pieces = [h7, h7, h7, adjacency(3, [(0, 1), (1, 2), (2, 0)])]
    offsets = [0, 7, 14, 21]
    edges = []
    facing = {}
    for i, piece in enumerate(pieces):
        edges.extend((u + offsets[i], v + offsets[i]) for u, v in edges_of(piece))
        neighbors = [j for j in range(4) if j != i]
        if i < 3:
            u_neighbor = orientations[i]
            if u_neighbor not in neighbors:
                raise ValueError("Invalid port orientation")
            ordered = [u_neighbor] + [j for j in neighbors if j != u_neighbor]
        else:
            ordered = neighbors
        for port, neighbor in enumerate(ordered):
            facing[i, neighbor] = offsets[i] + port
    for i in range(4):
        for j in range(i + 1, 4):
            edges.append((facing[i, j], facing[j, i]))
    return adjacency(24, edges)


def save_graph(path, adj, **metadata):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps({"n": len(adj), "edges": edges_of(adj),
                                     "metadata": metadata}, indent=2) + "\n",
                          encoding="utf-8")


def load_graph(path):
    obj = json.loads(Path(path).read_text(encoding="utf-8"))
    return adjacency(obj["n"], obj["edges"])
