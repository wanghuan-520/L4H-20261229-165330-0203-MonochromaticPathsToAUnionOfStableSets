from itertools import combinations

vertices = set(range(3))
arc = {0: (1, 0), 1: (2, 1), 2: (0, 2)}
labels = {v: {arc[v][1]} for v in vertices}
assert all(arc[arc[v][0]][1] != arc[v][1] for v in vertices)

def absorbs(selected):
    return all(v in selected or arc[v][0] in selected for v in vertices)

assert not any(absorbs({v}) for v in vertices)
assert all(absorbs(set(pair)) for pair in combinations(vertices, 2))
print('Directed triangle: 0 of 3 singletons and 3 of 3 pairs absorb; the minimum is 2.')
