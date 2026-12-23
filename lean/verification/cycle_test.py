"""Finite consistency checks for the cycle functional in Theorem 8.1.
Python 3.9+, standard library only. These checks are not a proof for general n.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache

@lru_cache(None)
def graphs(degrees):
    """All loopless undirected edge multisets of this degree sequence."""
    if not any(degrees):
        return ((),)
    first = next(i for i, degree in enumerate(degrees) if degree)
    candidates = [i for i, degree in enumerate(degrees) if i > first and degree]
    result = []
    for targets in combinations_with_replacement(candidates, degrees[first]):
        rest = list(degrees)
        rest[first] = 0
        for j in targets:
            rest[j] -= 1
        if min(rest) < 0:
            continue
        edges = tuple((first, j) for j in targets)
        for suffix in graphs(tuple(rest)):
            result.append(edges + suffix)
    return tuple(result)

def functional(n, edges):
    comp = list(range(n))
    degrees = [0]*n
    for u,v in edges:
        a,b = comp[u],comp[v]
        comp = [b if i==a else i for i in comp]
        degrees[u] += 1
        degrees[v] += 1
    assert degrees == [2]*n
    return (-2)**len(set(comp))

def check(n):
    count = 0
    for a,b,c,d in combinations(range(n),4):
        rem = tuple(1 if i in (a,b,c,d) else 2 for i in range(n))
        for edges in graphs(rem):
            products = (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))
            terms = [functional(n,edges+p) for p in products]
            assert sum(terms)==0
            count += 1
    matching_square = tuple((i,i+1) for i in range(0,n,2))*2
    assert functional(n,matching_square) == (-2)**(n//2)
    print(f"{n} vertices, {count} generator multiples, "
          f"matching value {functional(n,matching_square)}")

if __name__ == "__main__":
    for n in (4,6,8):
        check(n)

