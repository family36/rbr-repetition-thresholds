"""Exact finite checks, not a proof. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def lift(branches):
    """Optimal parent budget in common-denominator units, for one fixed action.

    Children are (minimum continuation budget, outcome multiplicity). At any
    budget < 1 a child above budget must be excluded. Drop the largest values
    first, charging their mass, and minimize the larger of the two costs.
    Value 1 (full denominator) also serves as a sentinel for an accepting leaf.
    """
    cost, dropped = [], 0
    for value, weight in sorted(branches, reverse=True):
        cost.append(max(dropped, value))
        dropped += weight
    return min(cost + [dropped])


def raw(n, r, p):
    """Visit every public-coin history of the mark example, without caching."""
    a, d = p.as_integer_ratio()
    draws = [sum((v >= a) << i for i, v in enumerate(word))
             for word in product(range(d), repeat=n)]

    def visit(t, unmarked):
        if not t:
            return 0 if unmarked else d**n
        return lift((visit(t-1, unmarked & mask), 1) for mask in draws)

    return Q(visit(r, 2**n - 1), d**n)


def adaptive(wins, n):
    """For each first bit vector x, maximize over all prover bit vectors m.
    wins[x][m] counts accepting last bits; take the product for AND.
    """
    words = list(product(range(2), repeat=n))
    return Q(lift((max(prod(wins[x][m] for x, m in zip(xs, ms)) for ms in words), 1)
                  for xs in words), 2**n)


def optima(n, r, p):
    """Mark example for 0..n copies. Convolve integer weights, then lift.
    Row s counts next unmarked totals given s unmarked now; all row sums d**n.
    """
    a, d = p.as_integer_ratio()
    rows = [[d**n]]
    for _ in range(n):
        assert all(w % d == 0 for w in rows[-1])
        row = [w // d for w in rows[-1]]
        rows.append([a*x + (d-a)*y for x, y in zip(row+[0], [0]+row)])
        assert sum(rows[-1]) == d**n
    values = [d**n] + [0]*n
    for _ in range(r):
        values = [lift(zip(values, row)) for row in rows]
    return [Q(v, d**n) for v in values]


def loss(s, h, p):
    """Binomial lower tail for fewer than h survivors, h <= s."""
    a, d = p.as_integer_ratio()
    return Q(sum(comb(s, j)*(d-a)**j*a**(s-j) for j in range(h)), d**s)


def cutoff(n, r, p, b):
    """Threshold recurrence from the paper, capped at n+1."""
    h = 1
    for _ in range(r):
        h = next((s for s in range(h, n+1) if loss(s, h, p) <= b), n+1)
    return h


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are part of this check.")
    ps = (Q(1, 2), Q(1, 3), Q(2, 3), Q(1, 4), Q(3, 4))
    for n, r, p in product(range(1, 4), range(1, 4), ps):
        assert raw(n, r, p) == optima(n, r, p)[n]
    print("Full mark trees: 45 cases")

    eligible, lower, upper = 0, 0, 0
    worst = [Q(0)]*6
    for f in product(range(2), repeat=8):
        wins = [[sum(f[4*x + 2*m + y] for y in range(2)) for m in range(2)]
                for x in range(2)]
        mu, rho = Q(sum(map(max, wins)), 4), adaptive(wins, 1)
        assert rho**2 <= mu <= 1-(1-rho)**2
        eligible += rho <= Q(1, 2)
        lower += rho == Q(1, 2) and mu == rho**2
        upper += rho == Q(1, 2) and mu == 1-(1-rho)**2
        bound = optima(5, 2, rho)
        for n in range(1, 6):
            v = adaptive(wins, n)
            assert rho**n <= v <= bound[n]
            if mu == rho**2:
                assert v == rho**n
            if mu == 1-(1-rho)**2:
                assert v == bound[n]
            if rho <= Q(1, 2):
                worst[n] = max(worst[n], v)
    assert worst[1:] == optima(5, 2, Q(1, 2))[1:]
    print("Adaptive tables: 256, n=1..5;", eligible, "at rho<=1/2;",
          lower, "lower and", upper, "upper endpoint cases at rho=1/2")

    tests = 0
    for r, p in product(range(1, 5), ps + (Q(1, 8),)):
        values = optima(7, r, p)
        budgets = {Q(i, 17) for i in range(1, 17)} | set(values[1:])
        budgets.update(v - Q(1, 2*p.denominator**7) for v in values[1:])
        for b in budgets:
            h = cutoff(7, r, p, b)
            for n in range(1, 8):
                assert (values[n] <= b) == (n >= h), (n, r, p, b)
                tests += 1
    print("General-budget comparisons:", tests)

    tests = 0
    for r, k, p in product(range(1, 6), range(2, 11),
                           ps + (Q(1, 8), Q(1, 32), Q(1, 1024), Q(1, 65536))):
        n, b = k*r, p**k
        v = optima(n, r, p)
        assert v[n-1] > b and v[n] >= b
        assert (v[n] == b) == (loss(n, n-k, p) <= b), (r, k, p)
        tests += 1
    print("Exact kr boundary comparisons:", tests)

    tests = 0
    for r, k in product(range(2, 9), range(2, 13)):
        n = k*r
        c, h = comb(n, k+1), n-k
        lo, hi = Q(1, c), Q(1, c-h+1)
        assert loss(n, h, lo) <= lo**k and loss(n, h, hi) >= hi**k
        coeff = [comb(n, k+j) - comb(h, j) for j in range(1, h)]
        assert min(coeff) > 0
        bits = (c-1).bit_length()   # ceiling(log2(c)), no floating point
        good = []
        for ell in range(1, bits+1):
            p, z = Q(1, 2**ell), 2**ell-1
            v = 0
            for a in coeff:         # clear denominators at odds x = 1/z
                v = v*z + a
            ok = loss(n, h, p) <= p**k
            assert ok == (v <= z**(h-1))
            if ok:
                good.append(ell)
            tests += 1
        assert good in ([bits], [bits-1, bits]), (r, k, good)
    print("Dyadic one-bit test: 77 (r,k) pairs,", tests, "odds comparisons")

    p = Q(1, 8)
    v = optima(7, 2, p)
    assert sum(x == 0 or y == 0 for x, y in product(range(8), repeat=2)) == 15
    assert (v[1], v[6], v[7]) == (p, Q(778, 8**6), Q(4096, 8**7))
    assert loss(6, 3, p) == v[6] and loss(7, 3, p) == Q(1079, 8**7)
    assert cutoff(7, 2, p, p**3) == 7
    print("Two rounds, p=1/8: ordinary 15/64; optima (1,6,7):", v[1], v[6], v[7])
    for k in range(3, 65):
        p = Q(1, 2**k)
        v = optima(2*k+1, 2, p)
        assert v[2*k] == loss(2*k, k, p) > p**k == v[2*k+1], k
    print("Two rounds, p=2^-k: B(2k) = tail > p^k = B(2k+1), k=3..64")


if __name__ == "__main__":
    main()
