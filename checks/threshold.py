"""Compute the exact uniform copy threshold using integers (Python 3.10+).

Examples:
    python checks/threshold.py --p 1/8 --rounds 2 --budget 1/512
    python checks/threshold.py --p 1/16 --rounds 5 --power 4
    python checks/threshold.py --table
"""
import argparse
from fractions import Fraction as Q


def thresholds(p: Q, rounds: int, budget: Q, limit: int) -> list[int]:
    """Backward cutoffs, stopping with a clear error if a_r > limit."""
    if not 0 < p < 1 or not 0 < budget < 1 or min(rounds, limit) < 1:
        raise ValueError("Need 0 < p,budget < 1 and positive rounds and limit.")
    m, q = p.as_integer_ratio()
    u, d = budget.as_integer_ratio()
    # row[h] counts length-s words with fewer than h nonmarked symbols.
    # row[s+1] is the total mass q**s. Rows never need to be revisited.
    s, total, row = 0, 1, [0, 1]
    a = [1]
    for _ in range(rounds):
        h = a[-1]
        while s < h or row[h] * d > total * u:
            if s == limit:
                raise OverflowError(f"The required count exceeds {limit}. "
                                    "Use a larger --limit to continue.")
            s += 1
            total *= q
            row = [0] + [m*row[j] + (q-m)*row[j-1] for j in range(1, len(row))] + [total]
        a.append(s)
    return a


def table():
    print("p=2^-k, b=p^k; extra copies a_t-kt")
    print(" k |  t=1   2   3   4   5")
    for k in (4, 8, 16, 32, 64):
        p = Q(1, 2**k)
        a = thresholds(p, 5, p**k, 400)
        print(f"{k:2} |   " + "".join(f"{a[t]-k*t:4}" for t in range(1, 6)))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--table", action="store_true", help="reproduce the fixed-round table")
    parser.add_argument("--p", type=Q, help="per-round bound as a rational, e.g. 1/8")
    parser.add_argument("--rounds", type=int, help="number of public challenges")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--budget", type=Q, help="target b as a rational")
    group.add_argument("--power", type=int, help="use the target p^k")
    parser.add_argument("--limit", type=int, default=1000,
                        help="stop if the threshold exceeds this count (default: 1000)")
    args = parser.parse_args()
    if args.table:
        if any(x is not None for x in (args.p, args.rounds, args.budget, args.power)):
            parser.error("--table is a standalone command")
        table()
        return
    if args.p is None or args.rounds is None:
        parser.error("give --table, or --p, --rounds and one of --budget / --power")
    if args.power is not None and args.power < 1:
        parser.error("--power must be positive")
    if args.power is None and args.budget is None:
        parser.error("give either --budget or --power")
    b = args.budget if args.power is None else args.p ** args.power
    try:
        a = thresholds(args.p, args.rounds, b, args.limit)
    except (ValueError, OverflowError) as err:
        parser.error(str(err))
    print("Backward thresholds a_0,...,a_r:", ", ".join(map(str, a)))
    print("Least uniform copy count:", a[-1])


if __name__ == "__main__":
    main()
