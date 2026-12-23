"""Cross-check the unbounded interval theorem on a bounded, reproducible grid."""
from collections import Counter


def original_coefficients(m, h):
    # Stop at the first run of m members. Adding m then proves all larger values are members.
    members = [True]
    run = 1
    while run < m:
        v = len(members)
        member = any(members[v - g] for g in range(m, min(m + h, v) + 1))
        members.append(member)
        run = run + 1 if member else 0
    degree = len(members) - m
    polynomial = [1] + [int(members[j]) - int(members[j - 1]) for j in range(1, degree + 1)]
    return degree, polynomial


def power_sum(p, k):
    powers = [0]
    terms = [(j, a) for j, a in enumerate(p) if j and a]
    for i in range(1, k + 1):
        total = -sum(a * powers[i-j] for j, a in terms if j < i)
        if i < len(p):
            total -= i * p[i]
        powers.append(total)
    return powers[k]


if __name__ == "__main__":
    counts = Counter()
    for m in range(4, 61):
        for h in range(3, m):
            degree, p = original_coefficients(m, h)
            t = (m - 2) // h + 1
            k = t * (m + 1) + 1
            value = power_sum(p, k)
            if (degree, value) != (t * m, 1 + (-1)**t * k):
                raise ValueError(f"Unexpected degree or power sum for {m=}, {h=}: {degree=}, {value=}")
            if abs(value) <= degree:
                raise ValueError(f"Power sum does not exceed the degree for {m=}, {h=}")
            counts["all"] += 1
            counts["t=1"] += int(t == 1)
            counts["even t"] += int(t % 2 == 0)
            counts["h=3 original residue"] += int(h == 3 and m % 3 == 2)
            counts["adjacent at first transition"] += int(t * h == m - 1)
    print("Original generator recurrence through first run; integer Newton recurrence.")
    print("Domain 4 <= m <= 60 and 3 <= h < m.")
    for name, count in counts.items():
        print(f"{name}: {count}")
