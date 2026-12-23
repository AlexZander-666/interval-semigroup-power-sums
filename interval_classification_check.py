"""Check the elementary boundary cases from the literal membership recurrence."""
import json


def membership(m, h, end):
    row = [True] + [False] * end
    for n in range(m, end + 1):
        row[n] = any(row[n - a] for a in range(m, min(n, m + h) + 1))
    return row


def check_width(m, h):
    conductor = m * ((m + h - 2) // h)
    end = conductor + 2 * m + 5
    row = membership(m, h, end)
    if row[conductor - 1] or not all(row[conductor:]):
        raise ValueError(f"Unexpected conductor for {m=}, {h=}: {conductor=}")
    if h == 2 and m % 2:
        gaps = row[:conductor].count(False)
        if 2 * gaps - conductor != m // 2:
            raise ValueError(f"Unexpected gap count for {m=}, {h=}: {gaps=}")
        return
    if h == 1:
        numerator_terms = [(0, 1), (m * (m + 1), -1)]
    else:
        a = m // 2
        z = 2 * a * (a + 1)
        numerator_terms = [(0, 1), (m + 1, 1), (z, -1), (z + m + 1, -1)]
    if max(i for i, _ in numerator_terms) > end or end < conductor + 2 * m + h:
        raise ValueError(f"Checking range misses the numerator or the constant tail for {m=}, {h=}")
    denominator_terms = [(0, 1), (m, -1), (m + h, -1), (2 * m + h, 1)]
    for n in range(end + 1):
        left = sum(c * row[n - i] for i, c in denominator_terms if i <= n)
        right = sum(c for i, c in numerator_terms if i == n)
        if left != right:
            raise ValueError(f"Unexpected series coefficient for {m=}, {h=}, {n=}: {left=}, {right=}")


def check():
    low_width = without_redundancy = with_redundancy = 0
    for m in range(2, 81):
        for h in range(1, min(m, 3)):
            check_width(m, h)
            low_width += 1
        for h in (m - 1, m, 2 * m + 1):
            row = membership(m, h, 5 * m + 7)
            if row != [True] + [False] * (m - 1) + [True] * (len(row) - m):
                raise ValueError(f"Unexpected ordinary semigroup membership for {m=}, {h=}")
            if h < m:
                without_redundancy += 1
            else:
                with_redundancy += 1
    for h in range(1, 17):
        if not all(membership(1, h, 64)):
            raise ValueError(f"Unexpected multiplicity-one membership for {h=}")
    return {
        "multiplicity": [2, 80],
        "effective_widths": [1, 2],
        "low_width_inputs": low_width,
        "width_reduction_inputs": without_redundancy + with_redundancy,
        "without_redundant_generators": without_redundancy,
        "with_redundant_generators": with_redundancy,
        "multiplicity_one_checks": 16,
        "source": "additive membership via all allowed last summands",
        "positive_cases": "exact series identity through numerator and constant tail",
        "odd_width_two": "exact conductor and twice the gap count minus conductor",
        "result": "PASS",
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
