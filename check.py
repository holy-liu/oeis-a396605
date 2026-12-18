"""Cross-check A396605 by an inclusive divisor sieve, independent of Lean.
Run with Python 3.10+ and no dependencies. No network requests.
"""
from collections import Counter
from hashlib import sha256

N = 1_000_000
LIMIT = 1000
# https://oeis.org/A396605/b396605.txt, normalized as ASCII "n a(n)\n".
REF = "b3c523aa3961911483116a0aa22221bd0a78f5ef2e7ac9ff766bb176f3c4cffe"


def check(condition, details):
    if not condition:
        raise ValueError(details)


def main():
    phi = list(range(N + 1))
    for p in range(2, N + 1):
        if phi[p] == p:
            for i in range(p, N + 1, p):
                phi[i] -= phi[i] // p

    def prime(p):
        return p >= 2 and phi[p] == p - 1

    # The n divisor initializes the minimum. Visit every proper divisor > 1.
    a = [abs(n - n * phi[n]) for n in range(N + 1)]
    for d in range(2, N // 2 + 1):
        w = d * phi[d]
        for n in range(2*d, N + 1, d):
            dist = abs(n - w)
            if dist < a[n]:
                a[n] = dist
    raw = "".join(f"{n} {a[n]}\n" for n in range(2, 1001))
    check(sha256(raw.encode("ascii")).hexdigest() == REF, "OEIS digest mismatch")
    print("OEIS b-file matched exactly for 2 <= n <= 1000 (999 values).")

    # For band membership q(q-1) <= n. Include every possible prime q.
    qs = {q*(q-1): q for q in range(2, N+1) if q*(q-1) <= N and prime(q)}
    exceptions = {q: [] for q in qs.values()}
    tested = 0
    freq = Counter()
    for n in range(2, N+1):
        v = a[n]
        if v <= LIMIT:
            freq[v] += 1
        q = qs.get(n - v)
        if q is None:
            continue
        tested += 1
        check(n % q == 0, (q, n, "missing prime divisor"))
        if not prime(n // q):
            check(n <= q**3, (q, n, "outside band cutoff"))
            exceptions[q].append(n)
    print(f"Band members through n = {N}: {tested}. All pass the cubic bound.")
    sharp = 0
    for q, xs in exceptions.items():
        if 3 <= q and q**3 <= N:
            check(xs and xs[-1] == q**3, (q, xs))
            sharp += 1
        if q in (2, 3, 5, 7, 11):
            print(f"q = {q:2d}   exceptions = {xs}")
    print(f"Cubic sharpness checked for {sharp} odd primes.")

    # All preimages of v > 0 satisfy n <= v^2 because d | v and
    # d*phi(d) <= d*(d-1) <= v*(v-1). Thus the fibers below are complete.
    check(LIMIT**2 <= N, "sieve too short")
    for v in range(1, LIMIT+1):
        ds = [d for d in range(2, v+1) if v % d == 0]
        refined = len(ds) + sum(d*phi[d] > v for d in ds)
        check(freq[v] <= refined, (v, freq[v], refined))
        check((freq[v] == 2*len(ds)) == (v == 1 or (prime(v) and v != 2)), v)
    print(f"Refined bound and equality classification verified for 1 <= v <= {LIMIT}.")
    print("All finite checks passed. General proofs are in Colmant.lean.")


if __name__ == "__main__":
    main()
