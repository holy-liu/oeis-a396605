# A sharp cubic cutoff and an equality criterion for OEIS A396605

Zhipeng Liu · 18 December 2026 · [OEIS A396605](https://oeis.org/A396605)

[Two-page English note](TwoConjectures.pdf) · [Chinese proof](证明说明.md) · [Lean source](Colmant.lean) · [Axiom audit](lean.log)

Let $a(n)$ be the minimum of $|n-d\varphi(d)|$ over divisors $d>1$ of $n$, for $n\ge2$. We address two numbered conjectures in Pierre Colmant's [Recherches sur les suites d'entiers](https://doi.org/10.5281/zenodo.24661515) (November 2026).

- **Conjecture 1.18, p. 6.** If $q$ is prime, $a(n)=n-q(q-1)$ and $n>q^3$, then $n/q$ is prime. Every odd prime $q$ attains the cutoff as an exception.
- **Conjecture 1.25, p. 7.** For $v\ge2$ the number of preimages is $2(\tau(v)-1)$ exactly for odd primes. On the full domain $v\ge1$ of Proposition 1.23 there is one further equality at $v=1$, with both sides zero. A refined upper bound counts the possible negative-sign choices separately. Colmant had proved the odd-prime case already in Corollary 1.24.

## Verification

OpenAI Codex assisted with the proof search, writing, Lean formalization and Python checks. The proof starts from the definition of the sequence and requires no computational hypotheses. This research note has not undergone peer review.

## Reproduce

The proof uses Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. A fresh checkout with Lean and Lake can use the following commands. The first two download dependencies. A matching existing Mathlib checkout can also compile the source directly with Lean, as in the supplied log.

```sh
lake update
lake exe cache get
lake build Colmant
lake env lean Audit.lean
python check.py
```

The Lean file contains the entire proof. The axiom lists for the six main results in [lean.log](lean.log) contain only the standard axioms propext, Classical.choice and Quot.sound. The Python script needs Python 3.10 or later and uses only the standard library. It checks examples independently of Lean and verifies a digest of [the OEIS b-file](https://oeis.org/A396605/b396605.txt). It also exhausts all fibers up to 1000 because $a(n)=v>0$ implies $n\le v^2$. Results appear in [check.log](check.log).

| Lean declaration | Content |
| --- | --- |
| conjecture_1_18 | The quotient by $q$ is prime above the cubic threshold |
| exceptions_finite | The exceptional set is finite |
| cubic_sharp | Sharpness for each odd prime |
| refined_bound | The refined bound for values at least two |
| conjecture_1_25 | Equality criterion for values at least two |
| equality_all_positive | Full classification including one |

The printed page numbers of Chapter 1 correspond to PDF pages 19–21 for the band definition and both conjectures. The source PDF examined has SHA-256 `3c2b6273c80ed7a8c72f5b852906a13d243d411c2fc996a750d7112d0536e9db`. Compile [the TeX file](TwoConjectures.tex) with Tectonic to regenerate the paper.

## Scope and prior work

The [OEIS entry](https://oeis.org/A396605) and [Left to Solve](https://lefttosolve.com/p/oeis-a396605) discuss a previously settled density question for the zero terms. The [author's shorter paper](https://doi.org/10.5281/zenodo.24640142) also discusses the possible preimages and a separate conjecture about the range. This note concerns the two specific questions from the book. No priority claim is made.
