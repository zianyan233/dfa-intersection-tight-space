# Tight nondeterministic space bounds for intersection of explicit binary automata

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25144961.svg)](https://doi.org/10.5281/zenodo.25144961)

[Preprint (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [Lean core](lean/Bank.lean) · [Exact checks](verification/check.py) · [Proof audit](AUDIT.md) · [Independent reproducibility review](REVIEW.md)

**Scope:** Tight nondeterministic space bounds and worst-case witness lengths for explicit complete binary DFA intersection with a growing number of inputs. This does **not** solve the [fixed-k unconditional time question in Wehar §7](https://arxiv.org/pdf/2512.00297v2#page=12) and is not a claim to solve a named open problem.

Given an unbounded list of explicit complete binary DFAs, does some word belong to every language?

| Input measure | Space scale H | Longest shortest common word |
| --- | --- | --- |
| Total bits n in locally numbered tables | n log log n / log n | 2^Θ(H) |
| Total number N of states | N (log log N)² / log N | 2^Θ(H) |

**Decision:** there is a nondeterministic O(H) workspace algorithm, and none in o(H). This excludes a uniform little-o bound, not a pointwise lower bound for every size. The lower bound is a logspace simulation of one diagonal language, **not** an inference from long witnesses.

**Witnesses:** the extremum is over instances of at most the given budget. Even requiring the common language to have exactly one word gives the same scale.

The main device is a q-valued register with q^q possible addresses in just 3q+2 states before fixed-alphabet recoding. The register compares addresses only while its digit is zero. A whole revolution brings every possible initial datum to zero for testing, then restores it.

The bit bound strengthens the explicit-table exclusion in [Wehar, Theorem 4](https://arxiv.org/pdf/2512.00297v2#page=5). This is an independent quantitative refinement, not a solution to a named conjecture or a claim of publication. See [AUDIT.md](AUDIT.md) for the exact model and proof boundaries.

## Reproduce

Use Python 3.10 or later with assertions enabled. There are no third-party Python dependencies. Lean 4.33.1 and the matching Mathlib are required for the proof.

```sh
sha256sum -c SHA256SUMS
python3 verification/check.py > observed.txt
diff -u verification/expected.txt observed.txt
python3 verification/reader.py > observed-reader.txt
diff -u verification/reader.txt observed-reader.txt
python3 verification/controller.py > observed-controller.txt
diff -u verification/controller.txt observed-controller.txt
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true lean/Bank.lean > observed-axioms.txt
diff -u verification/axioms.txt observed-axioms.txt
```

The 92 theorem reports concern the finite proof core. The two controller interfaces explicitly assume the program outputs the indicated traces. The [paper](paper/main.pdf) proves the program constructions, diagonal and complexity-theoretic steps in ordinary mathematics. Neither time nor space complexity is machine-checked end to end.

## Files

- [Lean theorem reports](verification/axioms.txt): each theorem in the merged source.
- [check.py](verification/check.py): all address/data updates through q=4, local controller transitions, bit decoder, inductive counting, table reader, size inequalities.
- [reader.py](verification/reader.py): 1,024 nondeterministic bit transition systems and all their four-bit configurations.
- [controller.py](verification/controller.py): fixed instruction set, nine exact synchronized-product searches and singleton certificates by path counting.
- [CITATION.cff](CITATION.cff) and [MIT license](LICENSE).
