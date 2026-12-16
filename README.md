# Disproof of a Conjecture of Campbell, Geelen, and Kroeker on Average Line-Length and Plane-Size in Matroids

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033797](https://doi.org/10.5281/zenodo.25033797)  
**Source Problem:** [arXiv:2310.02826](https://arxiv.org/abs/2310.02826)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033797)

This Lean formalization disproves Conjecture 2.6 of Campbell, Geelen, and Kroeker (Combinatorica 45 (2025), Art. 53; arXiv:2310.02826), which asked whether bounded average line-length forces bounded average plane-size in simple matroids of rank at least 6. Extending Ben Lund's rank-5 projective-geometry direct-sum construction PG(2, p) ⊕ U_{2, n} reported in that paper, the mechanically checked Lean proof constructs rank-6 simple matroid witnesses PG(3, p) ⊕ U_{2, m} (for primes p) with average line-length at most 3 and average plane-size at least p + 2, establishing ¬ Conjecture2_6 using only standard Lean axioms. The companion research note (RESEARCH_NOTE.pdf) proves broader analytical results in prose: (1) a general direct-sum dilution principle on PG(r - k, q) ⊕ U_{k-1, n} refuting the conjecture for every line-length threshold alpha_2 > 2 and every rank r >= 6 via finite-field-representable matroids, as well as its higher-dimensional analogue for every flat rank k >= 3 and rank r >= 2k - 1; (2) truncated free extensions of rank-4 paving matroids from Witt's Miquelian spherical 3-designs S(3, q + 1, q^3 + 1) refuting the conjecture at alpha_2 = 2 (every line has length 2, hence in every restriction) with Tutte 4-connectivity in every rank r >= 6, which is sharp because every 5-connected matroid of rank at least 6 has every plane of size 3; and (3) adjoining points of F_{q^m} \ F_q along a single F_q-line of PG(r - 1, q) inside PG(r - 1, q^m) to yield 3-connected finite-field-representable counterexamples for every alpha_2 > 2, rank r >= 4, and flat rank 3 <= k <= r - 1, attaining the maximum Tutte connectivity compatible with a line of length at least 3. Thus the companion note settles finite-field-representable refutations for every threshold alpha_2 > 2, while leaving the finite-field-representable case at alpha_2 = 2 undetermined.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 3 Lean modules (1,377 lines total), including the 91-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (91 lines, SHA-256 `f13ed1f830df9ee0…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `CampbellGeelenKroeker2310.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `CampbellGeelenKroeker2310.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `CampbellGeelenKroeker2310.IsSimple` | Simple finite matroid M (no loops and no parallel pairs) |
| `CampbellGeelenKroeker2310.rankFlats` | F_k(M), the finite set of rank-k flats of M |
| `CampbellGeelenKroeker2310.avgLineLength` | avgLineLength(M) = (1 / |L(M)|) sum_{L in L(M)} |L|, average cardinality of a rank-2 flat |
| `CampbellGeelenKroeker2310.avgPlaneSize` | avgPlaneSize(M) = (1 / |P(M)|) sum_{P in P(M)} |P|, average cardinality of a rank-3 flat |
| `CampbellGeelenKroeker2310.Conjecture2_6` | Conjecture 2.6 of Campbell, Geelen, and Kroeker (arXiv:2310.02826v2, Section 2, p. 4) |
| `CampbellGeelenKroeker2310.pg3` | PG(3, p), rank-4 projective 3-space over F_p (private construction in Solution.lean) |
| `CampbellGeelenKroeker2310.unif2` | U_{2, m}, rank-2 uniform matroid on m elements (private construction in Solution.lean) |
| `CampbellGeelenKroeker2310.counterexample_for_prime` | Rank-6 witness PG(3, p) ⊕ U_{2, m} with avgLineLength <= 3 and avgPlaneSize >= p + 2 (k = 3, r = 6 instance of Proposition 4) |
| `CampbellGeelenKroeker2310.answer` | Boolean witness false, refuting Conjecture 2.6 |
| `CampbellGeelenKroeker2310.main_target` | Disproof of Conjecture 2.6 (¬ Conjecture2_6, Theorem 1) |

**Scope:** Proves ¬ Conjecture2_6 (with answer := false) via the rank-6 projective direct-sum witnesses PG(3, p) ⊕ U_{2, m} (extending Ben Lund's rank-5 precursor PG(2, p) ⊕ U_{2, n}) with average line-length at most 3 and average plane-size at least p + 2: it is false that for every real alpha_2 there exists real alpha_3 such that every finite simple matroid M on Fin n of rank at least 6 with avgLineLength M <= alpha_2 satisfies avgPlaneSize M <= alpha_3. Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The disproof of Conjecture 2.6 (¬ Conjecture2_6, Theorem 1) is formally mechanized in Lean using only standard axioms via the rank-6 projective direct-sum family PG(3, p) ⊕ U_{2, m} with average line-length at most 3, extending Ben Lund's rank-5 precursor PG(2, p) ⊕ U_{2, n} (Defs.lean, Solution.lean). The general rank and higher-dimensional finite-field-representable direct-sum family (Theorem 1(a), Lemma 3, Proposition 4, for alpha_2 > 2), the alpha_2 = 2 and 4-connected truncated spherical 3-design paving family (Theorem 1(b), Proposition 5, without a finite-field representability result), the 3-connected finite-field-representable subfield line-extension family (Theorem 1(c), Proposition 6, for alpha_2 > 2), and the Tutte connectivity girth barrier (Theorem 1(d), Proposition 2) are proved analytically in prose in the companion Research Note, leaving the finite-field-representable case at alpha_2 = 2 undetermined.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=3 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `f13ed1f830df9ee0…`, `Defs.lean` `177a716cbf8e1d33…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install galois numpy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install galois numpy`.

```bash
git clone https://github.com/linh-math-proofs/campbell-geelen-kroeker-2310-02826-c26
cd campbell-geelen-kroeker-2310-02826-c26
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms CampbellGeelenKroeker2310.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install galois numpy
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_campbell_geelen_kroeker_2310_02826_c26,
  author       = {Linh V. H. Le},
  title        = {Disproof of a Conjecture of Campbell, Geelen, and Kroeker on Average Line-Length and Plane-Size in Matroids},
  year         = {2026},
  doi          = {10.5281/zenodo.25033797},
  url          = {https://doi.org/10.5281/zenodo.25033797}
}
```
