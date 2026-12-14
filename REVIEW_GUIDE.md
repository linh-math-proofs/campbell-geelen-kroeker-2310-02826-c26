# Review guide: Disproof of a Conjecture of Campbell, Geelen, and Kroeker on Average Line-Length and Plane-Size in Matroids

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25037455](https://doi.org/10.5281/zenodo.25037455)
- **Source problem:** [arXiv:2310.02826](https://arxiv.org/abs/2310.02826)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 91 | `f13ed1f830df9ee003e3dfd67dc4c260da0381da901ba1c2acde4451f9cf5350` |
| [`Defs.lean`](Defs.lean) | 53 | `177a716cbf8e1d33ba373edd327ba2acee84bee0970fc5dc7a1afd6175552e4c` |
| [`comparator.json`](comparator.json) | 15 | `0603f0f66230b0168649379df8f4a7b2115cbbe52cc269000a8c10de8367c98a` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `CampbellGeelenKroeker2310.main_target`
- **Exported answer/definition(s):** `CampbellGeelenKroeker2310.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace CampbellGeelenKroeker2310

/-- A matroid `M` on `Fin n` is *simple* (`arXiv:2310.02826v2`, Appendix A, p. 21) if it has no
loops (every ground element forms an independent singleton) and no parallel pairs (every pair of
distinct ground elements is independent). -/
def IsSimple {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  (∀ e ∈ M.E, M.Indep {e}) ∧
  (∀ e ∈ M.E, ∀ f ∈ M.E, e ≠ f → M.Indep {e, f})

/-- The finite set `ℱ_k(M)` of rank-`k` flats of a matroid `M` on `Fin n`
(`arXiv:2310.02826v2`, Section 2, p. 3, and Appendix A, p. 21). -/
noncomputable def rankFlats {n : ℕ} (M : Matroid (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  letI := Classical.decPred fun F : Finset (Fin n) =>
    M.IsFlat (F : Set (Fin n)) ∧ M.eRk (F : Set (Fin n)) = k
  Finset.univ.filter fun F : Finset (Fin n) =>
    M.IsFlat (F : Set (Fin n)) ∧ M.eRk (F : Set (Fin n)) = k

/-- The average line-length of `M`, i.e. the average cardinality of a rank-`2` flat in
`ℒ(M) = ℱ_2(M)` (`arXiv:2310.02826v2`, Sections 1–2, pp. 1–4). -/
noncomputable def avgLineLength {n : ℕ} (M : Matroid (Fin n)) : ℝ :=
  (∑ L ∈ rankFlats M 2, (L.card : ℝ)) / ((rankFlats M 2).card : ℝ)

/-- The average plane-size of `M`, i.e. the average cardinality of a rank-`3` flat in
`𝒫(M) = ℱ_3(M)` (`arXiv:2310.02826v2`, Sections 1–2, pp. 1–4). -/
noncomputable def avgPlaneSize {n : ℕ} (M : Matroid (Fin n)) : ℝ :=
  (∑ P ∈ rankFlats M 3, (P.card : ℝ)) / ((rankFlats M 3).card : ℝ)

/-- Conjecture 2.6 (`\label{conj_matroids}`) of Campbell, Geelen, and Kroeker
(`arXiv:2310.02826v2`, Section 2, PDF p. 4; *Combinatorica* 45 (2025), Art. 53):
for every real number `α₂`, there is a real number `α₃` such that, for any simple matroid `M`
with rank at least `6`, if the average line-length of `M` is at most `α₂`, then the average
plane-size is at most `α₃`. -/
def Conjecture2_6 : Prop :=
  ∀ α₂ : ℝ, ∃ α₃ : ℝ,
    ∀ (n : ℕ) (M : Matroid (Fin n)),
      IsSimple M →
      6 ≤ M.eRank →
      avgLineLength M ≤ α₂ →
      avgPlaneSize M ≤ α₃

/-- Anchor 1: the free matroid `U_{6,6}` on `Fin 6` is simple of rank `6`, has `15` lines of
average length `2`, and has `20` planes of average size `3`. -/
theorem sanity_free_matroid_rank_six :
    let M : Matroid (Fin 6) := Matroid.freeOn Set.univ
    IsSimple M ∧ 6 ≤ M.eRank ∧
      (rankFlats M 2).card = 15 ∧ avgLineLength M = 2 ∧
      (rankFlats M 3).card = 20 ∧ avgPlaneSize M = 3 := by
  sorry

/-- Anchor 2 (`arXiv:2310.02826v2`, Section 1, p. 2, `U_{2,a} ⊕ U_{2,a}` at `a = 3`): the direct
sum of two `3`-point lines is a simple rank-`4` matroid on `6` elements with `11` lines of average
length `24 / 11` and `6` planes, each of size `4` (average plane-size `4`). -/
theorem sanity_direct_sum_two_lines :
    ∃ M : Matroid (Fin 6),
      IsSimple M ∧ M.eRank = 4 ∧
      (rankFlats M 2).card = 11 ∧ avgLineLength M = 24 / 11 ∧
      (rankFlats M 3).card = 6 ∧ avgPlaneSize M = 4 := by
  sorry

/-- Anchor 3 (`arXiv:2310.02826v2`, Appendix A, p. 21): in any simple matroid, every pair of
distinct ground elements lies in a rank-`2` flat (line). -/
theorem sanity_simple_two_points_span_line {n : ℕ} (M : Matroid (Fin n)) (hM : IsSimple M)
    {e f : Fin n} (he : e ∈ M.E) (hf : f ∈ M.E) (hne : e ≠ f) :
    ∃ L ∈ rankFlats M 2, e ∈ L ∧ f ∈ L := by
  sorry

/-- Anchor 4: in any matroid on `Fin n` of rank at least `3`, the sets of lines and planes are
nonempty, the average line-length is at least `2`, and the average plane-size is at least `3`. -/
theorem sanity_rank_ge_three_averages_ge {n : ℕ} (M : Matroid (Fin n)) (hr : 3 ≤ M.eRank) :
    2 ≤ avgLineLength M ∧ 3 ≤ avgPlaneSize M := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then Conjecture2_6 else ¬ Conjecture2_6 := by
  sorry

end CampbellGeelenKroeker2310
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ Conjecture2_6 (with answer := false) via the rank-6 projective direct-sum witnesses PG(3, p) ⊕ U_{2, m} (extending Ben Lund's rank-5 precursor PG(2, p) ⊕ U_{2, n}) with average line-length at most 3 and average plane-size at least p + 2: it is false that for every real alpha_2 there exists real alpha_3 such that every finite simple matroid M on Fin n of rank at least 6 with avgLineLength M <= alpha_2 satisfies avgPlaneSize M <= alpha_3. Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The disproof of Conjecture 2.6 (¬ Conjecture2_6, Theorem 1) is formally mechanized in Lean using only standard axioms via the rank-6 projective direct-sum family PG(3, p) ⊕ U_{2, m} with average line-length at most 3, extending Ben Lund's rank-5 precursor PG(2, p) ⊕ U_{2, n} (Defs.lean, Solution.lean). The general rank and higher-dimensional finite-field-representable direct-sum family (Theorem 1(a), Lemma 3, Proposition 4, for alpha_2 > 2), the alpha_2 = 2 and 4-connected truncated spherical 3-design paving family (Theorem 1(b), Proposition 5, without a finite-field representability result), the 3-connected finite-field-representable subfield line-extension family (Theorem 1(c), Proposition 6, for alpha_2 > 2), and the Tutte connectivity girth barrier (Theorem 1(d), Proposition 2) are proved analytically in prose in the companion Research Note, leaving the finite-field-representable case at alpha_2 = 2 undetermined.
- **Statement divergences from source paper:** The archived Lean proof proves the exact negated conjecture ¬ Conjecture2_6 directly via the rank-6 projective direct-sum family PG(3, p) ⊕ U_{2, m} (at alpha_2 = 3, with p prime and m = L_0 * p + p + 1, giving avgLineLength M <= 3 and avgPlaneSize M >= p + 2), extending Ben Lund's rank-5 precursor PG(2, p) ⊕ U_{2, n} reported in Campbell, Geelen, and Kroeker (arXiv:2310.02826, Section 2). The companion Research Note additionally proves in prose the general rank and higher-dimensional finite-field-representable family PG(r - k, q) ⊕ U_{k-1, n} (all r >= 2k - 1 and all alpha_2 > 2), the doubly sharp alpha_2 = 2 and 4-connected truncated spherical 3-design paving family T_r(M(S(3, q + 1, q^3 + 1)) ⊕ U_{r-1, r-1}) (without a finite-field representability result), the 3-connected finite-field-representable subfield line-extension family (for all alpha_2 > 2), and the Tutte connectivity girth barrier, leaving the finite-field-representable case at alpha_2 = 2 undetermined.

## 3. Proof architecture and module map

Defs.lean defines IsSimple, rankFlats, avgLineLength, avgPlaneSize, and Conjecture2_6 over Mathlib's Matroid (Fin n). Solution.lean constructs the rank-4 projective space pg3 p on normalized vectors of F_p^4 (proving simplicity, rank 4, exact line size p + 1, and plane size >= p + 2) and the rank-2 uniform matroid unif2 m on Fin m, characterizes ranks and flats of Matroid.sum transferred to Fin n via mapEquiv, and proves in counterexample_for_prime that PG(3, p) ⊕ U_{2, m} (with m = L_0 * p + p + 1) is simple of rank 6 with avgLineLength <= 3 and avgPlaneSize >= p + 2. Finally, main_target derives ¬ Conjecture2_6 from the infinitude of primes.

Total Lean source: **3 modules** (**1,377 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 91 | `IsSimple` (L18), `rankFlats` (L24), `avgLineLength` (L32), `avgPlaneSize` (L37), `Conjecture2_6` (L45), `sanity_free_matroid_rank_six` (L55), +5 more |
| [`Defs.lean`](Defs.lean) | 53 | `IsSimple` (L18), `rankFlats` (L24), `avgLineLength` (L32), `avgPlaneSize` (L37), `Conjecture2_6` (L45) |
| [`Solution.lean`](Solution.lean) | 1233 | Section 1: General Matroid & Finset Helpers — `answer` (L1216), `main_target` (L1218) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=3 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install galois numpy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms CampbellGeelenKroeker2310.main_target'
```
