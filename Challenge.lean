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
