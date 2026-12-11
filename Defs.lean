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

end CampbellGeelenKroeker2310
