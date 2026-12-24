import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Merge an actual prepared original-sheet external family with the
finite compatible foreign-Whitney source patches. The Whitney framing,
all source maps and its compact envelope are kept exactly; the merged
closed obstacle is the union of the two source-complement obstacles. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {m : ℤ} {rW rt : ℝ} {Φ : Euc4 → M} {Q : Set M}
  {n t : ℕ} {surf : Fin n → Euc 2 → M} {dom : Fin n → Set (Euc 2)}
  (C : CleanWhitneyState m rW rt Φ Q surf dom)
  {extra : Fin t → Euc 2 → M} {extD : Fin t → Set (Euc 2)}

def CleanWhitneyState.coreMap (p : Euc 2) : M := C.Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])

/-- Merge two finite external chart families if the new one meets only
the strict active Whitney interior and has no coincident distinct
branches there, including between the old and new families. This is
the exact compatibility condition proved by disjoint original-sheet
and foreign-Whitney patch carriers. -/
def CleanWhitneyState.add_external_patches
    {Q' : Set M}
    (hQ' : ∀ p ∈ parabLens2D, C.coreMap p ∉ Q')
    (hInt : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extD j,
      C.coreMap p = extra j y → p ∈ parabLensInt2D)
    (hDomInt : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extD j,
      C.coreMap p = extra j y → y ∈ interior (extD j))
    (hTr : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extD j,
      IsManifoldTransverseAt 4 (C.coreMap) (extra j) p y)
    (hFin : ∀ j, {py : Euc 2 × Euc 2 |
      py.1 ∈ parabLens2D ∧ py.2 ∈ extD j ∧ C.coreMap py.1 = extra j py.2}.Finite)
    (hNo : ∀ j₁ j₂, ∀ y₁ ∈ extD j₁, ∀ y₂ ∈ extD j₂, (j₁ ≠ j₂ ∨ y₁ ≠ y₂) →
      extra j₁ y₁ = extra j₂ y₂ → ∀ p ∈ parabLens2D, C.coreMap p ≠ extra j₁ y₁)
    (hCross : ∀ i j, ∀ x ∈ dom i, ∀ y ∈ extD j, surf i x ≠ extra j y) :
    CleanWhitneyState m rW rt Φ (Q ∪ Q') (Fin.addCases surf extra) (Fin.addCases dom extD) where
  rW_pos := C.rW_pos
  rtop_pos := C.rtop_pos
  rtop_le := C.rtop_le
  rtop_lt := C.rtop_lt
  Ψ_W := C.Ψ_W
  sm := C.sm
  bij := C.bij
  eq_top := C.eq_top
  img_sub := C.img_sub
  img_in := C.img_in
  disj_K := fun p hp h => h.elim (C.disj_K p hp) (hQ' p hp)
  F_disj_int := C.F_disj_int
  self_tr := C.self_tr
  dp_fin := C.dp_fin
  dp_int := C.dp_int
  ext_int := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using C.ext_int j
    | right j => simpa only [Fin.addCases_right,CleanWhitneyState.coreMap] using hInt j
  ext_dom_int := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using C.ext_dom_int j
    | right j => simpa only [Fin.addCases_right,CleanWhitneyState.coreMap] using hDomInt j
  ext_tr := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using C.ext_tr j
    | right j =>
      simp only [Fin.addCases_right]
      change ∀ p ∈ parabLens2D, ∀ y ∈ extD j,
        IsManifoldTransverseAt 4 C.coreMap (extra j) p y
      exact hTr j
  ext_fin := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using C.ext_fin j
    | right j => simpa only [Fin.addCases_right,CleanWhitneyState.coreMap] using hFin j
  ext_no_dp_on_W := by
    intro j₁ j₂
    induction j₁ using Fin.addCases with
    | left i =>
      induction j₂ using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        intro y₁ hy₁ y₂ hy₂ hne he p hp
        have hne' : i ≠ j ∨ y₁ ≠ y₂ := hne.imp (fun h e => h (congrArg (Fin.castAdd t) e)) id
        exact C.ext_no_dp_on_W i j y₁ hy₁ y₂ hy₂ hne' he p hp
      | right j =>
        simp only [Fin.addCases_left,Fin.addCases_right]
        intro y₁ hy₁ y₂ hy₂ _ he
        exact False.elim (hCross i j y₁ hy₁ y₂ hy₂ he)
    | right i =>
      induction j₂ using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left,Fin.addCases_right]
        intro y₁ hy₁ y₂ hy₂ _ he
        exact False.elim (hCross j i y₂ hy₂ y₁ hy₁ he.symm)
      | right j =>
        simp only [Fin.addCases_right]
        intro y₁ hy₁ y₂ hy₂ hne he p hp
        have hne' : i ≠ j ∨ y₁ ≠ y₂ := hne.imp (fun h e => h (congrArg (Fin.natAdd n) e)) id
        exact hNo i j y₁ hy₁ y₂ hy₂ hne' he p hp

/-- Compact closed external domains and smooth maps are preserved by
the finite sum enumeration consumed by the local master move. -/
theorem stage3_addExternal_smooth_compact
    (hS : ∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j))
    (hD : ∀ j, IsCompact (dom j))
    (hS' : ∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (extra j))
    (hD' : ∀ j, IsCompact (extD j)) :
    (∀ j : Fin (n+t), ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (Fin.addCases surf extra j)) ∧
      (∀ j : Fin (n+t), IsCompact (Fin.addCases dom extD j)) := by
  constructor
  · intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using hS j
    | right j => simpa only [Fin.addCases_right] using hS' j
  · intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using hD j
    | right j => simpa only [Fin.addCases_right] using hD' j

end
#print axioms CleanWhitneyState.add_external_patches
#print axioms stage3_addExternal_smooth_compact
end Poincare4DModern.Core
