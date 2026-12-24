import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3RelImmersion4D
import Submission.P4D.Poincare4DModern.DiffTop.Smooth4DApproximation

set_option maxSynthPendingDepth 3

noncomputable section


/-! Manifold-side fallback: actual selected continuous loop fillings
can be smoothed and made generic relative to a prescribed regular
inward CORE collar, with exact control and obstacle avoidance. This
does not claim that an arbitrary ambient filling carries the full
specified normal framing (its obstruction is relative to the
chosen smooth collar). -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Paste a continuous filling of the inner collar circle to the
actual outer collar, and then use controlled relative approximation
and general position. The *literal* core collar, not merely the
boundary loop up to homotopy, is retained. The generic core is
allowed crossings with the earlier tower: the closed obstacle K
is the protected exterior obstacle, which misses even the
prescribed attaching circle. -/
theorem exists_ambientGenericCore_with_fixedCollar_P1C
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {a b c d R S : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < 1) (hR : 1 < R) (hRS : R < S)
    (col : Euc2 → M)
    (colCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖})
    (colSmooth : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ col
      {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S})
    (colImm : ∀ u : Euc2, c ≤ ‖u‖ → ‖u‖ ≤ 1 →
      IsManifoldImmersionAt 2 4 col u)
    (colInj : InjOn col {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (F : C(ClosedD2,M))
    (seam : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) = col (a • z.1))
    (clear : Disjoint (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) K)
    (control : HasControlDiameter r δ
      (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1})) :
    ∃ (g : Euc2 → M) (V : Set Euc2),
      IsOpen V ∧ ClosedD2 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 → g u = col u) ∧
      Disjoint (g '' ClosedD2) K ∧
      HasControlDiameter r δ (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  let A : Set Euc2 := {u | ‖u‖ ≤ a}
  let B : Set Euc2 := {u | a ≤ ‖u‖}
  let inn (u : A) : ClosedD2 :=
    ⟨a⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
        inv_mul_le_iff₀ ha, mul_one]
      exact u.2)⟩
  have hInn : Continuous inn := (continuous_subtype_val.const_smul a⁻¹).subtype_mk _
  let D : Euc2 → M := fun u =>
    if h : u ∈ A then F (inn ⟨u,h⟩) else col u
  have eqSeam (u : Euc2) (hA : u ∈ A) (hB : u ∈ B) :
      F (inn ⟨u,hA⟩) = col u := by
    have hn : ‖u‖ = a := le_antisymm hA hB
    let z : BoundaryS1 := ⟨a⁻¹ • u,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha), hn,
        inv_mul_cancel₀ ha.ne'])⟩
    have he : inn ⟨u,hA⟩ = boundaryS1ToD2 z := rfl
    rw [he,seam z]
    exact congrArg col (smul_inv_smul₀ ha.ne' u)
  have eqA : ∀ u (hu : u ∈ A), D u = F (inn ⟨u,hu⟩) :=
    fun u hu => dite_eq_left hu
  have eqB : EqOn D col B := by
    intro u hu
    by_cases h : u ∈ A
    · rw [eqA u h,eqSeam u h hu]
    exact dite_eq_right h
  have hDA : ContinuousOn D A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : A.domRestrict D = F ∘ inn := funext fun u => eqA _ u.2
    rw [he]
    exact F.continuous.comp hInn
  have hDB : ContinuousOn D B := colCont.congr (fun u hu => eqB hu)
  have unionAB : A ∪ B = univ := by
    ext u
    simp only [mem_union, mem_univ, iff_true,A,B,mem_ofPred_eq]
    exact le_total _ _
  have hDcont : Continuous D := continuousOn_univ.mp
    (unionAB ▸ hDA.union_of_isClosed hDB
      (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm))
  have hsub : D '' ClosedD2 ⊆
      range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : u ∈ A
    · exact Or.inl ⟨_, (eqA u h).symm⟩
    have hB : u ∈ B := by
      change a ≤ ‖u‖
      exact le_of_lt (lt_of_not_ge (show ¬ ‖u‖ ≤ a from h))
    exact Or.inr ⟨u,⟨hB,mem_closedBall_zero_iff.mp hu⟩, (eqB hB).symm⟩
  let C : Set Euc2 := {u | b ≤ ‖u‖ ∧ ‖u‖ ≤ R}
  let U : Set Euc2 := {u | a < ‖u‖ ∧ ‖u‖ < S}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hC : IsClosed C := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hCU : C ⊆ U := fun _ h => ⟨hab.trans_le h.1,h.2.trans_lt hRS⟩
  have hDsmooth : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ D U :=
    colSmooth.congr (fun u hu => eqB hu.1.le)
  obtain ⟨f,V,hV,hDV,_,_,hfsmooth,hfix,hfclear,hfctrl,_⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK hDcont
      (clear.mono_left hsub) (control.mono hsub) hC hU hCU hDsmooth zero_lt_one
  have hfc (u : Euc2) (hu : u ∈ C) : f u = col u :=
    (hfix _ hu).trans (eqB (hab.le.trans hu.1))
  have hfcolImm (u : Euc2) (hu : u ∈ ClosedD2) (hcu : c ≤ ‖u‖) :
      IsManifoldImmersionAt 2 4 f u := by
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hO : IsOpen {v : Euc2 | b < ‖v‖ ∧ ‖v‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have huO : u ∈ {v : Euc2 | b < ‖v‖ ∧ ‖v‖ < R} :=
      ⟨hbc.trans_le hcu,hu1.trans_lt hR⟩
    have ev : f =ᶠ[𝓝 u] col :=
      Filter.eventually_of_mem (hO.mem_nhds huO) (fun _ h => hfc _ ⟨h.1.le,h.2.le⟩)
    have huEq : f u = col u := ev.self_of_nhds
    have ev' : chartAt Euc4 (f u) ∘ f =ᶠ[𝓝 u] chartAt Euc4 (col u) ∘ col := by
      rw [huEq]
      exact ev.mono fun _ e => congrArg (chartAt Euc4 (col u)) e
    change Function.Injective (fderiv ℝ (chartAt Euc4 (f u) ∘ f) u)
    rw [ev'.fderiv_eq]
    exact colImm u hcu hu1
  have hfcolInj : InjOn f {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv he
    exact colInj hu hv ((hfc u ⟨hbc.le.trans hu.1,hu.2.trans hR.le⟩).symm.trans
      (he.trans (hfc v ⟨hbc.le.trans hv.1,hv.2.trans hR.le⟩)))
  have hcpos : 0 < c := ha.trans (hab.trans hbc)
  obtain ⟨g,hg,heq,_,hgclear,hgctrl,himm,htrans,hfin,hinter,_,_,_⟩ :=
    exists_rel_generic_immersion_2_4 hr hK hcpos hcd hd hV hDV hfsmooth
      hfclear hfctrl hfcolImm hfcolInj
      (surf := (Fin.elim0 : Fin 0 → Euc2 → M)) (fun j => Fin.elim0 j)
      (P_pts := ∅) finite_empty (K_c := (Fin.elim0 : Fin 0 → Set (Euc 1)))
      (curve := (Fin.elim0 : Fin 0 → Euc 1 → M))
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) zero_lt_one
  exact ⟨g,V,hV,hDV,hg,
    fun u hu hu1 => (heq u hu).trans (hfc u ⟨(hbc.trans hcd).le.trans hu,hu1.trans hR.le⟩),
    hgclear,hgctrl,himm,htrans,hfin,hinter⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_ambientGenericCore_with_fixedCollar_P1C
