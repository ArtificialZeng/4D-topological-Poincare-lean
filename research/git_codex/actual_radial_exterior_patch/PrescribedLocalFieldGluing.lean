import NativeConstrainedFieldGluing
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Prescribed local values in native constrained field gluing

Task signature: preserve the original compact-field gluing inputs, and add
an actual smooth local rate-minus-one field `R` on an open set `O` containing
a closed set `A`. The output satisfies the homogeneous parallel constraint
on WHOLE `A`, and agrees with `R` on `A ∩ K`.

The additional homogeneous constraints are all continuous dual evaluations
of `v + rate(v) • R`.  On `K`, where the glued rate is minus one, these force
the actual vector equality.  The existing partition theorem is reused.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialExteriorPatch

/-- Native compact-field gluing with agreement with a genuine prescribed
local smooth field on a closed subset of the compact gluing region. -/
theorem glue_compact_fields_with_prescribed_local_field
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (rate : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (ι : Type*) (height : ι → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (B : ι → Set M) (K : Set M) (hcompact : IsCompact K)
    (hlocal : ∀ x : K, ∃ U : Set M, x.val ∈ U ∧ IsOpen U ∧
      ∃ W : (y : M) → TangentSpace I y,
        (∀ y ∈ U, rate y (W y) = -1) ∧
        ContMDiffOn I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) U ∧
        ∀ i y, y ∈ U → y ∈ B i → height i y (W y) = 0)
    (O A : Set M) (hO : IsOpen O) (hA : IsClosed A) (hAO : A ⊆ O)
    (R : (x : M) → TangentSpace I x)
    (hRrate : ∀ x ∈ O, rate x (R x) = -1)
    (hRsm : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle I M)) O)
    (hRheight : ∀ i x, x ∈ O → x ∈ B i → height i x (R x) = 0) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀ x ∈ K, rate x (V x) = -1) ∧
      (∀ x, -1 ≤ rate x (V x) ∧ rate x (V x) ≤ 0) ∧
      (∀ i x, x ∈ B i → height i x (V x) = 0) ∧
      (∀ x ∈ A ∩ K, V x = R x) ∧
      ∀ x ∈ A, V x + rate x (V x) • R x = 0 := by
  let J := Sum ι (StrongDual ℝ E)
  let height' : J → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun j x =>
    match j with
    | Sum.inl i => height i x
    | Sum.inr φ => φ.comp ((ContinuousLinearMap.id ℝ (TangentSpace I x)) + (rate x).smulRight (R x))
  let B' : J → Set M := fun j =>
    match j with
    | Sum.inl i => B i
    | Sum.inr _ => A
  have hlocal' : ∀ x : K, ∃ U : Set M, x.val ∈ U ∧ IsOpen U ∧
      ∃ W : (y : M) → TangentSpace I y,
        (∀ y ∈ U, rate y (W y) = -1) ∧
        ContMDiffOn I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) U ∧
        ∀ j y, y ∈ U → y ∈ B' j → height' j y (W y) = 0 := by
    intro x
    by_cases hx : x.val ∈ A
    · refine ⟨O, hAO hx, hO, R, hRrate, hRsm, ?_⟩
      intro j y hy hyB
      cases j with
      | inl i => exact hRheight i y hy hyB
      | inr φ =>
        change φ (((ContinuousLinearMap.id ℝ (TangentSpace I y)) + (rate y).smulRight (R y)) (R y)) = 0
        simp [hRrate y hy]
    · obtain ⟨U, hxU, hU, W, hWrate, hWsm, hWheight⟩ := hlocal x
      refine ⟨U ∩ Aᶜ, ⟨hxU, hx⟩, hU.inter hA.isOpen_compl,
        W, (fun y hy => hWrate y hy.1), hWsm.mono inter_subset_left, ?_⟩
      intro j y hy hyB
      cases j with
      | inl i => exact hWheight i y hy.1 hyB
      | inr φ => exact False.elim (hy.2 hyB)
  obtain ⟨V, hVsm, hVcompact, hVrate, hVbounds, hVheight⟩ :=
    NativeComparisonTransport.glue_compact_fields_with_constraints
      I rate J height' B' K hcompact hlocal'
  have hparallel : ∀x∈A, V x + rate x (V x) • R x = 0 := by
    intro x hx
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro φ
    have h := hVheight (Sum.inr φ) x hx
    change φ (((ContinuousLinearMap.id ℝ (TangentSpace I x)) +
      (rate x).smulRight (R x)) (V x)) = 0 at h
    simpa only [add_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] using h
  refine ⟨V, hVsm, hVcompact, hVrate, hVbounds, ?_, ?_, hparallel⟩
  · intro i x hx
    exact hVheight (Sum.inl i) x hx
  · intro x hx
    apply sub_eq_zero.mp
    simpa only [hVrate x hx.2,neg_one_smul,sub_eq_add_neg] using hparallel x hx.1

end Poincare4D.ActualRadialExteriorPatch
