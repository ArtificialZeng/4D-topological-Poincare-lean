import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothWitnessRecontrol5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A single locally finite prepared geometric smooth neck witness suffices:
new controls may be chosen at every DET scale without changing any geometry.
This removes the dependence of the neck witness on an arbitrary choice of
a scale-specific collar system. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section Fixed

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  {χ : Type} {p : A.ι → M} {pairX : χ → A.ι} {pairY : χ → A.κ}
  (F : Step3LocallyFiniteGeometry5D A.belt A.att A.perm p pairX pairY)
  {r₀ : M → HalfLine} {δ₀ : ControlRadius}
  (C₀ : SmoothOuterCollarSystem r₀ (step3CollarRadius δ₀) A.ι A.κ χ
    A.belt A.att A.perm p pairX pairY)
  (S₀ : AnnularSphereCollarDualSystem r₀ (step3CollarRadius δ₀) (A.ι ⊕ A.κ) χ)

set_option maxHeartbeats 800000 in
theorem exists_step3_fixedSmoothWitness_allScales
    (hsub : ∀ k, C₀.φ k '' whitneyModelOuterThickOpen ⊆
      F.J.C.φ k '' whitneyModelOuterThickOpen)
    (hS₀s : S₀.sph = SmoothOuterCollarSystem.sph A.belt A.att)
    (hS₀c : ∀ k, S₀.colCore k = C₀.φ k '' whitneyModelBigCollar)
    (hSpin : ∀ k, IsSpinCompatibleWhitneyCollar (C₀.φ k))
    (W : Step3PreparedSmoothNeckWitness5D orient C₀ S₀)
    (δ_det : ControlRadius) :
    ∃ X : Step3ChosenScaleGeometry5D δ_det A.belt A.att A.perm p pairX pairY,
      Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big) := by
  classical
  obtain ⟨b,hb,hbp,_,hfill₀⟩ :=
    exists_middleLevel_const_loop_filling_5d Wctrl
      (reindexRegular23Cobordism5D A.R A.eι A.eκ) A.ctrl eU
  let K : F.τ ⊕ χ → Set M := Sum.elim F.K fun k =>
    Set.range (W.I.discCInf k).framing ∪ Set.range (W.F.N k).toAnnularCInfFramedSphere.framing
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : ∀ i, IsCompact (K i) := by
    intro i; cases i with
    | inl i => exact F.compact i
    | inr k =>
      exact (isCompact_range (W.I.discCInf k).framing.continuous).union
        (isCompact_range (W.F.N k).toAnnularCInfFramedSphere.framing.continuous)
  have hlf : LocallyFinite K :=
    locallyFinite_sum.mpr ⟨F.lf,W.F.lf_family⟩
  obtain ⟨r,hr,hrp,hsmall,hpair⟩ := exists_step3_control_for_locallyFinite_compact_family
    b (isProperMap_iff_tendsto_cocompact.2 ⟨hb,hbp⟩) K hc hlf
    (4 * (A.ctrl.K : ℝ) + 2) δ_det
  have hCsmall : ∀ k : χ, HasControlDiameter r
      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega))
      (C₀.φ k '' whitneyModelOuterThickOpen) := fun k x hx y hy =>
    lt_of_lt_of_le
      (hsmall (Sum.inl (F.coll k)) x (F.coll_sub k (hsub k hx))
        y (F.coll_sub k (hsub k hy))) (min_le_right _ _)
  let C := C₀.recontrol_step3 hCsmall
  have hφ : ∀ k : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen) := fun k x hx y hy =>
    lt_of_lt_of_le
      (hsmall (Sum.inl (F.coll k)) x (F.coll_sub k (hsub k hx))
        y (F.coll_sub k (hsub k hy))) (min_le_left _ _)
  have hsphsmall : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).framing) :=
    fun i x hx y hy => hsmall (Sum.inl (F.sph i)) x (F.sph_sub i hx) y (F.sph_sub i hy)
  have hdualsmall : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius δ_det 4 (by omega))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega)))
      (Set.range (F.J.dual i).framing) :=
    fun i x hx y hy => hsmall (Sum.inl (F.dual i)) x (F.dual_sub i hx) y (F.dual_sub i hy)
  have hhit_out : ∀ i, (SmoothOuterCollarSystem.sph A.belt A.att i).core (F.J.s_dual i) ∉
      (⋃ j ∈ ({j : A.ι ⊕ A.κ | j ≠ i} : Set (A.ι ⊕ A.κ)),
        Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core) ∪
      ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen) := by
    intro i hi
    exact F.J.hit_out i ((union_subset_union Subset.rfl
      (iUnion_mono fun k => closure_mono (hsub k))) hi)
  have huniq : ∀ (i : A.ι ⊕ A.κ) (x : SphereS2),
      (F.J.dual i).core x ∈
        (⋃ j, Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core) ∪
          ⋃ k, C.φ k '' whitneyModelOuterThickOpen → x = F.J.pole i := by
    intro i x hx
    exact F.J.unique_hit i x ((union_subset_union Subset.rfl (iUnion_mono hsub)) hx)
  obtain ⟨Ssys,Sbig,hs,hc,hbs,hbc⟩ :=
    exists_annularSphereCollarDualSystem_pair_of_geometricDuals hr δ_det C hφ
      A.combinedSphere_injective A.combinedSphere_bijective_fderiv hsphsmall
      A.combinedSphere_core_locallyFinite A.combinedSphere_core_inter_finite
      F.J.dual hdualsmall F.J.s_dual F.J.pole F.J.hit hhit_out huniq F.J.transverse
  have hObs : Sbig.ObsAll = S₀.ObsAll := by
    unfold AnnularSphereCollarDualSystem.ObsAll AnnularSphereCollarDualSystem.ObsSph
      AnnularSphereCollarDualSystem.ObsCol
    rw [hbs,hS₀s]
    simp only [hbc,hS₀c] <;> rfl
  have hdisc : ∀ k, HasControlDiameter r δ_det (Set.range (W.I.discCInf k).framing) :=
    fun k x hx y hy => lt_of_lt_of_le (hsmall (Sum.inr k) x (Or.inl hx) y (Or.inl hy))
      ((min_le_left _ _).trans (chainControlRadius_le_self δ_det (N := 4) (by omega) (r x)))
  have hL : ∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (Set.range (W.I.L k).framing) :=
    fun k => (hφ k).mono (W.I.L_sub_thick k)
  have hD : ∀ k, HasControlDiameter r δ_det
      (Set.range (W.F.N k).toAnnularCInfFramedSphere.framing) :=
    fun k x hx y hy => lt_of_lt_of_le (hsmall (Sum.inr k) x (Or.inr hx) y (Or.inr hy))
      ((min_le_left _ _).trans (chainControlRadius_le_self δ_det (N := 4) (by omega) (r x)))
  let W' := W.recontrol_step3 C₀ S₀ Sbig hCsmall hObs hdisc hL hD
  refine ⟨{
    r := r
    hr := hr
    hp := hrp
    C := C
    S_sys := Ssys
    S_big := Sbig
    hφ := hφ
    hs := hs
    hc := hc
    hbs := hbs
    hbc := hbc
    hfill := ?_
    hSpin := hSpin }, ⟨W'⟩⟩
  intro γ
  obtain ⟨G,hG,hnear⟩ := hfill₀ γ
  refine ⟨G,hG,fun u => ?_⟩
  obtain ⟨z,hz⟩ := hnear u
  exact ⟨z,hpair _ _ hz⟩

end Fixed

#print axioms exists_step3_fixedSmoothWitness_allScales

end Poincare4DModern.Outer
