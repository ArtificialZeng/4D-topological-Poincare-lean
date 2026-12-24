import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FixedSmoothWitnessAllScales5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Prepare the actual fixed, spin-corrected raw collar geometry under
constant control, before making any disc or double tube. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

def step3RawScale : ControlRadius := ControlRadius.const 1 (by norm_num)

lemma step3_zero_controlDiameter {M : Type*} (δ : ControlRadius) (Z : Set M) :
    HasControlDiameter (fun _ : M => (0 : HalfLine)) δ Z := by
  intro x _ y _
  rw [dist_self]
  exact δ.pos 0

structure Step3FixedRawGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {ι κ χ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
    {pairX : χ → ι} {pairY : χ → κ}
    (F : Step3LocallyFiniteGeometry5D belt att perm p pairX pairY) where
  C : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine)) (step3CollarRadius step3RawScale)
    ι κ χ belt att perm p pairX pairY
  S_sys : AnnularSphereCollarDualSystem (fun _ : M => (0 : HalfLine)) step3RawScale (ι ⊕ κ) χ
  S_big : AnnularSphereCollarDualSystem (fun _ : M => (0 : HalfLine))
    (step3CollarRadius step3RawScale) (ι ⊕ κ) χ
  hsub : ∀ k, C.φ k '' whitneyModelOuterThickOpen ⊆ F.J.C.φ k '' whitneyModelOuterThickOpen
  hs : S_sys.sph = SmoothOuterCollarSystem.sph belt att
  hc : ∀ k, S_sys.colCore k = C.φ k '' whitneyModelOuterCollar
  hbs : S_big.sph = SmoothOuterCollarSystem.sph belt att
  hbc : ∀ k, S_big.colCore k = C.φ k '' whitneyModelBigCollar
  hSpin : ∀ k, IsSpinCompatibleWhitneyCollar (C.φ k)

section Raw
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  {χ : Type} {p : A.ι → M} {pairX : χ → A.ι} {pairY : χ → A.κ}
  (F : Step3LocallyFiniteGeometry5D A.belt A.att A.perm p pairX pairY)
  (hSP : IsSmoothStablyParallelizable4D M)

include hSP

theorem exists_step3_fixedRawGeometry :
    Nonempty (Step3FixedRawGeometry5D F) := by
  classical
  let C0 : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine))
      (step3CollarRadius step3RawScale) A.ι A.κ χ A.belt A.att A.perm p pairX pairY :=
    F.J.C.recontrol_step3 (fun _ => step3_zero_controlDiameter _ _)
  obtain ⟨C,hSpin,hsub,_⟩ := exists_spinCompatible_outerCollarSystem_4d hSP C0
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
    exists_annularSphereCollarDualSystem_pair_of_geometricDuals continuous_const step3RawScale C
      (fun _ => step3_zero_controlDiameter _ _) A.combinedSphere_injective
      A.combinedSphere_bijective_fderiv (fun _ => step3_zero_controlDiameter _ _)
      A.combinedSphere_core_locallyFinite A.combinedSphere_core_inter_finite F.J.dual
      (fun _ => step3_zero_controlDiameter _ _) F.J.s_dual F.J.pole F.J.hit hhit_out huniq
      F.J.transverse
  exact ⟨⟨C,Ssys,Sbig,hsub,hs,hc,hbs,hbc,hSpin⟩⟩

/-- The spin-corrected fixed geometric collar and big system are chosen once. -/
def step3_fixedRawGeometry : Step3FixedRawGeometry5D F :=
  Classical.choice (exists_step3_fixedRawGeometry A F hSP)

/-- The actual same fixed raw geometry has a prepared regular disc and L
input; the remaining issue is only the double tube geometry. -/
theorem exists_step3_fixedRawPreparedInput :
    let X := step3_fixedRawGeometry A F hSP
    Nonempty (Step3PreparedNeckInput5D orient X.C X.S_big) := by
  classical
  let X := step3_fixedRawGeometry A F hSP
  obtain ⟨_,_,_,_,hfill⟩ := exists_middleLevel_const_loop_filling_5d Wctrl
    (reindexRegular23Cobordism5D A.R A.eι A.eκ) A.ctrl eU
  apply exists_preparedNeckInput_4d continuous_const orient X.C
    (fun _ => step3_zero_controlDiameter _ _) X.S_sys X.hs X.hc X.S_big X.hbs X.hbc
  · intro γ
    obtain ⟨G,hG,_⟩ := hfill γ
    refine ⟨G,hG,fun _ => ⟨⟨WithLp.toLp 2 ![(1:ℝ),0],?_⟩,?_⟩⟩
    · rw [mem_sphere_zero_iff_norm]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    · rw [dist_self]
      exact lt_min ((chainControlRadius step3RawScale 4 (by omega)).pos _)
        ((chainControlRadius (step3CollarRadius step3RawScale) 4 (by omega)).pos _)
  · exact X.hSpin

end Raw

#print axioms exists_step3_fixedRawGeometry
#print axioms exists_step3_fixedRawPreparedInput

end Poincare4DModern.Outer
