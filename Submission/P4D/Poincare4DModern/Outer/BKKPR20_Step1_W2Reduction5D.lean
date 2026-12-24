import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SurgeryPlan5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reduction of Step 1B to the geometric construction of local surgery plans.
The plans contain no hypothesis asserting global post-edit spread, the regular
cobordism package, or the tracking inequality for the final control map. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

section Initial

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Initial alternating slabs have no components cut off from the appropriate end. -/
def W2CapFreeSlabs5D (T : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  (∀ w : CappedCylinder U, T.r_sm w ≤ T.slabCut 0 →
    (connectedComponentIn {z : CappedCylinder U | T.r_sm z ≤ T.slabCut 0} w ∩
      Set.range (cappedBottom U)).Nonempty) ∧
  (∀ (k : ℕ) (w : CappedCylinder U), T.slabCut (2 * k + 1) ≤ T.r_sm w →
    T.r_sm w ≤ T.slabCut (2 * k + 2) →
    (connectedComponentIn {z : CappedCylinder U |
      T.slabCut (2 * k + 1) ≤ T.r_sm z ∧ T.r_sm z ≤ T.slabCut (2 * k + 2)} w ∩
      Set.range (cappedBottom U)).Nonempty) ∧
  (∀ (k : ℕ) (w : CappedCylinder U), T.slabCut (2 * k) ≤ T.r_sm w →
    T.r_sm w ≤ T.slabCut (2 * k + 1) →
    (connectedComponentIn {z : CappedCylinder U |
      T.slabCut (2 * k) ≤ T.r_sm z ∧ T.r_sm z ≤ T.slabCut (2 * k + 1)} w ∩
      Set.range (cappedTop U)).Nonempty)

/-- Local Morse height and vector field normal forms, with no equal-critical-value assumption. -/
def W2AdaptedCriticalGerms5D (T : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  ∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p →
    ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (R : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
      (∀ y ∈ φ.target, T.F_self (φ.symm y).1 = T.F_self p.1 + morseQuad (T.critIdx p).1 5 y) ∧
      0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
        chartVec φ T.X_self.toFun y = morseGrad2 (T.critIdx p).1 y)

/-- The start of the first geometric surgery has cap-free slabs and exact
critical germs coming from its wall-trapped source. Verticalization may have
changed the field, but not near critical points. -/
def W2PreparedInitial5D (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∃ T : WallTrappedSelfIndexedStructure hU D eU δ,
    W2CapFreeSlabs5D T ∧ W2AdaptedCriticalGerms5D T ∧
    S.Wctrl = T.Wctrl ∧ S.r_sm = T.r_sm ∧ S.F_self = T.F_self ∧ S.critIdx = T.critIdx ∧
    ∀ w : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w →
      ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
        ∀ x ∈ V, S.X_self.toFun x = T.X_self.toFun x

/-- Extraction of the actual exact normal form after verticalization.
The Morse field was changed only away from the critical germ; shrink the
Morse ball so that the whole new closed ball is inside the unchanged germ. -/
theorem W2PreparedInitial5D.exists_exact_morse_balls
    {S : BoundedSpreadMorseStructure5D hU D eU δ} (H : W2PreparedInitial5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (R : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
      p ∈ φ.source ∧ φ p = 0 ∧ φ.symm 0 = p ∧
      0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R,
        S.F_self (φ.symm y).1 = S.F_self p.1 + morseQuad (S.critIdx p).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R,
        chartVec φ S.X_self.toFun y = morseGrad2 (S.critIdx p).1 y) := by
  obtain ⟨T, _, hAdapted, _, _, hF, hi, hnear⟩ := H
  have hpT : IsCriticalPt 5 (T.F_self ∘ Subtype.val) p := by simpa only [hF] using hp
  obtain ⟨φ, R, hps, hz, hφ, hφs, hquad, hR, hcb, hmodel⟩ := hAdapted p hpT
  obtain ⟨V, hopen, hpV, hX⟩ := hnear p hpT
  have hzT : (0 : Euc5) ∈ φ.target := hz ▸ φ.map_source hps
  have hsymm : φ.symm 0 = p := by rw [← hz, φ.left_inv hps]
  have hopen' : IsOpen (φ.target ∩ φ.symm ⁻¹' V) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hopen
  have hzV : (0 : Euc5) ∈ φ.target ∩ φ.symm ⁻¹' V := ⟨hzT, by
    change φ.symm 0 ∈ V; rw [hsymm]; exact hpV⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hopen' _ hzV
  let r := min (R / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hε)
  have hrR : r ≤ R / 2 := min_le_left _ _
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hsmallR : Metric.closedBall (0 : Euc5) r ⊆ Metric.closedBall (0 : Euc5) (R / 2) :=
    Metric.closedBall_subset_closedBall hrR
  have hsmallV : Metric.closedBall (0 : Euc5) r ⊆ φ.target ∩ φ.symm ⁻¹' V :=
    (Metric.closedBall_subset_ball hrε).trans hεV
  refine ⟨φ, r, mem_maximalAtlas_of_contMDiffOn φ hφ hφs, hps, hz, hsymm, hr,
    fun y hy => (hsmallV hy).1, ?_, ?_⟩
  · intro y hy
    simpa only [hF, hi] using hquad y (hsmallV hy).1
  · intro y hy
    have hv : φ.symm y ∈ V := (hsmallV hy).2
    unfold chartVec
    rw [hX _ hv]
    simpa only [hi, chartVec] using hmodel y (hsmallR hy)

/-- Initial preparation from the actual capped data: cap-free, adapted
critical germs, both end-path controls, bottom tracking and vertical collars. -/
theorem exists_w2_preparedInitial_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2PreparedInitial5D S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) := by
  obtain ⟨Wctrl, htrack, htop⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0_and_topPaths hU D eU L₀ hL₀_proper δ hδ
  obtain ⟨T₀, C₀, hW₀, hcap₀, hcapOdd, hcapEven⟩ :=
    exists_capFree_wallTrapped_selfIndexed_with_collar_5d hU D eU Wctrl hδ
  obtain ⟨T, C, φ, R, hW, hr, hcut, _, hF, hi, hsrc, hzero, hφ, hφs, hquad,
    hR, hcb, _, hmodel⟩ := exists_morseGrad2_adapted_structure_5d T₀ C₀
  have hcap : W2CapFreeSlabs5D T := by
    unfold W2CapFreeSlabs5D
    rw [hr, hcut]
    exact ⟨hcap₀, hcapOdd, hcapEven⟩
  have hadapt : W2AdaptedCriticalGerms5D T := by
    intro p hp
    let q : {p : CappedInterior U // IsCriticalPt 5 (T₀.F_self ∘ Subtype.val) p} :=
      ⟨p, by simpa only [hF] using hp⟩
    refine ⟨φ q, R q, hsrc q, hzero q, hφ q, hφs q, ?_, hR q, hcb q, ?_⟩
    · intro y hy
      simpa only [hF, hi, Function.comp_apply] using hquad q y hy
    · intro y hy
      simpa only [hi] using hmodel q y hy
  obtain ⟨S, C', hSW, hSr, hSF, hSi, _, _, hvert, _, hnear⟩ :=
    exists_w2_verticalized_boundedSpread_5d T C
  have hW_eq : S.Wctrl = Wctrl := hSW.trans (hW.trans hW₀)
  have htrackS : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
    rw [hW_eq]
    exact htrack
  have htopS : ∀ (u₁ u₂ : U) (a b : ℝ),
      a ≤ (S.Wctrl.r (cappedTop U u₁)).1 → (S.Wctrl.r (cappedTop U u₁)).1 ≤ b →
      a ≤ (S.Wctrl.r (cappedTop U u₂)).1 → (S.Wctrl.r (cappedTop U u₂)).1 ≤ b →
      ∃ α : Path u₁ u₂, ∀ s : unitInterval,
        a - 1 / 2 ≤ (S.Wctrl.r (cappedTop U (α s))).1 ∧
        (S.Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2 := by
    rw [hW_eq]
    exact htop
  exact ⟨S, C', ⟨T, hcap, hadapt, hSW, hSr, hSF, hSi, hnear⟩, hvert,
    hasControlledEndPaths5D_of_L0_and_topPaths hδ L₀ S htrackS htopS, htrackS⟩

/-- Only middle indices survive. -/
def W2Pure23 (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3

/-- Exact same-level condition, rather than separated open index bands. -/
def W2SameLevel (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    S.F_self w.1 = ((S.critIdx w).1 : ℝ)

end Initial

/-- Residual A: construct the geometric cancellation plans, starting from
an already prepared cap-free structure. In the single-batch case it suffices
to produce a cancellation certificate covering all index 0/5 points. -/
def W2ZeroFivePlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2PreparedInitial5D S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D W2No05 S C

/-- Residual B: geometric 1→3 and 4→2 trades, after eliminating extrema.
A plan may combine aggregate local birth edits, actual cancellation batches,
and other local edits with finite-layer barriers. -/
def W2OneFourPlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D W2Pure23 S C

/-- Residual C: perform the actual local critical-value rearrangements.
The plan permits edits of the field as well as the height. No strictly
increasing scalar reparametrization is assumed to merge distinct values. -/
def W2SameLevelPlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2Pure23 S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D (fun S' => W2Pure23 S' ∧ W2SameLevel S') S C

/-- The frozen Step 1B obligation follows from the three geometric plans.
All global spread estimates, initial structures, collar compatibility,
regular-layer package and final tracking are discharged by compiled lemmas. -/
theorem bkkpr20Step1BObligation5D_of_w2Plans
    (hElim : W2ZeroFivePlanHyp5D) (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_in : ∀ t : HalfLine, δ t ≤ δ_in t := fun t => min_le_left _ _
  have hδ : ∀ t : HalfLine, δ t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S₀, C₀, hprep, hvert₀, hend₀, htrack⟩ :=
    exists_w2_preparedInitial_5d (hU := hU) (eU := eU) L₀ hL₀_proper hδ
  obtain ⟨S₁, C₁, hW₁, hr₁, hNo05, hv₀₁, hv₁₁, hA₁⟩ :=
    (hElim S₀ C₀ hδ hprep hend₀ hvert₀).realize
  have hend₁ := W2HasControlledEndPaths5D.congr_radius hend₀ hr₁
  have hvert₁ := W2CollarVertical5D.transfer hvert₀ hv₀₁ hv₁₁ hA₁
  obtain ⟨S₂, C₂, hW₂, hr₂, hPure₂, hv₀₂, hv₁₂, hA₂⟩ :=
    (hTrade S₁ C₁ hδ hNo05 hend₁ hvert₁).realize
  have hend₂ := W2HasControlledEndPaths5D.congr_radius hend₁ hr₂
  have hvert₂ := W2CollarVertical5D.transfer hvert₁ hv₀₂ hv₁₂ hA₂
  obtain ⟨S₃, C₃, hW₃, _, ⟨hPure, hSame⟩, hv₀₃, hv₁₃, hA₃⟩ :=
    (hLevel S₂ C₂ hδ hPure₂ hend₂ hvert₂).realize
  have hvert₃ := W2CollarVertical5D.transfer hvert₂ hv₀₃ hv₁₃ hA₃
  let S23 := S₃.toPure23 hPure hSame
  let C23 := C₃.toPure23 hPure hSame
  let S_out := S23.weakenRadius hδ_in
  let C_out : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S_out :=
    { toBoundedSpreadPure23Collar5D := C23.weakenRadius hδ_in
      X_vertical := hvert₃ }
  refine ⟨S_out, BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S_out C_out, ?_⟩
  intro x t
  change dist (S₃.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S₃.Wctrl.r (cappedBottom U x)) <
    δ_in (S₃.Wctrl.r (cappedBottom U (L₀ (t, x))))
  rw [hW₃, hW₂, hW₁]
  exact lt_of_lt_of_le (htrack x t) (hδ_in _)

#print axioms W2PreparedInitial5D.exists_exact_morse_balls
#print axioms exists_w2_preparedInitial_5d
#print axioms bkkpr20Step1BObligation5D_of_w2Plans
end Poincare4DModern.Outer
