import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExactFrozenReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ObligationReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_LocallyFiniteControlCoarsening5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Refine the geometry reduction: no uniform original-radius spread is needed
if the geometric families have a locally finite compact carrier cover. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- Raw collar and dual data, together with locally finite compact carriers.
The constant zero base of J imposes no original-radius condition. -/
structure Step3LocallyFiniteGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  J : Step3UnscaledGeometry5D (fun _ : M => 0) belt att perm p pairX pairY
  τ : Type
  K : τ → Set M
  compact : ∀ i, IsCompact (K i)
  lf : LocallyFinite K
  coll : χ → τ
  sph : ι ⊕ κ → τ
  dual : ι ⊕ κ → τ
  coll_sub : ∀ k, J.C.φ k '' whitneyModelOuterThickOpen ⊆ K (coll k)
  sph_sub : ∀ i, Set.range (SmoothOuterCollarSystem.sph belt att i).framing ⊆ K (sph i)
  dual_sub : ∀ i, Set.range (J.dual i).framing ⊆ K (dual i)

/-- Rebase raw geometry from the dummy zero function to a real-valued function
whose diameter on each chosen compact carrier is at most two. -/
def Step3LocallyFiniteGeometry5D.rebase
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (F : Step3LocallyFiniteGeometry5D belt att perm p pairX pairY)
    (base : M → ℝ)
    (hK : ∀ i x, x ∈ F.K i → ∀ y, y ∈ F.K i → |base x - base y| ≤ 2) :
    Step3UnscaledGeometry5D base belt att perm p pairX pairY :=
  { C := F.J.C
    dual := F.J.dual
    s_dual := F.J.s_dual
    pole := F.J.pole
    hit := F.J.hit
    hit_out := F.J.hit_out
    unique_hit := F.J.unique_hit
    transverse := F.J.transverse
    B := 2
    collar_spread := fun k x hx y hy => hK (F.coll k) x (F.coll_sub k hx) y (F.coll_sub k hy)
    sphere_spread := fun i x hx y hy => hK (F.sph i) x (F.sph_sub i hx) y (F.sph_sub i hy)
    dual_spread := fun i x hx y hy => hK (F.dual i) x (F.dual_sub i hx) y (F.dual_sub i hy) }

/-- Scale-independent geometric producer using compact carriers, not uniform
spread of the original slab radius. -/
def Step3LocallyFiniteGeometryResidual5D (χOK : Type → Prop) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          χOK χ ∧
          Nonempty (Step3LocallyFiniteGeometry5D A'.belt A'.att A'.perm p pairX pairY)

/-- The complete controlled-geometry stage also follows with a locally finite
compact carrier package, regardless of its diameter in the original radius. -/
theorem step3_controlled_geometry_of_locallyFinite
    {χOK : Type → Prop} (h : Step3LocallyFiniteGeometryResidual5D χOK) :
    Step3ControlledGeometryObligation5D χOK := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := h S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, hχ, ⟨F⟩⟩ := hA' θ_S θ_T p hpS hpT hdiag
  refine ⟨χ, pairX, pairY, hχ, ?_⟩
  obtain ⟨b, hb, hb_prop, _, hfill₀⟩ :=
    exists_middleLevel_const_loop_filling_5d S.Wctrl
      (reindexRegular23Cobordism5D A'.R A'.eι A'.eκ) A'.ctrl eU
  have hb' : IsProperMap b := isProperMap_iff_tendsto_cocompact.2 ⟨hb, hb_prop⟩
  obtain ⟨τ, hτ, hτp, hK⟩ :=
    exists_slow_coarsening_for_locallyFinite_compact_family b hb' F.K F.compact F.lf
  let b' := τ ∘ b
  let J := F.rebase (fun x => (b' x).1) hK
  have hb'p := isProperMap_iff_tendsto_cocompact.1 (hτp.comp hb')
  let B := max (4 * (A'.ctrl.K : ℝ) + 2) 2
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  intro δ_det
  obtain ⟨r, _, hr, hp, hpair⟩ :=
    exists_proper_controlRescaling_for_step3 b' hb'p.1 hb'p.2 B hB δ_det
  have hSP : IsSmoothStablyParallelizable4D M_mid :=
    isSmoothStablyParallelizable4D_regularLevel_cappedCylinder S.F_self_smooth_int S.regular_level_five_halves
  obtain ⟨C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hSpin⟩ :=
    J.assemble hSP hr δ_det
      (fun x y hh => (hpair x y (hh.trans (le_max_right _ _))).1)
      A'.combinedSphere_injective A'.combinedSphere_bijective_fderiv
      A'.combinedSphere_core_locallyFinite A'.combinedSphere_core_inter_finite
  refine ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, ?_, hSpin⟩
  intro γ
  obtain ⟨G, hG, hnear⟩ := hfill₀ γ
  refine ⟨G, hG, fun u => ?_⟩
  obtain ⟨z, hz⟩ := hnear u
  have hτ_le := hτ.dist_le_mul (b (G u)) (b (γ z))
  simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hτ_le
  exact ⟨z, (hpair _ _ (hτ_le.trans (hz.trans (le_max_left _ _)))).1⟩

#print axioms step3_controlled_geometry_of_locallyFinite

/-- Compact-carrier geometry production, with arbitrary excess index. -/
def Step3CompactGeometryResidual5D : Prop :=
  Step3LocallyFiniteGeometryResidual5D (fun _ => True)

/-- Compact-carrier geometric cancellation; sufficient for the frozen interface
because its universal builder forces empty excess families. -/
def Step3CompactGeometricCancellationResidual5D : Prop :=
  Step3LocallyFiniteGeometryResidual5D IsEmpty

theorem step3_regular_obligation_of_locallyFinite_residuals
    (hGeom : Step3CompactGeometryResidual5D) (hNeck : Step3RegularNeckProduction5D) :
    BKKPR20Step3Obligation5D_regularNecks := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := step3_controlled_geometry_of_locallyFinite (χOK := fun _ => True) hGeom S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, _, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
  refine ⟨χ, pairX, pairY, ?_⟩
  intro δ_det
  obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
  exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin,
    hNeck orient hr hp C S_sys S_big hφ hs hc hbs hbc hfill hSpin⟩

#print axioms step3_regular_obligation_of_locallyFinite_residuals

theorem step3_frozen_of_locallyFinite_cancellation
    (hGeom : Step3CompactGeometricCancellationResidual5D) : BKKPR20Step3Obligation5D :=
  step3_frozen_iff_controlled_geometry_empty.mpr
    (step3_controlled_geometry_of_locallyFinite (χOK := IsEmpty) hGeom)

#print axioms step3_frozen_of_locallyFinite_cancellation

end Poincare4DModern.Outer
