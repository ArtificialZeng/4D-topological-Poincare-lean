import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_DegenerateNeckObstruction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Consequences of the singular-framing obstruction, using the actual
compiled disc and Clifford sphere producers. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

theorem frozenNeckBuilder_forces_empty_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hBuilder : Step3FrozenNeckBuilder5D orient C S_big) :
    IsEmpty χ := by
  classical
  have hfill_big : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)) := fun γ => by
    obtain ⟨G, hb, hd⟩ := hfill_M γ
    exact ⟨G, hb, fun u => by obtain ⟨z, hz⟩ := hd u; exact ⟨z, lt_of_lt_of_le hz (min_le_right _ _)⟩⟩
  have hfill_det : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius δ_det 4 (by omega) (r (G u)) := fun γ => by
    obtain ⟨G, hb, hd⟩ := hfill_M γ
    exact ⟨G, hb, fun u => by obtain ⟨z, hz⟩ := hd u; exact ⟨z, lt_of_lt_of_le hz (min_le_left _ _)⟩⟩
  -- Step 1: Build all framed inner Whitney discs `discCInf k`!
  have hdisc_ex : ∀ k : χ,
      ∃ D : CInfFramedDisc (C.b_int k),
        HasControlDiameter r δ_det (Set.range D.framing) ∧
        (∀ q : StandardHandle,
          Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 q)) ∘ D.extMap) (handleToEuc4 q))) ∧
        (∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
        {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ D.core q.1 = D.core q.2}.Finite ∧
        (∀ l : χ, l ≠ k → Disjoint (Set.range D.framing) (Set.range (C.b_int l).map)) ∧
        Disjoint (D.framing '' handleInterior) (Set.range (C.b_int k).map) ∧
        (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 63 / 64 → D.core u ∉ S_big.ObsAll) ∧
        (∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
          discCoreMap4D D u = C.φ k (whitneyInnerCoreEuc4 u)) ∧
        (∀ u : ClosedD2, 63 / 64 ≤ ‖(u : Euc 2)‖ → D.core u = C.φ k (whitneyInnerCoreEuc4 u.1)) := fun k =>
    exists_cinfFramedDisc_rel_inward_collar_4d hr C hφ_small_det S_sys hS_sph hS_colCore
      S_big hSbig_sph hSbig_colCore hfill_big k (hSpin k)
  choose discCInf hdisc_small hdisc_bij hdisc_dp_open hdisc_fin_dp hdisc_disj_ne
    hdisc_int_disj hdisc_avoid_big hdisc_core_ext hdisc_core_col using hdisc_ex
  -- Step 2: Lift oriented `thinSuperEllipsoid` Clifford tori `L k` and nullhomotopies `H_L k`!
  obtain ⟨L, H_L, hL_sub_big, hL_sub_thick, hL_small, hL_inj, hL_bij, hL_mid_KW, hL_disj_bdy, hL_pw,
      hL_disc_diag, hL_disc_off, hHL_bdy⟩ :=
    liftThinSuperEllipsoidAnnular_4d orient C hφ_small_det S_big hSbig_colCore
      discCInf hdisc_avoid_big hdisc_core_ext hdisc_core_col
  exact isEmpty_of_frozenNeckBuilder_4d orient C S_big hBuilder discCInf L hdisc_avoid_big hL_sub_big
    hL_mid_KW hL_disj_bdy hL_pw hL_disc_diag hL_disc_off

/-- The frozen universal neck builder forces geometric, not merely algebraic,
Kronecker intersections in the updated data. This is a necessary consequence,
not a proof that geometric cancellation is impossible. -/
def Step3GeometricKroneckerConsequence5D : Prop :=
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
        ∀ i j m, m ∈ Set.range (A'.att j).core ∩ Set.range (A'.belt i).core →
          A'.perm i = j ∧ m = p i

theorem step3_frozen_implies_geometricKronecker
    (hStep3 : BKKPR20Step3Obligation5D) : Step3GeometricKroneckerConsequence5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := hStep3 S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag i j m hm
  obtain ⟨χ, pairX, pairY, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
  obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, hBuilder⟩ :=
    hχ (ControlRadius.const 1 (by norm_num))
  have hEmpty : IsEmpty χ := frozenNeckBuilder_forces_empty_4d hr hp orient
    (fun x => ⟨⟨θ_T x, hpT x⟩, ⟨θ_S x, hpS x⟩⟩)
    C hφ S_sys hs hc S_big hbs hbc hfill hSpin hBuilder
  by_contra hbad
  obtain ⟨k, _, _, _⟩ := C.excess_cover i j m hm hbad
  exact hEmpty.false k

#print axioms frozenNeckBuilder_forces_empty_4d
#print axioms step3_frozen_implies_geometricKronecker
end Poincare4DModern.Outer
