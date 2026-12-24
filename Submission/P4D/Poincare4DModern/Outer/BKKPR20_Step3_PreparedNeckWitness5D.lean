import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_RegularNeckConsumer5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Prepared Step 3 neck data and consumer

Separate the actual chosen Whitney discs and lifted annular model spheres
from the remaining neck construction. The prepared input producer builds
the controlled, regular disc and sphere data below using the existing
collar-to-disc and Clifford-model lemmas. The neck witness asks for the
neck family on the same chosen inputs, rather than a universal constructor
on unrelated smooth parametrizations.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- The geometric input that the Step 3 collar and model-sphere producers prepare. -/
structure Step3PreparedNeckInput5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k)
  L : χ → AnnularCInfFramedSphere M ∅
  H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M)
  disc_small : ∀ k, HasControlDiameter r δ_det (Set.range (discCInf k).framing)
  disc_bij : ∀ (k : χ) (q : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
      (handleToEuc4 q))
  disc_dp_open : ∀ (k : χ) (x y : ClosedD2), x ≠ y →
    (discCInf k).core x = (discCInf k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_fin_dp : ∀ k : χ,
    {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite
  disc_disj_ne : ∀ k l : χ, l ≠ k →
    Disjoint (Set.range (discCInf k).framing) (Set.range (C.b_int l).map)
  disc_int_disj : ∀ k : χ,
    Disjoint ((discCInf k).framing '' handleInterior) (Set.range (C.b_int k).map)
  disc_core_ext : ∀ k : χ, ∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
    discCoreMap4D (discCInf k) u = C.φ k (whitneyInnerCoreEuc4 u)
  disc_core_col : ∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
    (discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1)
  disc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 →
    (discCInf k).core u ∉ S_big.ObsAll
  L_sub_big : ∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar
  L_sub_thick : ∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen
  L_small : ∀ k,
    HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (L k).framing)
  L_inj : ∀ k, Function.Injective (L k).framing
  L_bij : ∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))
  L_mid_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
    (L k).framing (w, v) ∉ C.K_W
  L_disj_bdy : ∀ (k l : χ),
    Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)
  L_pw : Pairwise (Disjoint on fun k : χ => Set.range (L k).framing)
  L_disc_diag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
    |w₀.1 2| < 3 / 4 ∧
    (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
      (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0
  L_disc_off : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
    Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)
  HL_bdy : ∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
    (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w

/-- The remaining geometric output is a neck family on one prepared input;
there is no universal quantifier over all discs or sphere parametrizations. -/
structure Step3PreparedNeckWitness5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  I : Step3PreparedNeckInput5D orient C S_big
  F : DoubleTubedCliffordNeckFamily orient C I.discCInf I.L

/-- The collar-to-disc and thin-superellipsoid constructions produce this prepared input
from the existing controlled collar, loop-filling and spin data. The theorem does not assume or
produce a neck family. -/
theorem exists_preparedNeckInput_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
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
    : Nonempty (Step3PreparedNeckInput5D orient C S_big) := by
  classical
  have hfill_big : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)) := fun γ => by
    obtain ⟨G, hb, hd⟩ := hfill_M γ
    exact ⟨G, hb, fun u => by obtain ⟨z, hz⟩ := hd u; exact ⟨z, lt_of_lt_of_le hz (min_le_right _ _)⟩⟩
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
  exact ⟨{
    discCInf := discCInf
    L := L
    H_L := H_L
    disc_small := hdisc_small
    disc_bij := hdisc_bij
    disc_dp_open := hdisc_dp_open
    disc_fin_dp := hdisc_fin_dp
    disc_disj_ne := hdisc_disj_ne
    disc_int_disj := hdisc_int_disj
    disc_core_ext := hdisc_core_ext
    disc_core_col := hdisc_core_col
    disc_avoid_big := hdisc_avoid_big
    L_sub_big := hL_sub_big
    L_sub_thick := hL_sub_thick
    L_small := hL_small
    L_inj := hL_inj
    L_bij := hL_bij
    L_mid_KW := hL_mid_KW
    L_disj_bdy := hL_disj_bdy
    L_pw := hL_pw
    L_disc_diag := hL_disc_diag
    L_disc_off := hL_disc_off
    HL_bdy := hHL_bdy
  }⟩

/-- A universal regular-input builder, if supplied, gives a witness on any already prepared input.
The converse is not asserted. -/
theorem preparedNeckWitness_of_regularNeckBuilder
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hBuilder : Step3RegularNeckBuilder5D orient C S_big) :
    Nonempty (Step3PreparedNeckWitness5D orient C S_big) := by
  obtain ⟨buildNecks⟩ := hBuilder
  exact ⟨⟨I, buildNecks I.discCInf I.L I.disc_small I.disc_bij I.disc_dp_open I.disc_fin_dp
    I.disc_disj_ne I.disc_int_disj I.disc_core_ext I.disc_core_col I.disc_avoid_big I.L_sub_big
    I.L_sub_thick I.L_small I.L_inj I.L_bij I.L_mid_KW I.L_disj_bdy I.L_pw I.L_disc_diag I.L_disc_off⟩⟩

/-- Re-prove the annular-geometry consumer using the chosen prepared input
and its actual neck family. The remaining fields of BKKPR20Step34AnnularGeomData
are identical to the original consumer output. -/
theorem exists_annularGeomData_of_step2_collars_and_prepared_necks_4d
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
    (hWitness : Nonempty (Step3PreparedNeckWitness5D orient C S_big)) :
    ∃ G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ,
      G.perm = perm ∧ G.p = p ∧ G.S_sys = S_sys := by
  classical
  have hfill_det : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius δ_det 4 (by omega) (r (G u)) := fun γ => by
    obtain ⟨G, hb, hd⟩ := hfill_M γ
    exact ⟨G, hb, fun u => by obtain ⟨z, hz⟩ := hd u; exact ⟨z, lt_of_lt_of_le hz (min_le_left _ _)⟩⟩
  obtain ⟨W⟩ := hWitness
  let I := W.I
  obtain ⟨dualCInf, hdual_small, hdual_disj_bdy, hdual_bij, hlf, hdd_fin, hdd_tr,
      hdd_diag, hdd_off, hdu_du, hdu_self⟩ :=
    buildDoubleTubedCliffordDuals_4d orient C I.discCInf I.L I.H_L I.L_inj I.L_bij I.L_mid_KW
      I.L_disj_bdy I.L_pw I.L_disc_diag I.L_disc_off I.HL_bdy
      (fun γ => by obtain ⟨G, hb, _⟩ := hfill_M γ; exact ⟨G, hb⟩) W.F
  -- Step 4: Package `BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ`!
  refine ⟨{
    continuous_r := hr
    proper_r := hr_prop
    orient := orient
    S_sys := S_sys
    hfill_M := hfill_det
    perm := perm
    p := p
    hp_in := fun x => by
      simpa only [hS_sph, SmoothOuterCollarSystem.sph, Sum.elim_inl, Sum.elim_inr] using hp_in x
    pairX := pairX
    pairY := pairY
    K_W := C.K_W
    b_int := C.b_int
    col := C.col
    K_W_eq := by
      unfold SmoothOuterCollarSystem.K_W AnnularSphereCollarDualSystem.ObsSph
      rw [hS_sph]
      congr 1
      refine Set.iUnion_congr fun k => ?_
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, ⟨hx.1, hx.2.le⟩⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_range_eq := fun k => (C.range_col_eq k).trans (hS_colCore k).symm
    col_disj_p := fun k => by rw [C.range_col_eq k]; exact C.φ_disj_p k
    col_A := fun k => by
      have h1 : Set.range (S_sys.sph (Sum.inr (pairY k))).core = Set.range (att (pairY k)).core := by
        rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k, C.col_A k]
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, whitneyModelSheetA_subset_outerCollar hx⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_B := fun k => by
      have h1 : Set.range (S_sys.sph (Sum.inl (pairX k))).core = Set.range (belt (pairX k)).core := by
        rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k, C.col_B k]
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, whitneyModelSheetB_subset_outerCollar hx⟩, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, hz, rfl⟩
    col_otherA := fun k y hy => by
      have h1 : Set.range (S_sys.sph (Sum.inr y)).core = Set.range (att y).core := by rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k]
      exact (C.φ_otherA_thick k y hy).mono_right (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen')
    col_otherB := fun k x hx => by
      have h1 : Set.range (S_sys.sph (Sum.inl x)).core = Set.range (belt x).core := by rw [hS_sph]; rfl
      rw [h1, C.range_col_eq k]
      exact (C.φ_otherB_thick k x hx).mono_right (Set.image_mono whitneyModelOuterCollar_subset_outerThickOpen')
    excess_cover := fun x y m hm hnot => by
      have hm' : m ∈ Set.range (att y).core ∩ Set.range (belt x).core := by
        simpa only [hS_sph, SmoothOuterCollarSystem.sph, Sum.elim_inl, Sum.elim_inr] using hm
      obtain ⟨k, hkx, hky, hmk⟩ := C.excess_cover x y m hm' hnot
      exact ⟨k, hkx, hky, (C.range_col_eq k).symm ▸ hmk⟩
    discCInf := I.discCInf
    disc_small := I.disc_small
    disc_bijective_fderiv := I.disc_bij
    disc_dp_open := I.disc_dp_open
    disc_finite_dp := I.disc_fin_dp
    disc_disjoint_bdy_ne := fun k₁ k₂ hne => I.disc_disj_ne k₁ k₂ hne.symm
    disc_int_disjoint_bdy := I.disc_int_disj
    dualCInf := dualCInf
    dual_small := hdual_small
    dual_disjoint_bdy := hdual_disj_bdy
    dual_bijective_fderiv := hdual_bij
    locally_finite := hlf
    disc_dual_finite := hdd_fin
    disc_dual_trans := hdd_tr
    disc_dual_diag_sum := fun k => by
      obtain ⟨hfin', hsum'⟩ := hdd_diag k
      convert hsum' using 1
    disc_dual_off_sum := fun k₁ k₂ hne => by
      obtain ⟨hfin', hsum'⟩ := hdd_off k₁ k₂ hne
      convert hsum' using 1
    dual_dual_finite := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose
    dual_dual_trans := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose_spec.1
    dual_dual_sum := fun k₁ k₂ hne => (hdu_du k₁ k₂ hne).choose_spec.2
    dual_self_finite := fun k => (hdu_self k).choose
    dual_self_trans := fun k => (hdu_self k).choose_spec.1
    dual_self_sum := fun k => (hdu_self k).choose_spec.2
  }, rfl, rfl, rfl⟩
end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.exists_preparedNeckInput_4d
#print axioms Poincare4DModern.Outer.preparedNeckWitness_of_regularNeckBuilder
#print axioms Poincare4DModern.Outer.exists_annularGeomData_of_step2_collars_and_prepared_necks_4d
