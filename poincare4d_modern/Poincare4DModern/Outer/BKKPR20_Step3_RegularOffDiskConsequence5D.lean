import Poincare4DModern.Outer.BKKPR20_Step3_OffDiskCutoff5D
import Poincare4DModern.Outer.BKKPR20_Step3_OffDiskNeckCollision5D
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D
import Poincare4DModern.Outer.BKKPR20_Step3_LocallyFiniteGeometryReduction5D

/-! The all-normal matching equations of the old annular neck model give a
further obstruction to a universal builder on regular input framings. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- The regular universal builder cannot hold for a nonempty excess family
when there is a prepared input. The obstruction changes no closed normal disk
framing data, including its differential. -/
theorem isEmpty_of_regularNeckBuilder_and_preparedInput_4d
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
    IsEmpty χ := by
  obtain ⟨build⟩ := hBuilder
  let L' : χ → AnnularCInfFramedSphere M ∅ := fun k => (I.L k).offDiskCutoff
  have hf (k : χ) : (L' k).framing = (I.L k).framing := (I.L k).offDiskCutoff_framing
  have hc (k : χ) : (L' k).core = (I.L k).core := (I.L k).offDiskCutoff_core
  have hcm (k : χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (L' k) w = annularSphereLocalCoreMap4D (I.L k) w :=
    (I.L k).offDiskCutoff_coreMap w
  have hbij (k : χ) (w : SphereS2) (v : ClosedD2) :
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L' k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L' k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
    rw [(I.L k).offDiskCutoff_fderiv w v]
    exact I.L_bij k w v
  have hdiag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (I.discCInf k).core u = (L' k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
        (annularSphereLocalCoreMap4D (L' k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := by
    intro k
    simpa only [hc k, hcm k] using I.L_disc_diag k
  have hoff : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (I.discCInf k₁).core) (Set.range (L' k₂).core) := by
    intro k₁ k₂ hne
    simpa only [hc k₂] using I.L_disc_off k₁ k₂ hne
  let F := build I.discCInf L'
    I.disc_small I.disc_bij I.disc_dp_open I.disc_fin_dp I.disc_disj_ne I.disc_int_disj
    I.disc_core_ext I.disc_core_col I.disc_avoid_big
    (fun k => by rw [hf k]; exact I.L_sub_big k)
    (fun k => by rw [hf k]; exact I.L_sub_thick k)
    (fun k => by rw [hf k]; exact I.L_small k)
    (fun k => by rw [hf k]; exact I.L_inj k)
    hbij
    (fun k w v hw => by rw [hf k]; exact I.L_mid_KW k w v hw)
    (fun k l => by rw [hf k]; exact I.L_disj_bdy k l)
    (fun k l hne => by
      change Disjoint (Set.range (L' k).framing) (Set.range (L' l).framing)
      rw [hf k, hf l]
      exact I.L_pw hne)
    hdiag hoff
  refine ⟨fun k => ?_⟩
  apply no_doubleTubedCliffordNeckFamily_of_offDiskCore orient C I.discCInf L' F k
  intro w v hv
  exact (I.L k).offDiskCutoff_extMap_large w v hv

/-- The actual consumer constructs prepared inputs, so the obstruction
applies to the universal regular contract on its actual collars. -/
theorem regularNeckBuilder_forces_empty_4d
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
    (hBuilder : Step3RegularNeckBuilder5D orient C S_big) : IsEmpty χ := by
  obtain ⟨I⟩ := exists_preparedNeckInput_4d hr orient C hφ_small_det S_sys hS_sph hS_colCore
    S_big hSbig_sph hSbig_colCore hfill_M hSpin
  exact isEmpty_of_regularNeckBuilder_and_preparedInput_4d orient C S_big I hBuilder

/-- The adopted regular-neck obligation still forces empty excess families;
the converse is automatic over an empty index. -/
theorem step3_regular_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D_regularNecks ↔ Step3ControlledGeometryObligation5D IsEmpty := by
  classical
  constructor
  · intro hStep3
    intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hStep3 S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    obtain ⟨r₀, hr₀, hp₀, C₀, S_sys₀, S_big₀, hφ₀, hs₀, hc₀, hbs₀, hbc₀, hfill₀, hSpin₀, hBuilder₀⟩ :=
      hχ (ControlRadius.const 1 (by norm_num))
    have hEmpty : IsEmpty χ := regularNeckBuilder_forces_empty_4d hr₀ orient C₀ hφ₀ S_sys₀ hs₀ hc₀ S_big₀ hbs₀ hbc₀ hfill₀ hSpin₀ hBuilder₀
    refine ⟨χ, pairX, pairY, hEmpty, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, _⟩ := hχ δ_det
    exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩
  · intro hGeom
    intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hGeom S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hEmpty, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    letI : IsEmpty χ := hEmpty
    refine ⟨χ, pairX, pairY, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
    refine ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, ⟨?_⟩⟩
    intro discCInf L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact emptyDoubleTubedCliffordNeckFamily5D orient C discCInf L


theorem step3_regular_iff_frozen :
    BKKPR20Step3Obligation5D_regularNecks ↔ BKKPR20Step3Obligation5D :=
  step3_regular_iff_controlled_geometry_empty.trans step3_frozen_iff_controlled_geometry_empty.symm

theorem step3_regular_of_locallyFinite_cancellation
    (hGeom : Step3CompactGeometricCancellationResidual5D) :
    BKKPR20Step3Obligation5D_regularNecks :=
  step3_regular_iff_controlled_geometry_empty.mpr
    (step3_controlled_geometry_of_locallyFinite (χOK := IsEmpty) hGeom)

#print axioms isEmpty_of_regularNeckBuilder_and_preparedInput_4d
#print axioms regularNeckBuilder_forces_empty_4d
#print axioms step3_regular_iff_controlled_geometry_empty
#print axioms step3_regular_iff_frozen
#print axioms step3_regular_of_locallyFinite_cancellation

end Poincare4DModern.Outer
