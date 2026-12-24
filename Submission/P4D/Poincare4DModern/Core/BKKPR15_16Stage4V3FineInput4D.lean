import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3TorusHandoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualLocalCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The adopted V3 producer uses the finer true Whitney input scale and
the actual selected torus model. All previous prepared-output declarations
remain unchanged; the input is enlarged only for the existing record type
and the final output is transported back to the actual smaller input. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ δ' δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ K ι}

def P1BGeometricHandoffV3.ofEnlargedInput (h : ∀ t, δ t ≤ δ' t)
    {OG : TwoScaleProp16_1Output (P.enlargeRadius h) δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (H : P1BGeometricHandoffV3 OG N₀ G_W) :
    P1BGeometricHandoffV3 (OG.ofEnlargedInput h) N₀ G_W where
  dual := H.dual
  dual_regular := H.dual_regular
  dual_sub := H.dual_sub
  hitBase := H.hitBase
  hitSphere := H.hitSphere
  patchRadius := H.patchRadius
  patchRadius_pos := H.patchRadius_pos
  hit_room := H.hit_room
  hit_avoids_punctures := H.hit_avoids_punctures
  patch := H.patch
  patch_embedding := H.patch_embedding
  patch_center := H.patch_center
  product_patch := H.product_patch
  hit_eq := H.hit_eq
  hit_unique := H.hit_unique
  hit_preimage_unique := H.hit_preimage_unique
  hit_transverse := H.hit_transverse
  hit_sign := H.hit_sign
  dual_outside_patch_clear := H.dual_outside_patch_clear
  dual_higherA_clear := H.dual_higherA_clear
  dual_higherB_clear := H.dual_higherB_clear
  dual_foreign_body_clear := H.dual_foreign_body_clear
  dual_caps_clear := H.dual_caps_clear
  dual_protected_collar_clear := H.dual_protected_collar_clear
  collarDomain := H.collarDomain
  collarExt := H.collarExt
  collarDomain_open := H.collarDomain_open
  collarDomain_contains := H.collarDomain_contains
  collarExt_smooth := H.collarExt_smooth
  collarExt_regular := H.collarExt_regular
  collarExt_eq := H.collarExt_eq
  diskReparam := H.diskReparam
  diskReparam_cd := H.diskReparam_cd
  diskReparam_inv_cd := H.diskReparam_inv_cd
  diskReparam_closed := H.diskReparam_closed
  diskReparam_boundary := H.diskReparam_boundary
  collar_inward_match := H.collar_inward_match
  collar_inward_clear_punctures := H.collar_inward_clear_punctures
/-- The V3 output at a fixed input and fixed target radii. This is a proof
abbreviation used to isolate the dependent input transport from the
construction's large record terms. -/
abbrev P1AV3OutputAt
    (P : TwoScaleGenuineSmoothCInfDETInput r δ K ι)
    (δ_out η_fill : ControlRadius) : Prop :=
  ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
    (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
    (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
    (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
    (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
    (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
    Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ →
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
    (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet) ∧
    Nonempty (P1BGeometricHandoffV3 OG N₀ G_W)

theorem p1aV3Output_of_enlargedInput (h : ∀ t, δ t ≤ δ' t)
    (hOut : P1AV3OutputAt (P.enlargeRadius h) δ_out η_fill) :
    P1AV3OutputAt P δ_out η_fill := by
  obtain ⟨OG,N,G,h1,h2,h3,h4,h5,h6,h7,h8,h9,⟨H⟩⟩ := hOut
  refine ⟨OG.ofEnlargedInput h,N,G,h1,h2,h3,h4,h5,h6,h7,h8,h9,?_⟩
  exact ⟨H.ofEnlargedInput h⟩

end Transport

/-- The chosen clean families now have the actual fine radius needed for
the second Whitney circles, and the selected Q is prepared for punctures
and protected-band thinning. The existing Q record keeps the actual
unchanged input maps and orientations via `enlargeRadius`. -/
def P1AWhitneyCompletionHyp_fineTorus : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius η_fill)),
    let P' := P.enlargeRadius (p1aPreparedGeometricRadius_le_old η_fill)
    ∃ Q : P1APreparedStage3Output η_fill P',
      (∀ i, (Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Q.S.G' i).core = (A.G i).core) ∧
      Q.CrossGeneric ∧ Q.BadCentral ∧
      ∃ a : Q.S.κ → ℝ, ∀ k, Q.BandReady k (a k)

set_option maxHeartbeats 1500000 in
/-- The exact adopted V3 obligation, now with the finer existential scale.
The three residuals are the chosen single Casson move, prepared Whitney
completion, and actual torus/upper-stage/fresh-dual production only. -/
theorem p1a_reduction_v3_fine
    (hCasson : P1ACassonPreparedActualCancellationHyp)
    (hWhitney : P1AWhitneyCompletionHyp_fineTorus)
    (hTorus : P1AStage4TorusAttachments_v3) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPreparedGeometricRadius η_fill, ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_prepared_actual hCasson η_fill P
  obtain ⟨Q,_,_,hCross,hAway,a,ha⟩ := hWhitney η_fill P A
  let h := p1aPreparedGeometricRadius_le_old η_fill
  have hOut : P1AV3OutputAt (P.enlargeRadius h) (p1aRebasedOuterRadius η_fill) η_fill :=
    ⟨Q.toOG, stage4_v3_of_selected_torus Q hCross hAway a ha hTorus⟩
  exact p1aV3Output_of_enlargedInput h hOut

#print axioms P1BGeometricHandoffV3.ofEnlargedInput
#print axioms p1a_reduction_v3_fine
end Poincare4DModern.Core
