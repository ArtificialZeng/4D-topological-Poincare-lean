import Radius
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-MARKED-TUBE-RADIUS-TRANSPORT (N4d.4a, contract `c43c1c46e`).

It audits ALL declarations, including private and generated ones, in:
- the two new owned modules;
- the owned N4c, N4b and N4a modules that they import, re-audited in this environment.

It THROWS on a nonstandard axiom dependency, an owned axiom, or an unsafe/partial/implementedBy declaration. Axiom
collection is transitive, so the consumed DG suppliers are covered: `VectorParameterizedInverse` and the isotopy
extension.

The final example is the expanded original-data consumer of the frozen raw target `radiusTransportRawTarget`
(`1ed5a6a72`). For EACH tube, as its own construction, and EVERY new radius `0 < e < κ`, ONE native isotopy from the
identity:
- fixes both physical ends and the entire zero sphere;
- sends EVERY old closed marked point onto the `(e/κ)`-scaled tube point:
  - for the attaching tube, `H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩) ↦ Ts((e/κ₃) z, m)`;
  - for the belt tube, `H₂(cellCopy(Θ₂⁻¹(n, y))) ↦ T₂((e/κ₂) n, y)`.

No simultaneous transport of both tubes is asserted. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RadiusTarget, `Radius, `StraighteningTarget, `Straightening, `MeridianTarget,
    `Meridian, `CutTubeTarget, `CutTube]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportTarget_holds
#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.nativeRadiusTransportTarget_holds
#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.radiusTransportRawTarget_holds
#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.exists_radialFamily
#print axioms DifferentialGeometry.Analysis.exists_contDiffOn_vector_inverse_of_bijective
#print axioms PartialDiffeomorph.exists_isotopy_extension_of_isCompact

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening Poincare4D.ActualMarkedTubeGerm
open Poincare4D.ActualMarkedTubeRadiusTransport
open Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example : radialTransportTarget := radialTransportTarget_holds
example : nativeRadiusTransportTarget := nativeRadiusTransportTarget_holds

example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} :
    radiusTransportRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) :=
  radiusTransportRawTarget_holds

/-- Expanded original-data consumer (see the module docstring). -/
example {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
    {N : Set (CappedCylinder (U:Set P))} (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (hc₂ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (hc₃ : c₃ ∈ allCriticalValues F)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (hdome : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (hη₂ : 0 < η₂) (η₃ : ℝ) (hη₃ : 0 < η₃) :
    ∃ (C₂ : CommonCrossing F c₂ η₂)
      (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
      (H₂ : C₂.scales.cut.adjunction ≃ₜ
        ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
      (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃)
      (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
      (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
      (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
      (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
      letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
      letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
        ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
      ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
        (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
        -- the attaching tube, its own construction
        (∀ e : ℝ, 0 < e → e < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s →
          ∃ Ψ₃ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            Ψ₃ 0 = Diffeomorph.refl (𝓡∂ 4) _ ∞ ∧
            (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ₃ t x = x) ∧
            (∀ t (m : CellBoundary 3) (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3)),
              Ψ₃ t (Ts (⟨0, h0⟩, m)).val = (Ts (⟨0, h0⟩, m)).val) ∧
            ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
              (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
              ∃ (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
                (h' : ‖(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z‖ <
                  9/8 * handleRadius (indexThreeChart F p₃ hk3)),
                Ψ₃ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                    FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
                  (Ts (⟨(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z, h'⟩,
                    m)).val) ∧
        -- the belt tube, its own construction
        (∀ e : ℝ, 0 < e → e < Real.sqrt (3*C₂.scales.b/4) →
          ∃ Ψ₂ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            Ψ₂ 0 = Diffeomorph.refl (𝓡∂ 4) _ ∞ ∧
            (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ₂ t x = x) ∧
            ∀ (n : E2) (y : CellBoundary 3)
              (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4))),
              ∃ (hlev : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
                  c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
                (h' : ‖(e / Real.sqrt (3*C₂.scales.b/4)) • n‖ < handleRadius (indexTwoChart F p₂ hk2)),
                Ψ₂ 1 (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val, hlev⟩ :
                    FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
                  (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                    (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                    (⟨(e / Real.sqrt (3*C₂.scales.b/4)) • n, h'⟩, y)).val) := by
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, -, -, -, -, -, -, -, -, -, -, hA, hB⟩ :=
    radiusTransportRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, ?_, ?_⟩
  · intro e he heκ
    obtain ⟨Rr, Φ, Ψ₃, K₃, -, hnat, hends', hfwd, -⟩ := hA e he heκ
    obtain ⟨hΨ0, _, _, _, _, _, _, _, _, _, _, hzero, _⟩ := hnat
    exact ⟨Ψ₃, hΨ0, fun t x hx => (hends' t x hx).1, fun t m h0 => (hzero t m h0).1, hfwd⟩
  · intro e he heκ
    obtain ⟨Rr, Φ, Ψ₂, K₂, -, hnat, hends', hfwd, -⟩ := hB e he heκ
    obtain ⟨hΨ0, _⟩ := hnat
    exact ⟨Ψ₂, hΨ0, fun t x hx => (hends' t x hx).1, hfwd⟩
