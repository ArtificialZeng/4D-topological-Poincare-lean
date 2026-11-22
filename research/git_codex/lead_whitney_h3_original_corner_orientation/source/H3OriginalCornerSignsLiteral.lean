import H3ActualCornerOrientation

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalCorner

theorem sourceTransition_target (χ : NativeChart) {c : OpenPartialHomeomorph Sphere2 ℂ}
    {p : Sphere2} (A : LocalAdmission SphereModel c p) :
    (sourceTransition χ A).target = (c '' A.room) ∩ (c.symm ⁻¹' χ.e.source) := by
  change A.restriction.target ∩ (c.symm ⁻¹' χ.e.source) = _
  rw [A.restriction_target]

theorem ambientTransition_target {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 4) S]
    {M : IntersectionAmbient S} {q : S} (V : OpenLevelRoom M q)
    (A : LocalAdmission (𝓡∂ 4) V.pullback q) (e : LevelChart (S := S)) :
    (ambientTransition V A e).target = e.target ∩ (e.symm ⁻¹' A.room) := by
  change e.target ∩ (e.symm ⁻¹' A.restriction.source) = _
  rw [A.restriction_source]

/-- The derivative of a literal inverse transition is inverse to the derivative
of the forward transition at the corresponding point. -/
theorem transition_inverse_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : EuclideanChange V) {x : V} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ V ∧
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ V := by
  have hy := e.toPartialEquiv.mapsTo hx
  have hd := ((e.contMDiffOn.contMDiffAt
    (e.open_source.mem_nhds hx)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hi := ((e.symm.contMDiffOn.contMDiffAt
    (e.open_target.mem_nhds hy)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hxy : e.symm (e x) = x := e.toPartialEquiv.left_inv hx
  have lef : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with w hw using e.toPartialEquiv.left_inv hw
  have rig : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds hy] with w hw using e.toPartialEquiv.right_inv hw
  have hd' : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by rw [hxy]; exact hd
  exact ⟨(hasFDerivAt_id x).unique ((hi.comp x hd).congr_of_eventuallyEq lef.symm) |>.symm,
    (hasFDerivAt_id (e x)).unique ((hd'.comp (e x) hi).congr_of_eventuallyEq rig.symm) |>.symm⟩

section Original
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}

/-- Two systems on the same raw middle have literally the same ascenders.
Identical terminal Casson motion on the original descenders identifies the
other maps, allowing the R2 immersion data to be transported to the old maps. -/
def oriented_on_original_maps (B : BSystem T i) {L : SlabLevelsR2 T}
    (B₂ : BSystemR2 T L i)
    (move : ∀ k s, B₂.casson.map 1 ((Bc.raw.Bhandles i).descending k s).val =
      B.casson.map 1 ((Bc.raw.Bhandles i).descending k s).val) :
    OrientedSheets B₂.ambient B.d B.a := by
  have hd : B₂.d = B.d := by
    funext k
    apply ContinuousMap.ext
    intro s
    apply Subtype.ext
    rw [B₂.d_eq, B.d_eq, move]
  have ha : B₂.a = B.a := by
    funext j
    apply ContinuousMap.ext
    intro s
    apply Subtype.ext
    rw [B₂.a_eq, B.a_eq]
  exact hd ▸ ha ▸ B₂.sheets

/-- The quotient jets are evaluated on this actual native corner's derivative. -/
def HasOriginalQuotientJets {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (N : ActualCorner C r G) : Prop :=
  letI := (T.Nsmooth i 7).charts
  normalQuotient N.model.derivative
    (Submodule.Quotient.mk (fderiv ℝ (G.chart ∘ B.d k ∘ χd.e.symm)
      (descEndpoint C r) (Complex.I * velocity C.descending.curve r))) = (1, 0) ∧
  normalQuotient N.model.derivative
    (Submodule.Quotient.mk (fderiv ℝ (G.chart ∘ B.a j ∘ χa.e.symm)
      (ascEndpoint C r) (Complex.I * velocity C.ascending.curve (!r)))) = (0, 1)

theorem ActualCorner.sign_with_original_jets
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (N : ActualCorner C r G)
    (H : letI := (T.Nsmooth i 7).charts; OriginalHitAdmission O C r G.chart)
    (h : PositiveOriginalChanges C H) :
    letI := (T.Nsmooth i 7).charts
    detSign (realDet N.model.derivative.toContinuousLinearMap) = O.sign k j (hitAt first second r) ∧
    HasOriginalQuotientJets N :=
  ⟨N.oriented_sign H h, N.original_normal_jets⟩

/-- The literal consumer retains both actual smooth corner models and their
original quotient jets. The old labels are compared only at the two given hits. -/
theorem original_corners_signs_literal (C : BPairCertificate B first second χd χa ud vd ua va)
    (e₀ e₁ : OriginalLevelChart T i)
    (H₀ : OriginalHitAdmission O C false e₀) (H₁ : OriginalHitAdmission O C true e₁)
    (h₀ : PositiveOriginalChanges C H₀) (h₁ : PositiveOriginalChanges C H₁)
    (label₀ : B.signs.sign k j first = O.sign k j first)
    (label₁ : B.signs.sign k j second = O.sign k j second) :
    letI := (T.Nsmooth i 7).charts
    ∃ (G₀ : ActualGerms C false) (G₁ : ActualGerms C true),
      G₀.chart = e₀ ∧ G₁.chart = e₁ ∧
      ∃ (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁),
        detSign (realDet N₀.model.derivative.toContinuousLinearMap) = O.sign k j first ∧
        detSign (realDet N₁.model.derivative.toContinuousLinearMap) = O.sign k j second ∧
        detSign (realDet N₀.model.derivative.toContinuousLinearMap) =
          -detSign (realDet N₁.model.derivative.toContinuousLinearMap) ∧
        HasOriginalQuotientJets N₀ ∧ HasOriginalQuotientJets N₁ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨G₀, he₀, ⟨N₀⟩⟩ := originalCorner_of_admission C false e₀ H₀
  obtain ⟨G₁, he₁, ⟨N₁⟩⟩ := originalCorner_of_admission C true e₁ H₁
  subst e₀
  subst e₁
  obtain ⟨hs₀, hj₀⟩ := N₀.sign_with_original_jets H₀ h₀
  obtain ⟨hs₁, hj₁⟩ := N₁.sign_with_original_jets H₁ h₁
  exact ⟨G₀, G₁, rfl, rfl, N₀, N₁, hs₀, hs₁,
    hs₀.trans ((original_pair_opposite_r2 C label₀ label₁).trans (congrArg Neg.neg hs₁.symm)),
    hj₀, hj₁⟩

end Original
end Poincare4D.H3.OriginalCorner
