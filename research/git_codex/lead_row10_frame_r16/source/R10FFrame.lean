import R10FLeaves
import R10FCapped
import ActualAlphaRecognition
import CollarEndpoint

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower ThreadingContract
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open CollarEndpoint

/-- A metrized source for the localization lemma, with the actual topology.
Use the finite model of the ambient corrected stage on which the selected source is embedded. -/
theorem retainedMetricModel {Q : LevelTree} (hQ : CoreCassonTarget.NoTerminalVertices Q)
    (S : SourceChoice Q hQ) :
    ∃ (X : Type) (metric : MetricSpace X),
      letI := metric
      Nonempty (X ≃ₜ S.source.defining.Retained) := by
  let j := (ActualStableStage.definingData Q hQ).finiteModel 5
  have hj : IsEmbedding (j ∘ S.source.intoTower) :=
    j.isEmbedding.comp S.source.embedding
  exact ⟨_, inferInstance, ⟨(hj.homeomorphImage S.source.defining.positiveFrontierᶜ).symm⟩⟩

/-- The marked β collar covers every point of the actual negative face. -/
theorem negativeFace_subset_collar {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) : B.negativeFace ⊆ range B.collar := by
  intro x hx
  obtain ⟨a, ha⟩ := hx
  let u : OpenCollar T B.cut := ⟨CoreCassonTarget.standardAttachingMap T a, by
    change B.cut < ‖a.1.val‖
    rw [mem_sphere_zero_iff_norm.mp a.1.property]
    exact B.cut_lt⟩
  exact ⟨u, Subtype.ext ((B.collar_root a u rfl).trans ha)⟩

section Common

variable {N : Type} [TopologicalSpace N] {Q T : LevelTree}
  {F : FramedTower N Q} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) {P : OpenCassonPlacement F D.Retained}

def FullCollarBinding.qAlpha (C : FullCollarBinding M P) : C(OpenHandle Q, Y) :=
  M.qA.comp ⟨C.nu, C.nu.continuous⟩

theorem FullCollarBinding.collar_commutes (C : FullCollarBinding M P)
    (u : OpenCollar Q F.cut) :
    C.qAlpha M u.val = realizedBetaMapR4 M.B M.r (P.collar u) := by
  change M.qA (C.nu u.val) = M.r (M.B.q (P.collar u))
  rw [C.collar_model, ← M.collar_lift, M.representative, M.f_rep, C.collar_coordinates]

/-- The accepted β-to-common consumer with the base-radius change permitted
inside the collar. Its proof uses the same pointwise equations. -/
theorem FullCollarBinding.beta_common (C : FullCollarBinding M P)
    (h : M.recognitionTarget) :
    actualBetaToCommonQuotientTargetR4 M.B P (Homeomorph.refl _) (C.qAlpha M) := by
  refine ⟨M.r, (M.r.isQuotientMap.comp M.B.quotient_q).comp
    (Homeomorph.refl _).isQuotientMap, h.1, ?_, C.collar_commutes M⟩
  intro η hη hpos
  obtain ⟨b, hclose, hfix⟩ := h.2 η hη hpos
  refine ⟨b, hclose, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hfix (P.collar u) ⟨C.delta u, (C.collar_model u).symm⟩

theorem FullCollarBinding.alpha_relative (C : FullCollarBinding M P) :
    RelativeMajorantApproximation (C.qAlpha M)
      (range (Subtype.val : OpenCollar Q F.cut → OpenHandle Q)) := by
  have h := (ActualAlphaDesign.actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid
    M.θ M.admissible).2.2 M.qA M.alpha_exact
  intro η hη hpos
  obtain ⟨a, hclose, hfix⟩ := h.2.1 (η ∘ C.nu.symm)
    (hη.comp C.nu.symm.continuous) (fun z => hpos (C.nu.symm z))
  refine ⟨C.nu.trans a, fun x => ?_, ?_⟩
  · simpa [FullCollarBinding.qAlpha] using hclose (C.nu x)
  · rintro _ ⟨u, rfl⟩
    apply hfix
    change C.nu u.val ∈ IdealHandleModel.protectedCollar
    rw [← C.collar_coordinates]
    exact M.collar_protected (C.delta u)

end Common

/-- From the named geometric leaves to row 10, for the same retained pair,
the same framed tower and the entire prescribed collar. -/
theorem row10Target_of_leaves {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : Leaves F hQ) : row10Target F hQ := by
  letI := L.design.metric
  let M := L.design.meeting
  let C := L.fullCollar
  obtain ⟨X, metric, ⟨m⟩⟩ := retainedMetricModel hQ L.source
  letI := metric
  have sphereControl : betaSphereControlTargetR4 M.B :=
    ⟨L.sphere.source, L.sphere.target, L.sphere.control⟩
  have geometry : BetaInteriorGeometryR4 M.B :=
    geometry_of_support_separation_r4 M.B L.betaProper
      (L.betaSeparation.mono_left (negativeFace_subset_collar M.B))
  have hrec : M.recognitionTarget :=
    betaRecognitionR4_of_sphereControl M.B M.r X m geometry sphereControl
  obtain ⟨r, hquot, _, hrel, hcollar⟩ := FullCollarBinding.beta_common M C hrec
  have input : CommonQuotientInput L.placement L.design.space :=
    { qα := FullCollarBinding.qAlpha M C
      qβ := betaOnPlacementR4 M.B L.placement (Homeomorph.refl _) r
      quotientα := M.alpha_exact.1.comp C.nu.isQuotientMap
      quotientβ := hquot
      collar_eq := hcollar
      alpha_relative := FullCollarBinding.alpha_relative M C
      beta_relative := hrel }
  exact ⟨L.source, L.markedStage, L.lift, ⟨ofCommonQuotient input⟩⟩

section H4Consumer

open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open H1.Handle.H1F (anchoredOriginalRealization)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X}

theorem chosenHandle_of_anchoredRow10Target {Q : LevelTree} {S₀ S₁ : Set (W U)}
    (R : OriginalRealization U)
    (ρ : ThreadingRequestR3 (anchoredOriginalRealization R) S₀ S₁ Q)
    (hQ : CoreCassonTarget.NoTerminalVertices Q)
    (h : anchoredRow10Target R ρ hQ) :
    Nonempty (ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok) := by
  obtain ⟨_, _, _, ⟨s⟩⟩ := h
  exact ⟨chosenHandleOfRelative _ s ρ.radius ρ.radius_ok⟩

end H4Consumer

end Poincare4D.R10F
