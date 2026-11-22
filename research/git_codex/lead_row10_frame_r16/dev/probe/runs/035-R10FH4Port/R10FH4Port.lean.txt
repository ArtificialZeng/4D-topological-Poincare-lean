import R10FFrame
import H45Assembly

/-! H4 on the canonical R4 retained space. The original framed request, flow,
returned chart, and radius enter through the established H3 and H2R5 ports. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.H4R4

open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge
open H2R5 (BlueprintR21)
open H3 ThreadingContract FiniteBranchingPlumbingTower
open PlacementContractR3 PlacementContractR4
open H45 (TowerTube Covered returnTarget compact_in_tower)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree}

structure PlacementInput (ρ : ThreadingRequestR3 R S₀ S₁ Q) where
  geometric : GeometricTower Q 5
  source : SourcePlacementR4 geometric
  markedStage : MarkedStageChoice ρ.sourceFrame.framed
  lift : CollarLiftR4 markedStage.collar source

variable {ρ : ThreadingRequestR3 R S₀ S₁ Q}

def placementOf (I : PlacementInput ρ) :
    OpenCassonPlacement ρ.sourceFrame.framed I.source.defining.Retained :=
  (⟨I.source, I.lift⟩ : ControlledSBPlacementR4 _ I.markedStage.collar).toPlacement
    I.markedStage.raw I.markedStage.frame_agreement

def placementInputTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) : Prop :=
  Nonempty (PlacementInput ρ)

structure Threaded (ρ : ThreadingRequestR3 R S₀ S₁ Q) where
  input : PlacementInput ρ
  standard : RelativeOpenStandard (placementOf input)

def Threaded.chosen (θ : Threaded ρ) :
    ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok :=
  chosenHandleOfRelative (placementOf θ.input) θ.standard ρ.radius ρ.radius_ok

def threadingTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) : Prop := Nonempty (Threaded ρ)

def suppliedThreadingTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) : Prop :=
  ∃ I : PlacementInput ρ, Nonempty (RelativeOpenStandard (placementOf I))

def Produced (c : ReturnedChartR3 ρ) : Prop := ∃ θ : Threaded ρ, c.chosen = θ.chosen

def requestTarget (ρ : ThreadingRequestR3 R S₀ S₁ Q) (Z : Set S₀) : Prop :=
  ∃ c : ReturnedChartR3 ρ, Produced c ∧ Covered c ∧ Z ⊆ c.tube.source

theorem threading_of_supplied (h : suppliedThreadingTarget ρ) : threadingTarget ρ := by
  obtain ⟨I, ⟨s⟩⟩ := h
  exact ⟨⟨I, s⟩⟩

theorem supplied_of_threading (h : threadingTarget ρ) : suppliedThreadingTarget ρ :=
  h.elim fun θ => ⟨θ.input, ⟨θ.standard⟩⟩

theorem Threaded.chosen_open (θ : Threaded ρ) (z : OpenHandle Q) :
    θ.chosen.openChart z = ρ.sourceFrame.framed.tower.e
      ((placementOf θ.input).intoTower (θ.standard.e.symm z)) := rfl

/-- Data form for H345 consumers that keep every supplied witness. -/
structure ReturnedRequest (ρ : ThreadingRequestR3 R S₀ S₁ Q) (Z : Set S₀) where
  threaded : Threaded ρ
  towerTube : TowerTube ρ
  extra : Z ⊆ towerTube.tube.source

def ReturnedRequest.chart {Z : Set S₀} (C : ReturnedRequest ρ Z) : ReturnedChartR3 ρ :=
  ⟨C.threaded.chosen, C.towerTube.tube, C.towerTube.returned C.threaded.chosen⟩

theorem ReturnedRequest.produced {Z : Set S₀} (C : ReturnedRequest ρ Z) :
    Produced C.chart :=
  ⟨C.threaded, rfl⟩

theorem ReturnedRequest.covered {Z : Set S₀} (C : ReturnedRequest ρ Z) :
    Covered C.chart :=
  C.towerTube.covers

theorem returnedRequest_of {Z : Set S₀} (hθ : threadingTarget ρ) (hτ : returnTarget ρ Z) :
    Nonempty (ReturnedRequest ρ Z) := by
  obtain ⟨θ⟩ := hθ
  obtain ⟨τ, hZ⟩ := hτ
  exact ⟨⟨θ, τ, hZ⟩⟩

theorem requestTarget_of {Z : Set S₀} (hθ : threadingTarget ρ) (hτ : returnTarget ρ Z) :
    requestTarget ρ Z :=
  (returnedRequest_of hθ hτ).elim fun C => ⟨C.chart, C.produced, C.covered, C.extra⟩

section Families

variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
  {Pk : PackageR3 B F}

structure H4Output (Pk : PackageR3 B F) where
  H : ReturnedFamilyR3 Pk.J.toLegacy
  Hm : MinusReturned Pk.d.base
  Bproduced : ∀ i j, Produced (H.Bchosen i j)
  Xproduced : ∀ i j, Produced (H.Xchosen i j)
  Mproduced : ∀ i j, Produced (Hm.chosen i j)
  Bcovered : ∀ i j, Covered (H.Bchosen i j)
  Xcovered : ∀ i j, Covered (H.Xchosen i j)
  Mcovered : ∀ i j, Covered (Hm.chosen i j)
  Bcollar : ∀ i j, range (Pk.d.base.plus_pushed i j).collar ⊆ (H.Bchosen i j).tube.source
  Mcollar : ∀ i j, range (Pk.d.base.minus_pushed i j).collar ⊆ (Hm.chosen i j).tube.source
  Xshadow : ∀ i j, range (Pk.X.attachment i j).shadow ⊆ (H.Xchosen i j).tube.source

def H4aTarget (Pk : PackageR3 B F) : Prop :=
  (∀ i j, threadingTarget (Pk.J.Brequest i j)) ∧
  (∀ i j, threadingTarget (Pk.J.Xrequest i j)) ∧
  ∀ i j, threadingTarget (Pk.d.base.minusRequest i j)

abbrev H4bTarget (Pk : PackageR3 B F) : Prop := H45.H4bTarget Pk

def H4TargetAt (Pk : PackageR3 B F) : Prop := Nonempty (H4Output Pk)

theorem h4_assembly (ha : H4aTarget Pk) (hb : H4bTarget Pk) : H4TargetAt Pk := by
  have hB := fun i j => requestTarget_of (ha.1 i j) (hb.1 i j)
  have hX := fun i j => requestTarget_of (ha.2.1 i j) (hb.2.1 i j)
  have hM := fun i j => requestTarget_of (ha.2.2 i j) (hb.2.2 i j)
  choose cB hB0 hB1 hB2 using hB
  choose cX hX0 hX1 hX2 using hX
  choose cM hM0 hM1 hM2 using hM
  exact ⟨⟨⟨cB, cX⟩, ⟨cM⟩, hB0, hX0, hM0, hB1, hX1, hM1, hB2, hM2, hX2⟩⟩

theorem H4Output.portH4 (Ho : H4Output Pk) : H4TargetR3 Pk.J.toLegacy := ⟨Ho.H⟩

theorem H4Output.portRequest (Ho : H4Output Pk) : h4RequestTarget Pk.J :=
  h4RequestTarget_of_returns Pk.J Ho.H

theorem H4Output.minus_same_tower (Ho : H4Output Pk) (i : ℕ)
    (j : Fin (Pk.T.Bconstructed (i+1)).count) :
    range (Ho.Hm.chosen i j).returned.chart ⊆ range ((Pk.T.Bconstructed (i+1)).tower j).e ∧
    range (Ho.H.Bchosen (i+1) j).returned.chart ⊆ range ((Pk.T.Bconstructed (i+1)).tower j).e := by
  constructor
  · have h := (Ho.Hm.chosen i j).returned.in_original_tower
    rwa [Pk.d.base.minus_target i j] at h
  · have h := (Ho.H.Bchosen (i+1) j).returned.in_original_tower
    rwa [show (Pk.J.toLegacy.Brequest (i+1) j).targetFrame.framed.tower =
      (Pk.T.Bconstructed (i+1)).tower j from Pk.J.Btarget (i+1) j] at h

def H4Statement (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
    H4TargetAt Pk

theorem h4Statement_of_subtargets
    (ha : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
      H4aTarget Pk)
    (hb : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
      H4bTarget Pk) : H4Statement R :=
  fun O B F Pk => h4_assembly (ha O B F Pk) (hb O B F Pk)

end Families

section Row10

open CollarEndpoint ActualBetaDesignR4
open H1.Handle.H1F (anchoredOriginalRealization)

variable {hQ : CoreCassonTarget.NoTerminalVertices Q}

def placementInputOfLeaves (L : Leaves ρ.sourceFrame.framed hQ) : PlacementInput ρ :=
  ⟨_, L.source.source, L.markedStage, L.lift⟩

/-- Reassemble the common quotient on the very placement selected by the
adopted leaves. The whole original collar is used in both approximations. -/
def relativeStandardOfLeaves (L : Leaves ρ.sourceFrame.framed hQ) :
    RelativeOpenStandard (placementOf (placementInputOfLeaves L)) := by
  letI := L.design.metric
  let M := L.design.meeting
  let C := L.fullCollar
  have hex : Nonempty (RelativeOpenStandard L.placement) := by
    obtain ⟨X, metric, ⟨m⟩⟩ := retainedMetricModel hQ L.source
    letI := metric
    have sphereControl : betaSphereControlTargetR4 M.B :=
      ⟨L.sphere.source, L.sphere.target, L.sphere.control⟩
    have geometry : BetaInteriorGeometryR4 M.B :=
      geometry_of_support_separation_r4 M.B L.betaProper
        (L.betaSeparation.mono_left (negativeFace_subset_collar M.B))
    have hrec := betaRecognitionR4_of_sphereControl M.B M.r X m geometry sphereControl
    obtain ⟨r, hquot, _, hrel, hcollar⟩ := FullCollarBinding.beta_common M C hrec
    let input : CommonQuotientInput L.placement L.design.space :=
      { qα := FullCollarBinding.qAlpha M C
        qβ := betaOnPlacementR4 M.B L.placement (Homeomorph.refl _) r
        quotientα := M.alpha_exact.1.comp C.nu.isQuotientMap
        quotientβ := hquot
        collar_eq := hcollar
        alpha_relative := FullCollarBinding.alpha_relative M C
        beta_relative := hrel }
    exact ⟨ofCommonQuotient input⟩
  exact Classical.choice hex

theorem suppliedThreadingTarget_of_leaves (seed : OriginalRealization U)
    (ρ : ThreadingRequestR3 (anchoredOriginalRealization seed) S₀ S₁ Q)
    (L : AnchoredLeaves seed ρ hQ) : suppliedThreadingTarget ρ :=
  ⟨placementInputOfLeaves L, ⟨relativeStandardOfLeaves L⟩⟩

end Row10
end Poincare4D.R10F.H4R4
