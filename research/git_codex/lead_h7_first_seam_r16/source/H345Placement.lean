import H456H4H5
import R10FH4Port

/-! H4 retains the witnesses from the lead-adopted Row 10 R4 request port.
The existing H3 requests and H2R5 return records are the indices. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5Port H2R5PortBridge
open H3 ThreadingContract FiniteBranchingPlumbingTower PlacementContractR4

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree}

def Source51Leaf (G : PlacementContractR3.GeometricTower Q 5) : Prop :=
  Nonempty (SourcePlacementR4 G)

theorem source51Leaf_of_frozen (h : sourceTheorem51TargetR4)
    (G : PlacementContractR3.GeometricTower Q 5) : Source51Leaf G := h Q G

variable {ρ : ThreadingRequestR3 R S₀ S₁ Q}

def RelativeRecognitionLeaf (C : R10F.H4R4.PlacementInput ρ) : Prop :=
  Nonempty (RelativeOpenStandard (R10F.H4R4.placementOf C))

/-- A Row 10 result on this precise framed request supplies this port. Its
placement and relative standard are preserved, including the original cut. -/
theorem threadingLeaf_of_row10Target (hQ : CoreCassonTarget.NoTerminalVertices Q)
    (h : R10F.row10Target ρ.sourceFrame.framed hQ) :
    R10F.H4R4.threadingTarget ρ := by
  obtain ⟨S, A, L, ⟨standard⟩⟩ := h
  exact ⟨⟨⟨_, S.source, A, L⟩, standard⟩⟩

theorem threadingLeaf_of_row10Leaves {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : R10F.Leaves ρ.sourceFrame.framed hQ) : R10F.H4R4.threadingTarget ρ :=
  threadingLeaf_of_row10Target hQ (R10F.row10Target_of_leaves L)

section Families
variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}

/-- Keep the selected witnesses, not just the propositional Produced fields. -/
structure H4ReadR4 (Pk : PackageR3 B F) where
  plus : ∀ i j, R10F.H4R4.ReturnedRequest (Pk.J.Brequest i j) (range (Pk.d.base.plus_pushed i j).collar)
  x : ∀ i j, R10F.H4R4.ReturnedRequest (Pk.J.Xrequest i j) (range (Pk.X.attachment i j).shadow)
  minus : ∀ i j, R10F.H4R4.ReturnedRequest (Pk.d.base.minusRequest i j)
    (range (Pk.d.base.minus_pushed i j).collar)

def H4LeafR4 (Pk : PackageR3 B F) : Prop := Nonempty (H4ReadR4 Pk)

def H4ReadR4.returns {Pk : PackageR3 B F} (H : H4ReadR4 Pk) :
    H2R5Port.ReturnedFamilyR3 Pk.J.toLegacy :=
  ⟨fun i j => (H.plus i j).chart, fun i j => (H.x i j).chart⟩

def H4ReadR4.minusReturns {Pk : PackageR3 B F} (H : H4ReadR4 Pk) :
    MinusReturned Pk.d.base :=
  ⟨fun i j => (H.minus i j).chart⟩

theorem h4Read_of_subtargets {Pk : PackageR3 B F}
    (ha : R10F.H4R4.H4aTarget Pk) (hb : R10F.H4R4.H4bTarget Pk) : H4LeafR4 Pk := by
  classical
  exact ⟨⟨fun i j => (R10F.H4R4.returnedRequest_of (ha.1 i j) (hb.1 i j)).some,
    fun i j => (R10F.H4R4.returnedRequest_of (ha.2.1 i j) (hb.2.1 i j)).some,
    fun i j => (R10F.H4R4.returnedRequest_of (ha.2.2 i j) (hb.2.2 i j)).some⟩⟩

end Families
end Poincare4D.H345
