import H3AssemblyR4
import H45Assembly
import ThreadingTransport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H456
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3 Poincare4D.H45
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}


section H4
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B}
abbrev H4OutputR4 (Pk : PackageR4 B Q) := H4Output Pk.toR3
theorem h4_portR4 (Pk : PackageR4 B Q) :
    H4TargetAt Pk.toR3 ↔ Nonempty (H4OutputR4 Pk) := Iff.rfl
def h4_requests_returnsR4 {Pk : PackageR4 B Q} (Ho : H4OutputR4 Pk) :
    ReturnedFamilyR3 Pk.toR3.J.toLegacy × MinusReturned Pk.toR3.d.base := ⟨Ho.H, Ho.Hm⟩
theorem h4_assemblyR4 (Pk : PackageR4 B Q)
    (ha : H4aTarget Pk.toR3) (hb : H4bTarget Pk.toR3) : Nonempty (H4OutputR4 Pk) :=
  H45.h4_assembly ha hb
end H4
section H5
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {Ho : H4Output Pk}
/-- OneMoveActionR4 plus the unchanged explicit Whitney boundary condition. -/
structure BSideR4 (Pk : PackageR3 B F) (Ho : H4Output Pk) extends
    OneMoveActionR4 F.flow Pk.d Ho.H Ho.Hm where
  boundary : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
    (whitney m).map t x = x

def BSideR4.ofOneMove (act : OneMoveActionR4 F.flow Pk.d Ho.H Ho.Hm)
    (hb : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
      (act.whitney m).map t x = x) : BSideR4 Pk Ho := ⟨act, hb⟩
def BSideR4.toOneMove (b : BSideR4 Pk Ho) : OneMoveActionR4 F.flow Pk.d Ho.H Ho.Hm :=
  b.toOneMoveActionR4
def BSideR4.asOneMove (b : BSideR4 Pk Ho) : OneMoveActionR4 F.flow Pk.d Ho.H Ho.Hm :=
  b.toOneMove

/-- Final geometry remains OPEN H5 data; the complex delta stays in x.delta. -/
structure H5OutputR4 (Pk : PackageR3 B F) (Ho : H4Output Pk) where
  b : BSideR4 Pk Ho
  x : XSide Pk Ho b.Bmove
  belts : FinalBeltDataR4 F.flow Pk.a b.Bmove b.whitney
  belt_embedding : ∀ i α, Topology.IsEmbedding (belts.belt i α)
  belt_level : ∀ i α, range (belts.belt i α) ⊆ Pk.T.M2 i
  final_pairing : FinalPairingR4 Pk.X b.Bmove b.whitney x.Xmove belts

def H5TargetAtR4 (Pk : PackageR3 B F) (Ho : H4Output Pk) : Prop := Nonempty (H5OutputR4 Pk Ho)
theorem h5_assemblyR4 (b : BSideR4 Pk Ho) (x : XSide Pk Ho b.Bmove)
    (L : FinalBeltDataR4 F.flow Pk.a b.Bmove b.whitney)
    (he : ∀ i α, Topology.IsEmbedding (L.belt i α))
    (hl : ∀ i α, range (L.belt i α) ⊆ Pk.T.M2 i)
    (hp : FinalPairingR4 Pk.X b.Bmove b.whitney x.Xmove L) : H5TargetAtR4 Pk Ho :=
  ⟨⟨b, x, L, he, hl, hp⟩⟩
def H5OutputR4.finalAscending (I : H5OutputR4 Pk Ho) (i : ℕ) (α : AIndex Pk.T i) :
    Set (W U) := range (I.belts.belt i α)
def H5OutputR4.movedTrace {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5OutputR4 Pk Ho) (i : ℕ)
    (k : Fin (B.core.raw.Bhandles i).three) : Set (W U) :=
  (I.b.Bmove i).map 1 '' B.core.BhandleTrace i k
def H5OutputR4.removed {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5OutputR4 Pk Ho) (i : ℕ) :
    Set (W U) := ⋃ k, I.movedTrace i k
def H5OutputR4.added {Pk : PackageR3 B F} {Ho : H4Output Pk} (I : H5OutputR4 Pk Ho) (i : ℕ) :
    Set (W U) := ⋃ k, I.movedTrace (i+1) k

def H5OutputR4.motion (I : H5OutputR4 Pk Ho) : PrescribedMotionR3 Ho.H where
  Bformula := fun i j => motionOf (I.b.Bmove i) (Ho.H.Bchosen i j).returned.chart
  Xformula := I.x.formula
  Bstart := fun i _ _ => (I.b.Bmove i).initial _
  Xstart := I.x.start

/-- CONDITIONAL REDUCTION to the UNEDITED port record `WhitneyActionR3`, under the three
conditions the port imposes on the whole concatenated motion: support in the `K⁺` tubes
only, and boundary and level for all times (hence for the Casson half). -/
def H5OutputR4.toPortComplex (I : H5OutputR4 Pk Ho)
    (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
    (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
      (I.b.Bmove i).map t x = x)
    (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7) :
    WhitneyActionR3 (Pk.N.toLegacy Pk.X) Ho.H I.motion where
  Bmove := I.b.Bmove
  Xmove := I.x.Xmove
  Bsupport := hs
  Xsupport := I.x.support
  local_supports := I.x.local_supports
  Bboundary := hb
  Xboundary := I.x.boundary
  Blevel := hl
  Xlevel := I.x.level
  Bcoordinate_action := fun _ _ _ _ => rfl
  Xcoordinate_action := I.x.action
  offB := I.b.offB
  delta := fun i k a => by
    cases a with
    | inl a => exact I.x.delta i k (Sum.inl a)
    | inr a => cases a with
      | inl a => exact I.x.delta i k (Sum.inr (Sum.inl a))
      | inr a => exact I.x.delta i k (Sum.inr (Sum.inr a))

section Port
variable (I : H5OutputR4 Pk Ho)
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)

/-- H6 reads the SAME sets from the port action as from the H5 output. -/
theorem toPortComplex_movedDescending (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) :
    H2R5PortH6.movedDescending (I.toPortComplex hs hb hl) i k = movedD Pk I.x.Xmove i k := rfl

theorem toPort_complexAscending (i : ℕ) (a : AIndex Pk.T i) :
    H2R5PortH6.movedAscending (I.toPortComplex hs hb hl) i a = movedA Pk I.b.Bmove i a := by
  cases a with
  | inl a => rfl
  | inr a => cases a <;> rfl

theorem toPortComplex_removed (i : ℕ) : (I.toPortComplex hs hb hl).removed i = I.removed i := rfl
theorem toPortComplex_added (i : ℕ) : (I.toPortComplex hs hb hl).added i = I.added i := rfl

/-- CONDITIONAL REDUCTION to the skeleton port's `H5TargetR3` (its `whitney_formula`
relation is an abstract field of `RemainingGeometryR3`, hence a hypothesis). -/
theorem H5OutputR4.portH5R4 (I : H5OutputR4 Pk Ho)
    (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
    (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
      (I.b.Bmove i).map t x = x)
    (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)
    (D : RemainingGeometryR3 R)
    (hw : D.whitney_formula O.ends B.core (Pk.T.withPostPass Pk.X) Pk.J.toLegacy Ho.H I.motion) :
    H5TargetR3 R D (Pk.N.toLegacy Pk.X) Ho.H :=
  ⟨I.motion, hw, ⟨I.toPortComplex hs hb hl⟩⟩

end Port
theorem H5OutputR4.final_delta (I : H5OutputR4 Pk Ho) (i : ℕ)
    (k : Fin (B.core.raw.Xhandles i).three) (α : AIndex Pk.T i) :
    (Pk.N.matching i k = α → ∃ p,
      movedD Pk I.x.Xmove i k ∩ I.finalAscending i α = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
        (I.finalAscending i α) (movedD Pk I.x.Xmove i k) p)) ∧
    (Pk.N.matching i k ≠ α → Disjoint (movedD Pk I.x.Xmove i k) (I.finalAscending i α)) := by
  constructor
  · intro hm
    obtain ⟨p, he, _⟩ := (I.x.delta i k α).1 hm
    refine ⟨p, ?_⟩
    rcases α with α | (α | α) <;>
      exact final_deltaR4 I.b.Bmove I.b.whitney I.x.Xmove I.belts I.final_pairing i k _ p hm he
  · intro hm
    rw [Set.disjoint_iff_inter_eq_empty]
    have hd := (I.x.delta i k α).2 hm
    rw [Set.disjoint_iff_inter_eq_empty] at hd
    rcases α with α | (α | α) <;>
      exact (I.final_pairing i k _).1.trans hd
end H5
section Statements
/-- Quantified R4 migration; existence remains OPEN. -/
def H4StatementR4 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (Q : JointExportR4 B) (Pk : PackageR4 B Q),
    Nonempty (H4OutputR4 Pk)
def H5StatementR4 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (Q : JointExportR4 B) (Pk : PackageR4 B Q)
    (Ho : H4OutputR4 Pk), H5TargetAtR4 Pk.toR3 Ho
def H45StatementR4 (R : OriginalRealization U) : Prop :=
  ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (Q : JointExportR4 B) (Pk : PackageR4 B Q),
    ∃ Ho : H4OutputR4 Pk, H5TargetAtR4 Pk.toR3 Ho
end Statements
end Poincare4D.H456
