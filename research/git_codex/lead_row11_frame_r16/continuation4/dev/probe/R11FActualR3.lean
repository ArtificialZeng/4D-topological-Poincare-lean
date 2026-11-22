import R11FStatementsR3
import R11FFrameR2
import R11FCanonicalH5

noncomputable section

namespace Poincare4D.R11F.R3

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B}

def originalTransport (Φ : ThreadingContract.LocalMorseFlow R) : TransportFlow (W U) :=
  ⟨Φ.domain,Φ.map⟩

def TransportSegment.toAlongFlow {X : Type} [TopologicalSpace X]
    {Φ : ThreadingContract.LocalMorseFlow R} {start finish : X → W U}
    (a : TransportSegment (originalTransport Φ) start finish) : AlongFlow Φ start finish :=
  ⟨a.time,a.segment,a.arrive⟩

def TransportSegment.ofAlongFlow {X : Type} [TopologicalSpace X]
    {Φ : ThreadingContract.LocalMorseFlow R} {start finish : X → W U}
    (a : AlongFlow Φ start finish) : TransportSegment (originalTransport Φ) start finish :=
  ⟨a.time,a.segment,a.arrive⟩

/-- The actual raw descending B carriers are the lower obstacles cleared by
the asymmetric Whitney endpoint. -/
def lowerObstacles {F : FlowExportR3 B} (Pk : PackageR3 B F) (i : ℕ) : Set (W U) :=
  ⋃ k, (Pk.T.withPostPass Pk.X).Bdescending i k

/-- The two wrappers keep different returned-chart evidence but have the
same endpoint, flow, and X incidence laws for the belt calculation. -/
def actualBeltWorld
    (Pk : PackageR4 B Q) (BA : Type) (XA : BA → Type)
    (bmove : BA → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (xmove : {b : BA} → XA b → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (off : ∀ b m k j,
      Disjoint (((bmove b m).map 1) '' (Pk.toR3.T.withPostPass Pk.toR3.X).Bdescending m k)
        ((Pk.toR3.T.withPostPass Pk.toR3.X).Bascending m j)) :
    BeltWorld (W U) Sphere2 where
  BAction := BA
  XAction := XA
  H i := Fin (B.core.raw.Xhandles i).two
  P i := ConnectedComponents (Pk.toR3.T.K.plus i)
  M i := ConnectedComponents (Pk.toR3.T.K.minus (i+1))
  Row i := Fin (B.core.raw.Xhandles i).three
  level := Pk.toR3.T.M2
  flow := originalTransport Q.flowExport.flow
  height := Q.flowExport.flow.height
  dir := H3.dir
  endpoint b i := (bmove b i).map 1
  rawA i c := ⟨fun s => ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val,
    continuous_subtype_val.comp ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c)).continuous⟩
  rawD i c := ⟨fun s =>
    (((B.core.raw.Bhandles (i+1)).descending ((Pk.toR3.a.ksrc (i+1)).minusIndex c)) s).val,
    continuous_subtype_val.comp
      ((B.core.raw.Bhandles (i+1)).descending ((Pk.toR3.a.ksrc (i+1)).minusIndex c)).continuous⟩
  obstacles := lowerObstacles Pk.toR3
  clearing := by
    intro b i c
    apply Set.disjoint_left.mpr
    rintro y ⟨p,hp,hy⟩ ⟨s,hs⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    let j := (Pk.toR3.a.ksrc i).plusIndex c
    have ha : y ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Bascending i j := by
      refine ⟨_,mem_range_self s,?_⟩
      exact ((Pk.toR3.a.bsys i).a_eq j s).symm.trans hs
    exact Set.disjoint_left.mp (off b i k j) ⟨p,hk,hy⟩ ha
  honestCarrier i j := Subtype.val '' (Pk.toR3.T.Xsystem i).ascendingCarrier (Sum.inl j)
  movedA b := H45.movedA Pk.toR3 (bmove b)
  movedD x := H45.movedD Pk.toR3 (xmove x)
  matching i k := Pk.toR3.N.matching i k
  transverse i A D p := Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.toR3.T.M2 i) A D p)

def selectedR3World (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk) : BeltWorld (W U) Sphere2 :=
  actualBeltWorld Pk (BSideR4 Pk.toR3 Ho) (fun b => XSide Pk.toR3 Ho b.Bmove)
    (fun b => b.Bmove) (fun x => x.Xmove) (fun b => b.offB)

abbrev ActualH5OutputR3 (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk) :=
  H5OutputR3 (selectedR3World Pk Ho)

theorem actual_h5TargetAt_of_leaves_R3 (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)
    (disks : SelectedDisks Pk Ho) (moves : CompatibleExtensions Pk Ho disks)
    (L : BeltWindowsR3 (selectedR3World Pk Ho) moves.b.side)
    (emb : ∀ i a, IsEmbedding (L.belts.belt i a))
    (pair : FinalPairingR3 (selectedR3World Pk Ho) moves.x.side L.belts) :
    Nonempty (ActualH5OutputR3 Pk Ho) :=
  h5TargetAt_of_leaves_R3 moves.x.side L emb pair

end Poincare4D.R11F.R3
