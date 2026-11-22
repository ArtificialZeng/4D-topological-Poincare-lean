import H345PhaseR2
import R11FActualR3
import R11FFramedCanonicalR3

/-! Exact belt-world specialization to a selected PackageR3. The motion,
raw B obstacles and flow are the same reads as in Row 11 R3. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R4
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge
open H3 H45 H456 Poincare4D.R11F.R3
open Poincare4D.H345.R2 (H4Read)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

def beltWorldOfPackage
    {F : FlowExportR3 B} (Pk : PackageR3 B F) (BA : Type) (XA : BA → Type)
    (bmove : BA → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (xmove : {b : BA} → XA b → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (off : ∀ b m k j,
      Disjoint (((bmove b m).map 1) '' (Pk.T.withPostPass Pk.X).Bdescending m k)
        ((Pk.T.withPostPass Pk.X).Bascending m j)) :
    BeltWorld (W U) Sphere2 where
  BAction := BA
  XAction := XA
  H i := Fin (B.core.raw.Xhandles i).two
  P i := ConnectedComponents (Pk.T.K.plus i)
  M i := ConnectedComponents (Pk.T.K.minus (i+1))
  Row i := Fin (B.core.raw.Xhandles i).three
  level := Pk.T.M2
  flow := originalTransport F.flow
  height := F.flow.height
  dir := H3.dir
  endpoint b i := (bmove b i).map 1
  rawA i c := ⟨fun s => ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val,
    continuous_subtype_val.comp ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c)).continuous⟩
  rawD i c := ⟨fun s =>
    (((B.core.raw.Bhandles (i+1)).descending ((Pk.a.ksrc (i+1)).minusIndex c)) s).val,
    continuous_subtype_val.comp
      ((B.core.raw.Bhandles (i+1)).descending ((Pk.a.ksrc (i+1)).minusIndex c)).continuous⟩
  obstacles := lowerObstacles Pk
  clearing := by
    intro b i c
    apply Set.disjoint_left.mpr
    rintro y ⟨p,hp,hy⟩ ⟨s,hs⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    let j := (Pk.a.ksrc i).plusIndex c
    have ha : y ∈ (Pk.T.withPostPass Pk.X).Bascending i j := by
      refine ⟨_,mem_range_self s,?_⟩
      exact ((Pk.a.bsys i).a_eq j s).symm.trans hs
    exact Set.disjoint_left.mp (off b i k j) ⟨p,hk,hy⟩ ha
  honestCarrier i j := Subtype.val '' (Pk.T.Xsystem i).ascendingCarrier (Sum.inl j)
  movedA b := H45.movedA Pk (bmove b)
  movedD x := H45.movedD Pk (xmove x)
  matching i k := Pk.N.matching i k
  transverse i A D p := Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i) A D p)

variable {F : FlowExportR3 B} {Pk : PackageR3 B F} {H : H4Read Pk}

def beltWorld (Pk : PackageR3 B F) (H : H4Read Pk) : BeltWorld (W U) Sphere2 :=
  beltWorldOfPackage Pk (R2.BSide Pk H) (fun b => R2.XSide Pk H b.Bmove)
    (fun b => b.Bmove) (fun x => x.Xmove) (fun b => b.offB)

/-- The selected R5 package has exactly the R11 R3 belt reads. The proof
of cellular IDENT plays no role in any belt-world field. -/
theorem beltWorldOfPackage_agrees {Q : JointExportR4 B} (p : PackageR4 B Q)
    (BA : Type) (XA : BA → Type)
    (bmove : BA → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (xmove : {b : BA} → XA b → ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (off : ∀ b m k j,
      Disjoint (((bmove b m).map 1) '' (p.toR3.T.withPostPass p.toR3.X).Bdescending m k)
        ((p.toR3.T.withPostPass p.toR3.X).Bascending m j)) :
    beltWorldOfPackage p.toR3 BA XA bmove xmove off = actualBeltWorld p BA XA bmove xmove off := rfl

abbrev H5Read (Pk : PackageR3 B F) (H : H4Read Pk) := H5OutputR3 (beltWorld Pk H)

structure H5Leaves (Pk : PackageR3 B F) (H : H4Read Pk) where
  b : R2.BSide Pk H
  x : R2.XSide Pk H b.Bmove
  windows : BeltWindowsR3 (beltWorld Pk H) b
  embedding : ∀ i a, IsEmbedding (windows.belts.belt i a)
  finalPairing : FinalPairingR3 (beltWorld Pk H) x windows.belts

def H5Leaves.read (h : H5Leaves Pk H) : H5Read Pk H :=
  H5OutputR3.ofWindows h.x h.windows h.embedding h.finalPairing

theorem h5TargetAt_of_leaves_R4 (h : H5Leaves Pk H) : Nonempty (H5Read Pk H) :=
  h5TargetAt_of_leaves_R3 h.x h.windows h.embedding h.finalPairing

def H5Read.Bformula (I : H5Read Pk H) (i) (j : Fin (Pk.T.Bconstructed i).count) :
    C(unitInterval × (H.plus i j).Coordinates, W U) :=
  ⟨fun z => (I.b.Bmove i).map z.1 ((H.plus i j).point z.2),
    (I.b.Bmove i).joint.comp (continuous_fst.prodMk
      ((H.plus i j).point.continuous.comp continuous_snd))⟩

structure WhitneyFormulaLeaf (I : H5Read Pk H) : Prop where
  Bcoordinate : ∀ i j t z,
    (I.b.Bmove i).map t ((H.plus i j).point z) = H5Read.Bformula I i j (t,z)
  Xcoordinate : ∀ i j t z,
    (I.x.Xmove i).map t ((H.x i j).point z) = I.x.formula i j (t,z)

theorem whitneyFormula_of_h5 (I : H5Read Pk H) : WhitneyFormulaLeaf I :=
  ⟨fun _ _ _ _ => rfl, I.x.action⟩

end Poincare4D.H345.R4
