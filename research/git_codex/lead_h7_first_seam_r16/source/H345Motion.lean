import H345Placement
import H456H6

/-! H5 data and the exact coordinate formula and whole-motion laws read by H6. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H345

open H2R5 (BlueprintCore BlueprintR21)
open H3 H45 H456 Section10Skeleton H2R5Port H2R5PortBridge
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

structure XSideR4 (Pk : PackageR3 B F) (H : H4ReadR4 Pk)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) where
  Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  formula : ∀ i j, C(unitInterval × ThreadingContract.CompactHandle
    ((Pk.X.XT i).tree j) (Pk.J.Xrequest i j).radius, W U)
  start : ∀ i j z, formula i j (0,z) = ((H.returns.Xchosen i j).returned.chart z).val
  action : ∀ i j t z,
    (Xmove i).map t ((H.returns.Xchosen i j).returned.chart z).val = formula i j (t,z)
  support : ∀ i, (Xmove i).support ⊆ ⋃ j, (H.returns.Xchosen i j).tube.box.target
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.M2smooth i) →
    (Xmove i).map t x = x
  level : ∀ i t, (Xmove i).map t '' (Pk.T.M2 i) = Pk.T.M2 i
  local_supports : LocallyFinite (fun i => (Bmove i).support ∪ (Xmove i).support)
  delta : ∀ i k a,
    (Pk.N.matching i k = a → ∃ p, movedD Pk Xmove i k ∩ movedA Pk Bmove i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
        (movedA Pk Bmove i a) (movedD Pk Xmove i k) p)) ∧
    (Pk.N.matching i k ≠ a → Disjoint (movedD Pk Xmove i k) (movedA Pk Bmove i a))

/-- H5 uses the returned charts and the same tower from the R4 H4 output. -/
structure H5ReadR4 (Pk : PackageR3 B F) (H : H4ReadR4 Pk) where
  b : OneMoveActionR4 F.flow Pk.d H.returns H.minusReturns
  whitneyBoundary : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
    (b.whitney m).map t x = x
  x : XSideR4 Pk H b.Bmove
  belts : FinalBeltDataR4 F.flow Pk.a b.Bmove b.whitney
  belt_embedding : ∀ i α, IsEmbedding (belts.belt i α)
  belt_level : ∀ i α, range (belts.belt i α) ⊆ Pk.T.M2 i
  final_pairing : FinalPairingR4 Pk.X b.Bmove b.whitney x.Xmove belts

variable {Pk : PackageR3 B F} {H : H4ReadR4 Pk}

def H5ReadR4.motion (I : H5ReadR4 Pk H) : PrescribedMotionR3 H.returns where
  Bformula := fun i j => motionOf (I.b.Bmove i) (H.returns.Bchosen i j).returned.chart
  Xformula := I.x.formula
  Bstart := fun i _ _ => (I.b.Bmove i).initial _
  Xstart := I.x.start

/-- The Whitney formula on the actual returned charts. The coordinate charts in
the halves of the B move are also tied to those returns by OneMoveActionR4. -/
structure WhitneyFormulaLeaf (I : H5ReadR4 Pk H) : Prop where
  Bcoordinate : ∀ i j t z,
    (I.b.Bmove i).map t ((H.returns.Bchosen i j).returned.chart z).val = I.motion.Bformula i j (t,z)
  Xcoordinate : ∀ i j t z,
    (I.x.Xmove i).map t ((H.returns.Xchosen i j).returned.chart z).val = I.motion.Xformula i j (t,z)

theorem whitneyFormula_of_read (I : H5ReadR4 Pk H) : WhitneyFormulaLeaf I :=
  ⟨fun _ _ _ _ => rfl, I.x.action⟩

/-- The exact three conditions of H456 on the whole concatenated motion. -/
structure LiveWholeMotionLeaf (I : H5ReadR4 Pk H) : Prop where
  support : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (H.returns.Bchosen i j).tube.box.target
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x
  level : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7

def H5LiveLeaf (H : H4ReadR4 Pk) : Prop :=
  ∃ I : H5ReadR4 Pk H, LiveWholeMotionLeaf I

def H5ReadR4.toPortComplex (I : H5ReadR4 Pk H) (h : LiveWholeMotionLeaf I)
    (hw : WhitneyFormulaLeaf I) : WhitneyActionR3 (Pk.N.toLegacy Pk.X) H.returns I.motion where
  Bmove := I.b.Bmove
  Xmove := I.x.Xmove
  Bsupport := h.support
  Xsupport := I.x.support
  local_supports := I.x.local_supports
  Bboundary := h.boundary
  Xboundary := I.x.boundary
  Blevel := h.level
  Xlevel := I.x.level
  Bcoordinate_action := hw.Bcoordinate
  Xcoordinate_action := hw.Xcoordinate
  offB := I.b.offB
  delta := fun i k a => by
    cases a with
    | inl a => exact I.x.delta i k (Sum.inl a)
    | inr a => cases a with
      | inl a => exact I.x.delta i k (Sum.inr (Sum.inl a))
      | inr a => exact I.x.delta i k (Sum.inr (Sum.inr a))

def H5ReadR4.toPortR4 (I : H5ReadR4 Pk H) (h : LiveWholeMotionLeaf I)
    (G : CellularExportR4 B.core) : PortH6.ActionR4 (I.toPortComplex h (whitneyFormula_of_read I)) where
  flow := F.flow
  h3a := Pk.a
  whitney := I.b.whitney
  belts := I.belts
  belt_embedding := I.belt_embedding
  belt_level := I.belt_level
  final_pairing := I.final_pairing
  cellular := G

theorem wholeMotion_fixed_outside (I : H5ReadR4 Pk H) (h : LiveWholeMotionLeaf I)
    (i : ℕ) (t : unitInterval) (x : W U)
    (hx : x ∉ ⋃ j, (H.returns.Bchosen i j).tube.box.target) :
    (I.b.Bmove i).map t x = x :=
  (I.b.Bmove i).fixed_outside t x (fun hm => hx (h.support i hm))

end Poincare4D.H345
