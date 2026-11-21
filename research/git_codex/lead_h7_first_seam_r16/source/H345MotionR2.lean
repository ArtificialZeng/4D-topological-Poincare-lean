import H345PlacementR2
import R11FLeavesR2

/-! H5 data and the exact coordinate formula and whole-motion laws read by H6. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H345.R2

open H2R5 (BlueprintCore BlueprintR21)
open H3 H45 H456 Section10Skeleton H2R5Port H2R5PortBridge
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

structure XSide (Pk : PackageR3 B F) (H : H4Read Pk)
    (Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) where
  Xmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  formula : ∀ i j, C(unitInterval × (H.x i j).Coordinates, W U)
  start : ∀ i j z, formula i j (0,z) = (H.x i j).point z
  action : ∀ i j t z,
    (Xmove i).map t ((H.x i j).point z) = formula i j (t,z)
  support : ∀ i, (Xmove i).support ⊆ ⋃ j, (H.x i j).track
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.M2smooth i) →
    (Xmove i).map t x = x
  level : ∀ i t, (Xmove i).map t '' (Pk.T.M2 i) = Pk.T.M2 i
  local_supports : LocallyFinite (fun i => (Bmove i).support ∪ (Xmove i).support)
  delta : ∀ i k a,
    (Pk.N.matching i k = a → ∃ p, movedD Pk Xmove i k ∩ movedA Pk Bmove i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
        (movedA Pk Bmove i a) (movedD Pk Xmove i k) p)) ∧
    (Pk.N.matching i k ≠ a → Disjoint (movedD Pk Xmove i k) (movedA Pk Bmove i a))

/-- BsupportR2 with the plus and minus tubes read from the corrected returns. -/
def Bsupport (Pk : PackageR3 B F) (H : H4Read Pk)
    (move : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U) : Prop :=
  (move 0).support ⊆ (⋃ j, (H.plus 0 j).track) ∪ (Pk.a.bsys 0).casson.support ∧
  ∀ i, (move (i+1)).support ⊆ (⋃ j, (H.plus (i+1) j).track) ∪
    (⋃ j, (H.minus i j).track) ∪ (Pk.a.bsys (i+1)).casson.support

/-- OneMoveActionR4 at the corrected H4 returns, with the Whitney phase laws
on the final B level. The two phase equations refer to the very same move. -/
structure BSide (Pk : PackageR3 B F) (H : H4Read Pk) where
  Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  whitney : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  half_casson : ∀ m (t : unitInterval) x,
    (Bmove m).map (firstHalf t) x = (Pk.a.bsys m).casson.map t x
  half_whitney : ∀ m (t : unitInterval) x,
    (Bmove m).map (secondHalf t) x = (whitney m).map t ((Pk.a.bsys m).casson.map 1 x)
  formula0 : ∀ j, C(unitInterval × (H.plus 0 j).Coordinates, W U)
  formula : ∀ i j, C(unitInterval × (H.minus i j).Coordinates, W U)
  start0 : ∀ j z, formula0 j (0,z) = (H.plus 0 j).point z
  start : ∀ i j z, formula i j (0,z) = (H.minus i j).point z
  action0 : ∀ j t z, (whitney 0).map t ((H.plus 0 j).point z) = formula0 j (t,z)
  action : ∀ i j t z, (whitney (i+1)).map t ((H.minus i j).point z) = formula i j (t,z)
  support : Bsupport Pk H Bmove
  level : ∀ m t, (whitney m).map t '' (Pk.T.N m 7) = Pk.T.N m 7
  boundary : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
    (whitney m).map t x = x
  offB : ∀ m k j, Disjoint ((Bmove m).map 1 '' (Pk.T.withPostPass Pk.X).Bdescending m k)
    ((Pk.T.withPostPass Pk.X).Bascending m j)

variable {Pk : PackageR3 B F} {H : H4Read Pk}

/-- R11F.R2.BeltData on the same corrected returned charts. -/
structure BeltData (b : BSide Pk H) where
  belt : ∀ i, AIndex Pk.T i → C(Sphere2,W U)
  honest : ∀ i j, range (belt i (Sum.inl j)) =
    Subtype.val '' (Pk.T.Xsystem i).ascendingCarrier (Sum.inl j)
  plus : ∀ i c, AlongFlow F.flow
    (fun s : Sphere2 => ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val)
    (belt i (Sum.inr (Sum.inl c)))
  minus : ∀ i c, AlongFlow F.flow
    (fun s : Sphere2 => (b.Bmove (i+1)).map 1
      (((B.core.raw.Bhandles (i+1)).descending ((Pk.a.ksrc (i+1)).minusIndex c)) s).val)
    (belt i (Sum.inr (Sum.inr c)))

def FinalPairing {b : BSide Pk H} (x : XSide Pk H b.Bmove) (L : BeltData b) : Prop :=
  ∀ i k a,
    let D := movedD Pk x.Xmove i k
    let A := movedA Pk b.Bmove i a
    D ∩ range (L.belt i a) = D ∩ A ∧
      (Pk.N.matching i k = a → ∀ p, D ∩ A = {p} →
        Nonempty (Section10SkeletonR2.StandardTransversePointR2
          (Pk.T.M2 i) (range (L.belt i a)) D p))

def FinalBeltsLeaf (b : BSide Pk H) (x : XSide Pk H b.Bmove) : Prop :=
  ∃ belts : BeltData b, (∀ i a, IsEmbedding (belts.belt i a)) ∧
    (∀ i a, range (belts.belt i a) ⊆ Pk.T.M2 i) ∧ FinalPairing x belts

structure H5Read (Pk : PackageR3 B F) (H : H4Read Pk) where
  b : BSide Pk H
  x : XSide Pk H b.Bmove
  belts : BeltData b
  belt_embedding : ∀ i a, IsEmbedding (belts.belt i a)
  belt_level : ∀ i a, range (belts.belt i a) ⊆ Pk.T.M2 i
  final_pairing : FinalPairing x belts

def H5TargetAt (H : H4Read Pk) : Prop := Nonempty (H5Read Pk H)

theorem h5TargetAt_of_leaves_R2 (b : BSide Pk H) (x : XSide Pk H b.Bmove)
    (h : FinalBeltsLeaf b x) : H5TargetAt H := by
  obtain ⟨L, h₁, h₂, h₃⟩ := h
  exact ⟨⟨b, x, L, h₁, h₂, h₃⟩⟩

def H5Read.Bformula (I : H5Read Pk H) (i) (j : Fin (Pk.T.Bconstructed i).count) :
    C(unitInterval × (H.plus i j).Coordinates, W U) :=
  ⟨fun z => (I.b.Bmove i).map z.1 ((H.plus i j).point z.2),
    (I.b.Bmove i).joint.comp (continuous_fst.prodMk
      ((H.plus i j).point.continuous.comp continuous_snd))⟩

/-- Literal coordinate action on the original slots, through their corrected returns. -/
structure WhitneyFormulaLeaf (I : H5Read Pk H) : Prop where
  Bcoordinate : ∀ i j t z,
    (I.b.Bmove i).map t ((H.plus i j).point z) = I.Bformula i j (t,z)
  Xcoordinate : ∀ i j t z,
    (I.x.Xmove i).map t ((H.x i j).point z) = I.x.formula i j (t,z)

theorem whitneyFormula_of_h5 (I : H5Read Pk H) : WhitneyFormulaLeaf I :=
  ⟨fun _ _ _ _ => rfl, I.x.action⟩

end Poincare4D.H345.R2
