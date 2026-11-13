import PostPassTowerTarget
import PlacementAlias

/-! N-indexed request and H4 bridge statements. Original theorem INCOMPLETE.
No framed-tower, relative-Morse, placement, standardness or return producer is proved. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N}

/-- Data supplied by the selected relative Morse construction. The height,
field, domain and flow are the very LocalMorseFlow fields used by H4.
Comparison with the modified B/X Morse construction remains an open producer. -/
structure RelativeMorseData (R : OriginalRealization U) (S₀ S₁ : Set (W U)) where
  flow : ThreadingContract.LocalMorseFlow R
  sourceHeight : ℝ
  targetHeight : ℝ
  source_level : ∀ x : S₀, flow.height x.val = sourceHeight
  target_level : ∀ x : S₁, flow.height x.val = targetHeight
  protectedSet : Set (W U)
  radius : ℝ
  radius_ok : 0 < radius ∧ radius < GlobalSelfPlumbing.normalRadius

/-- J is chosen after N and its certified X tower family. The X frames are
read from X, while the B frames retain the very raw B tower maps. -/
structure RequestFamily (N : PassNormalization T) (C : PostPassConfiguration N)
    (X : PostPassTowers N C) where
  BsourceFrame : ∀ i j, ThreadingContract.ActualFramedTower R
    (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  BtargetFrame : ∀ i j, ThreadingContract.ActualFramedTower R
    (T.N i 7) ((T.Bconstructed i).tree j)
  Bsource : ∀ i j, (BsourceFrame i j).framed.tower = T.Bthread i j
  Btarget : ∀ i j, (BtargetFrame i j).framed.tower = (T.Bconstructed i).tower j
  Bmorse : ∀ i (_j : Fin (T.Bconstructed i).count),
    RelativeMorseData R (T.BthreadLevel i) (T.N i 7)
  Xmorse : ∀ i (_j : Fin (X.XT i).count), RelativeMorseData R (T.M2 i) (T.M2 i)

/-- Explicit open request producer, following the selected post-pass towers. -/
def requestFamilyTarget (X : PostPassTowers N C) : Prop := Nonempty (RequestFamily N C X)

def RequestFamily.Brequest {X : PostPassTowers N C} (J : RequestFamily N C X) (i : ℕ)
    (j : Fin (T.Bconstructed i).count) : ThreadingRequestR3 R
      (T.BthreadLevel i) (T.N i 7) ((T.Bconstructed i).tree j) where
  sourceFrame := J.BsourceFrame i j
  targetFrame := J.BtargetFrame i j
  flow := (J.Bmorse i j).flow
  protectedSet := (J.Bmorse i j).protectedSet
  radius := (J.Bmorse i j).radius
  radius_ok := (J.Bmorse i j).radius_ok

def RequestFamily.Xrequest {X : PostPassTowers N C} (J : RequestFamily N C X) (i : ℕ)
    (j : Fin (X.XT i).count) : ThreadingRequestR3 R
      (T.M2 i) (T.M2 i) ((X.XT i).tree j) where
  sourceFrame := X.sourceFrame i j
  targetFrame := X.targetFrame i j
  flow := (J.Xmorse i j).flow
  protectedSet := (J.Xmorse i j).protectedSet
  radius := (J.Xmorse i j).radius
  radius_ok := (J.Xmorse i j).radius_ok

/-- Compatibility restriction to R3 is available after the N-indexed X data. -/
def RawMiddle.withPostPass (T : RawMiddle B) {N : PassNormalization T}
    {C : PostPassConfiguration N} (X : PostPassTowers N C) : RawMiddleR3 B where
  N := T.N
  Nfirst := T.Nfirst
  Nsmooth := T.Nsmooth
  Nnested := T.Nnested
  Ndeath := T.Ndeath
  Bmiddle_in := T.Bmiddle_in
  M1 := T.M1
  M8 := T.M8
  M2 := T.M2
  M1smooth := T.M1smooth
  M8smooth := T.M8smooth
  M2smooth := T.M2smooth
  firstIn := T.firstIn
  firstDeath := T.firstDeath
  remaining := T.remaining
  remaining_first := T.remaining_first
  remaining_last := T.remaining_last
  remaining_in := T.remaining_in
  remaining_death := T.remaining_death
  K := T.K
  Xsystem := T.Xsystem
  unverifiedCoefficients := T.unverifiedCoefficients
  Bconstructed := T.Bconstructed
  BthreadLevel := T.BthreadLevel
  Bthread := T.Bthread
  XT := X.XT

/-- Elementary bridge target. Its conclusion keeps each actual request record,
including all frames, fields, flow maps, protected sets and compact radii. -/
def requestBridgeTarget {X : PostPassTowers N C} (J : RequestFamily N C X) : Prop :=
  ∃ K : RequestFamilyR3 (T.withPostPass X),
    (∀ i j, K.Brequest i j = J.Brequest i j) ∧
    (∀ i j, K.Xrequest i j = J.Xrequest i j)

/-- H4 on the N-indexed inputs. Only the import/assembly bridge is elementary;
this returned-family target has no producer in this packet. -/
def h4RequestTarget {X : PostPassTowers N C} (J : RequestFamily N C X) : Prop :=
  ∃ K : RequestFamilyR3 (T.withPostPass X),
    (∀ i j, K.Brequest i j = J.Brequest i j) ∧
    (∀ i j, K.Xrequest i j = J.Xrequest i j) ∧ H4TargetR3 K

/-- Per-request finite input and three outputs on ONE selected source.
Every placement type enters through PlacementAlias. H3d still owes realization
of geometry in this request's chosen smooth framed level. -/
structure PlacementInput {S₀ S₁ : Set (W U)} {Q : LevelTree}
    (J : ThreadingRequestR3 R S₀ S₁ Q) where
  geometry : letI := J.sourceFrame.charts; Placement.SixStageGeometry J.sourceFrame.framed
  source : letI := J.sourceFrame.charts; Placement.SourcePlacement geometry.geometric
  raw : letI := J.sourceFrame.charts; Placement.RawModelComparison source
  lift : letI := J.sourceFrame.charts; Placement.CollarLift geometry source

/-- OPEN placement supplier for a fixed request. Relative standardness and
same-track return are further inputs after its projection. -/
def placementInputTarget {S₀ S₁ : Set (W U)} {Q : LevelTree}
    (J : ThreadingRequestR3 R S₀ S₁ Q) : Prop := Nonempty (PlacementInput J)

end Poincare4D.Section10RequestBridge
