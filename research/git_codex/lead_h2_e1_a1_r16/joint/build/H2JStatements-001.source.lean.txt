import H2LJoint
import H2LMotionComposition
import H2LSharpSlabs
import H2LTrackRead

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X A2XFit NativeComparisonTransport B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The positive first and finish cuts are exterior cuts. The middle cut
is common to Y and Q; its coordinate has opposite signs on the two parts. -/
inductive CutRole
  | first | middle | finish
  deriving DecidableEq

def cutIndex (O : AnchoredOutput seed) (i : ℕ) : CutRole → ℕ
  | .first => (canonicalWindows O).first i
  | .middle => (canonicalWindows O).middle i
  | .finish => (canonicalWindows O).finish i

inductive SlabRole
  | yAway | yToward | qAway | qToward
  deriving DecidableEq

inductive SlabEnd
  | physical | attachment
  deriving DecidableEq

def slabFootprint (O : AnchoredOutput seed) (i : ℕ) : SlabRole → Set (P ⊕ U)
  | .yAway => (canonicalFit O i).yAway
  | .yToward => (canonicalFit O i).yToward
  | .qAway => (canonicalFit O i).qAway
  | .qToward => (canonicalFit O i).qToward

def slabSide (O : AnchoredOutput seed) (i : ℕ) : SlabRole → H1.Handle.Side
  | .yAway => lowerSide (canonicalWindows O) i
  | _ => upperSide (canonicalWindows O) i

/-- Exact raw coordinate on the original W. -/
def rawCutDepth (O : AnchoredOutput seed) (i : ℕ) (j : CutRole) : W U → ℝ :=
  (a3TailDepth O (cutIndex O i j)).value

/-- Exact cut value on the complete image of the literal squeeze. Smooth
extension across the interior squeeze break levels is a separate issue. -/
def rawImage (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) : Set (W U) :=
  range (fun x : (canonicalWindows O).whole i => (canonicalPush O B X i).push (1,x))

def rawImageHomeo (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    (canonicalWindows O).whole i ≃ₜ rawImage O B X i :=
  ((canonicalPush O B X i).embedding 1).isEmbedding.toHomeomorph

def pushedCutDepth (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) (j : CutRole) :
    rawImage O B X i → ℝ :=
  rawCutDepth O i j ∘ Subtype.val ∘ (rawImageHomeo O B X i).symm

theorem rawCutDepth_smooth (O : AnchoredOutput seed) (i : ℕ) (j : CutRole) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (rawCutDepth O i j) :=
  (a3TailDepth O (cutIndex O i j)).smooth

theorem pushedCutDepth_continuous (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) (j : CutRole) :
    Continuous (pushedCutDepth O B X i j) :=
  ((rawCutDepth_smooth O i j).continuous.comp continuous_subtype_val).comp
    (rawImageHomeo O B X i).symm.continuous

@[simp] theorem pushedCutDepth_rawImageHomeo (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : CutRole) (x : (canonicalWindows O).whole i) :
    pushedCutDepth O B X i j (rawImageHomeo O B X i x) = rawCutDepth O i j x.val := by
  simp [pushedCutDepth]

/-- The other coordinate at a raw ridge. Its sign points into the pushed
raw shell even when this physical end is neither of the marked faces. -/
def pushedInwardDepth (O : AnchoredOutput seed) (i : ℕ) : H1.Handle.Side → W U → ℝ
  | .bottom => fun x => level U x - (canonicalFit O i).b / 2
  | .top => fun x => 1 - (canonicalFit O i).b / 2 - level U x

/-- The exact level coordinate at the two ends of any literal slab.
The perpendicular base coordinate is absent from `FittedPatches`. -/
def slabEndDepth (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) : SlabEnd → W U → ℝ
  | .physical => stripDepth (slabSide O i j)
  | .attachment => fun x => 4*(canonicalFit O i).b - stripDepth (slabSide O i j) x

/-- The carrier part of the producer. Each index uses a common motion and
any new marks are on its three exact image carriers. -/
structure JointCorrection (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) where
  motion : ∀ i, SlabPreservingMotion O B X i
  Y : ℕ → RelTriad U
  Q : ℕ → RelTriad U
  Z : ℕ → RelTriad U
  Y_image : ∀ i, (Y i).carrier = (motion i).finish '' (canonicalY O i).carrier
  Q_image : ∀ i, (Q i).carrier = (motion i).finish '' (canonicalQ O i).carrier
  Z_image : ∀ i, (Z i).carrier = (motion i).finish '' (canonicalZ O i).carrier

/-- Definition once the corrected geometry has a closed producer. -/
def jointLayoutFrom {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}
    (J : JointCorrection O B X) : Layout (canonicalWindows O) where
  Yplus := J.Y
  Qplus := J.Q
  Z := J.Z
  B := B
  X := X

variable {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}

def jointSlabsFrom (J : JointCorrection O B X) : SlabLayout (jointLayoutFrom J) :=
  reshapedSlabs O B X (jointLayoutFrom J)

def jointPushFrom (J : JointCorrection O B X) (i : ℕ) : SlabPushR2 (jointSlabsFrom J) i :=
  reshapedPush (J.motion i) (jointLayoutFrom J)

theorem jointImagesFrom (J : JointCorrection O B X) : ReshapedCarriers J.motion (jointLayoutFrom J) :=
  ⟨J.Y_image,J.Q_image,J.Z_image⟩

/-- The actual inhabitant of the geometry interface without A3. It is
used only to check that the A2 input interface is inhabited. -/
def identityCorrection (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) : JointCorrection O B X where
  motion := fun i => SlabPreservingMotion.identity O B X i
  Y := canonicalY O
  Q := canonicalQ O
  Z := canonicalZ O
  Y_image := (canonical_reshape_identity O B X).Y
  Q_image := (canonical_reshape_identity O B X).Q
  Z_image := (canonical_reshape_identity O B X).Z

theorem a2_from_jointCorrection (J : JointCorrection O B X) :
    A2TargetR2 (jointLayoutFrom J) (jointSlabsFrom J) (jointPushFrom J) :=
  a2_of_reshaped_carriers J.motion (jointLayoutFrom J) (jointImagesFrom J)

/-- These two families are exactly the remaining local-to-global A3 inputs
after one correction and the intrinsic marks have been fixed. -/
structure JointMarkSupply (J : JointCorrection O B X) where
  Y : ∀ i, MarkedCollarSupply (J.Y i)
  Q : ∀ i, MarkedCollarSupply (J.Q i)

theorem jointMarkSupplyAtIdentity_empty (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    IsEmpty (JointMarkSupply (identityCorrection O B X)) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨Q,_,_⟩ := (A.Q 0).rounded
  exact (canonicalQ_no_roundedInput O).false Q

end Poincare4D.H2J
