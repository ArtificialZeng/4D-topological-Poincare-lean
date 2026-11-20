import H2FFrame

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open CompactTriadInterface (Foot Handle triadModel)
open DifferentialGeometry.Topology NativeComparisonTransport H2R5
open B2S NativeRelativeCriticalSwap ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Q2. One collar-supported displacement on the whole raw shell; all three
carriers are built from its restrictions. The two end slabs of Y and Q stay
in the respective enlarged carriers. -/
structure SlabPushR2 {seed : OriginalRealization U} {O : AnchoredOutput seed}
    {w : Windows O} {L : Layout w} (S : SlabLayout L) (i : ℕ) where
  Y_in : w.Y i ⊆ w.whole i
  Q_in : w.Q i ⊆ w.whole i
  push : C(unitInterval × w.whole i, W U)
  start : ∀ x, push (0,x) = x.val
  embedding : ∀ t, IsClosedEmbedding (fun x => push (t,x))
  fixed : ∀ t x, x.val ∉ range S.collar.map → push (t,x) = x.val

section FaceMaps
variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
  {L : Layout w} {S : SlabLayout L} {i : ℕ}

/-- The actual continuous time-one restriction to the unrounded Y. -/
def SlabPushR2.Ymap (E : SlabPushR2 S i) : C(w.Y i, W U) :=
  E.push.comp ⟨fun x => (1,inc (w.Y i) (w.whole i) E.Y_in x),
    continuous_const.prodMk (inc (w.Y i) (w.whole i) E.Y_in).continuous⟩

def SlabPushR2.Qmap (E : SlabPushR2 S i) : C(w.Q i, W U) :=
  E.push.comp ⟨fun x => (1,inc (w.Q i) (w.whole i) E.Q_in x),
    continuous_const.prodMk (inc (w.Q i) (w.whole i) E.Q_in).continuous⟩

/-- Q2. A retraction of a specified corner-collar region to one horizontal
face, with an actual homotopy to the inclusion in the opened carrier. -/
structure CornerRetractionR2 (Z : RelTriad U) (F : Set (W U)) (hF : F ⊆ Z.carrier) where
  region : Set Z.carrier
  contains : MapsTo (inc F Z.carrier hF) univ region
  retract : C(region,F)
  fixes : ∀ x : F, retract ⟨inc F Z.carrier hF x, contains (mem_univ x)⟩ = x
  deform : (inc F Z.carrier hF |>.comp retract).Homotopy
    ⟨Subtype.val, continuous_subtype_val⟩

/-- The two maps can move an overlapping raw corner to different opened
faces. Both start from the same pushed Y; the final maps are retractions,
with their homotopies landing in the same opened carrier. -/
structure SlabFaceMapsR2 (E : SlabPushR2 S i) where
  in_carrier : ∀ x, E.Ymap x ∈ (L.Yplus i).carrier
  lower_in : w.Ylower i ⊆ w.Y i
  upper_in : w.Yupper i ⊆ w.Y i
  lowerRet : CornerRetractionR2 (L.Yplus i) (L.Yplus i).lower (L.Yplus i).lower_in
  upperRet : CornerRetractionR2 (L.Yplus i) (L.Yplus i).upper (L.Yplus i).upper_in
  lower_range : ∀ x : w.Ylower i, (⟨E.Ymap ⟨x.val,lower_in x.property⟩, in_carrier _⟩ :
    (L.Yplus i).carrier) ∈ lowerRet.region
  upper_range : ∀ x : w.Yupper i, (⟨E.Ymap ⟨x.val,upper_in x.property⟩, in_carrier _⟩ :
    (L.Yplus i).carrier) ∈ upperRet.region

namespace SlabFaceMapsR2
variable {E : SlabPushR2 S i} (I : SlabFaceMapsR2 E)

def carrier : C(w.Y i,(L.Yplus i).carrier) :=
  ⟨fun x => ⟨E.Ymap x,I.in_carrier x⟩, E.Ymap.continuous.subtype_mk _⟩

def lower : C(w.Ylower i,(L.Yplus i).lower) :=
  I.lowerRet.retract.comp ⟨fun x => ⟨I.carrier (inc _ _ I.lower_in x),I.lower_range x⟩,
    (I.carrier.continuous.comp (inc _ _ I.lower_in).continuous).subtype_mk _⟩

def upper : C(w.Yupper i,(L.Yplus i).upper) :=
  I.upperRet.retract.comp ⟨fun x => ⟨I.carrier (inc _ _ I.upper_in x),I.upper_range x⟩,
    (I.carrier.continuous.comp (inc _ _ I.upper_in).continuous).subtype_mk _⟩
end SlabFaceMapsR2
end FaceMaps

section Cut
open DifferentialGeometry.Topology.Morse
variable {Z : RelTriad U} {D : BoundaryData Z}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Q3. The regular product extension on the actual side and surviving
upper face, before attaching the critical cell. Its increasing level
parameter follows the positive rescaling of the same ascent field -S.V. -/
structure NativeProductCollarR2 (S : MorseState D) (below above : ℝ) where
  base : Set (W U)
  base_in : base ⊆ Z.carrier ∩ S.f ⁻¹' {below}
  collar : C(unitInterval × base,W U)
  embedding : IsClosedEmbedding collar
  zero : ∀ x, collar (0,x) = x.val
  in_carrier : range collar ⊆ Z.carrier
  level : ∀ t x, S.f (collar (t,x)) = below + (t : ℝ) * (above - below)
  side_eq : collar '' {q | q.2.val ∈ Z.side} =
    Z.side ∩ S.f ⁻¹' Icc below above
  regular : Disjoint (range collar) (Crit S)
  ascent : ∀ x : base, ∃ c : ℝ → W U,
    ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c ∧
    (∀ t : unitInterval, c t = collar (t,x)) ∧
    ∀ t : unitInterval, ∃ speed : ℝ, 0 < speed ∧
      mfderiv 𝓘(ℝ,ℝ) fiveModel c t 1 = -speed • S.V (c t)

/-- The before piece includes the actual lower cut and the regular
product collar. The handle no longer accounts for the side strip. -/
structure NativeCutR2 (S : MorseState D) (p : Crit S) where
  below : ℝ
  above : ℝ
  levels : 0 < below ∧ below < S.f p ∧ S.f p < above ∧ above < 1
  onlyCritical : ∀ q ∈ Crit S, S.f q ∈ Icc below above → q = p.val
  productCollar : NativeProductCollarR2 S below above
  before : CanonicalPresentationR5 U
  before_eq : before.carrier = (Z.carrier ∩ S.f ⁻¹' Iic below) ∪ range productCollar.collar
  foot : C(Foot (Index S p), before.spaces.X)
  foot_embedding : IsClosedEmbedding foot
  foot_upper : ∀ q, foot q ∈ before.triad.faces.upper
  foot_away : ∀ q, foot q ∉ before.triad.sides.side
  cell : C(Handle (Index S p), W U)
  cell_embedding : IsClosedEmbedding cell
  seam : ∀ q : Foot (Index S p), cell q.val = before.final (foot q)
  carrier_eq : Z.carrier ∩ S.f ⁻¹' Iic above = before.carrier ∪ range cell

structure CollaredAttachedCutR2 {S : MorseState D} {p : Crit S} (J : NativeCutR2 S p) where
  after : CanonicalPresentationR5 U
  layer : TriadContractR3.Layer J.before.triad.faces after.triad.faces (Index S p) 1
  foot_eq : ∀ q, layer.attach (0,q) = J.foot q
  inclusion_eq : ∀ q, after.final (layer.inclusion q) = J.before.final q
  cell_eq : ∀ q, after.final (layer.cells (0,q)) = J.cell q
  carrier_eq : after.carrier = Z.carrier ∩ S.f ⁻¹' Iic J.above
  retain_side : MapsTo layer.inclusion J.before.triad.sides.side after.triad.sides.side

structure MorsePresentationR2 (S : MorseState D) where
  cut : ∀ p : Crit S, NativeCutR2 S p
  core : CoreData Z
end Cut

end Poincare4D.H2F
