import Section10SkeletonTargetR3

/-!
LEAD-CL-H6-CHUNK. FROZEN design statements only. Original theorem INCOMPLETE.

Intrinsic TOPOLOGICAL chunk interface for Freedman §10 p.451 (text lines 3889-3904):
a compact topological five-manifold with boundary inside the SAME `W U`, with explicit
lower/upper/side faces and topological collars, and a topological cancelling 2/3-handle
presentation on a marked collar of the lower face. NO smooth structure and NO smooth
inclusion is required anywhere in this file. Nothing here asserts that such a chunk exists.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (Handle Foot FreeFace sphereDisk zeroDisk)

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Topological half-space model of dimension five (four free coordinates, one half-line). -/
abbrev Half5 := ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)
/-- Boundaryless three-dimensional model for the edge of a chunk. -/
abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)
/-- Unit two-sphere used for attaching and belt spheres. -/
abbrev S2 := CompactTriadInterface.Sphere2

/-- R3's exchange formula at set level (Freedman p.451 lines 3891-3893): remove the
moved three-handles of this chunk, add those of the next one. -/
def exchangedCarrier (pre removed added : Set (W U)) : Set (W U) :=
  closure (pre \ removed) ∪ added

/-- The edge `side ∩ lower` regarded inside the lower face. -/
def edgeLower (Z : RelTriad U) (y : Z.edge) : Z.lower :=
  ⟨y.val, by
    have h : y.val ∈ Z.side ∩ Z.lower := Z.edge_eq ▸ y.property
    exact h.2⟩

/-- A topological collar of the face `F` in the carrier of `Z`: an embedding of
`F × [0,1]` which is the identity at time zero, meets `F` only at time zero, and
whose half-open part is an open neighbourhood of `F`. No smoothness. -/
structure FaceCollar (Z : RelTriad U) (F : Set (W U)) where
  map : C(F × unitInterval, Z.carrier)
  embedding : IsEmbedding map
  zero : ∀ x : F, (map (x,0)).val = x.val
  face_iff : ∀ q : F × unitInterval, (map q).val ∈ F ↔ q.2 = 0
  open_image : IsOpen (map '' {q | (q.2 : ℝ) < 1})

/-- Intrinsic topological certification of a marked triad in `W U`. -/
structure TopCertificate (Z : RelTriad U) where
  closed_embedding : IsClosedEmbedding (Subtype.val : Z.carrier → W U)
  ends_disjoint : Disjoint Z.lower Z.upper
  /-- Compact topological five-manifold with boundary; the boundary is exactly the faces. -/
  manifold : ∀ x : Z.carrier, ∃ e : OpenPartialHomeomorph Z.carrier Half5,
    x ∈ e.source ∧ ∀ y ∈ e.source, ((e y).2.val 0 = 0 ↔ y.val ∈ Z.boundary)
  /-- The end faces are topological four-manifolds away from the side. -/
  lower_manifold : ∀ x : Z.lower, x.val ∉ Z.side →
    ∃ e : OpenPartialHomeomorph Z.lower Euclidean4, x ∈ e.source ∧ ∀ y ∈ e.source, y.val ∉ Z.side
  upper_manifold : ∀ x : Z.upper, x.val ∉ Z.side →
    ∃ e : OpenPartialHomeomorph Z.upper Euclidean4, x ∈ e.source ∧ ∀ y ∈ e.source, y.val ∉ Z.side
  /-- The edge is a topological three-manifold without boundary. -/
  edge_manifold : ∀ x : Z.edge, ∃ e : OpenPartialHomeomorph Z.edge Euclid3, x ∈ e.source
  lowerCollar : FaceCollar Z Z.lower
  upperCollar : FaceCollar Z Z.upper
  sideCollar : FaceCollar Z Z.side
  /-- Neatness at the corners: end collars run along the side, the side collar along the ends. -/
  lower_collar_side : ∀ q, (lowerCollar.map q).val ∈ Z.side ↔ q.1.val ∈ Z.side
  upper_collar_side : ∀ q, (upperCollar.map q).val ∈ Z.side ↔ q.1.val ∈ Z.side
  side_collar_lower : ∀ q, (sideCollar.map q).val ∈ Z.lower ↔ q.1.val ∈ Z.lower
  side_collar_upper : ∀ q, (sideCollar.map q).val ∈ Z.upper ↔ q.1.val ∈ Z.upper

/-- Open foot of a standard handle: attaching region minus its corner. -/
def openFoot (k : ℕ) : Set (Handle k) := {q | ‖q.1.val‖ = 1 ∧ ‖q.2.val‖ < 1}

/-- A TOPOLOGICAL 2/3-handle presentation of `Z` on a marked collar of its lower face,
in cancelling position at tube level. All maps are topological embeddings into the
SAME `W U`. `crossing` says that the attaching tube of the three-handle `k` runs once
over the two-handle `matching k`, as (core disk) × (patch of the belt sphere), and
`crossing_only` says that this is the only contact between three- and two-handles. -/
structure CancellingPresentation (Z : RelTriad U) where
  baseMap : C(Z.lower × unitInterval, W U)
  base_embedding : IsEmbedding baseMap
  base_lower : ∀ x : Z.lower, baseMap (x,0) = x.val
  base_side : ∀ x : Z.side, baseMap (edgeLower Z (Z.side_chart x).1, (Z.side_chart x).2) = x.val
  base_side_iff : ∀ q, baseMap q ∈ Z.side ↔ q.1.val ∈ Z.side
  two : ℕ
  three : ℕ
  matching : Fin three ≃ Fin two
  cell2 : C(Fin two × Handle 2, W U)
  cell3 : C(Fin three × Handle 3, W U)
  cell2_embedding : IsEmbedding cell2
  cell3_embedding : IsEmbedding cell3
  carrier_eq : Z.carrier = range baseMap ∪ range cell2 ∪ range cell3
  cell2_base : ∀ q b, cell2 q = baseMap b → q.2 ∈ Foot 2 ∧ b.2 = 1 ∧ b.1.val ∉ Z.side
  foot2 : ∀ q, q.2 ∈ Foot 2 → cell2 q ∈ range baseMap
  cell3_base : ∀ q b, cell3 q = baseMap b → q.2 ∈ Foot 3 ∧ b.2 = 1 ∧ b.1.val ∉ Z.side
  foot3 : ∀ q, q.2 ∈ Foot 3 → cell3 q ∈ range baseMap ∪ range cell2
  across : Fin three → C(Disk 2, S2)
  along : Fin three → C(Disk 2, S2)
  across_embedding : ∀ k, IsEmbedding (across k)
  along_embedding : ∀ k, IsEmbedding (along k)
  /-- Explicit tameness: each patch has a complementary disk, glued along the identity of
  the boundary circle, so that no Schoenflies theorem is needed to standardize a pair. -/
  acrossCo : Fin three → C(Disk 2, S2)
  alongCo : Fin three → C(Disk 2, S2)
  acrossCo_embedding : ∀ k, IsEmbedding (acrossCo k)
  alongCo_embedding : ∀ k, IsEmbedding (alongCo k)
  across_cover : ∀ k, range (across k) ∪ range (acrossCo k) = univ
  along_cover : ∀ k, range (along k) ∪ range (alongCo k) = univ
  across_seam : ∀ k (c : Disk 2), ‖c.val‖ = 1 → across k c = acrossCo k c
  along_seam : ∀ k (c : Disk 2), ‖c.val‖ = 1 → along k c = alongCo k c
  across_glue : ∀ k (c c' : Disk 2), across k c = acrossCo k c' → ‖c.val‖ = 1 ∧ c' = c
  along_glue : ∀ k (c c' : Disk 2), along k c = alongCo k c' → ‖c.val‖ = 1 ∧ c' = c
  crossing : ∀ k (c a : Disk 2),
    cell3 (k, (sphereDisk (across k c), a)) = cell2 (matching k, (c, sphereDisk (along k a)))
  crossing_only : ∀ k (q : Handle 3) j (q' : Handle 2), cell3 (k,q) = cell2 (j,q') →
    j = matching k ∧ ∃ c a : Disk 2, q = (sphereDisk (across k c), a) ∧
      q' = (c, sphereDisk (along k a))
  upper_eq : Z.upper =
    (baseMap '' {b | b.2 = 1} \
        (cell2 '' {q | q.2 ∈ openFoot 2} ∪ cell3 '' {q | q.2 ∈ openFoot 3})) ∪
      (cell2 '' {q | q.2 ∈ FreeFace 2} \ cell3 '' {q | q.2 ∈ openFoot 3}) ∪
      cell3 '' {q | q.2 ∈ FreeFace 3}

/-- Attaching sphere of the three-handle `k` (centre of its attaching tube). -/
def CancellingPresentation.attachingSphere {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : Set (W U) :=
  range (fun s : S2 => D.cell3 (k, (sphereDisk s, zeroDisk 2)))

/-- Belt sphere of the two-handle `j` (centre of its free face). -/
def CancellingPresentation.beltSphere {Z : RelTriad U} (D : CancellingPresentation Z)
    (j : Fin D.two) : Set (W U) :=
  range (fun s : S2 => D.cell2 (j, (zeroDisk 2, sphereDisk s)))

/-- The single transverse point of the matched pair `k`, read in tube coordinates. -/
def CancellingPresentation.keptPoint {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : W U :=
  D.cell3 (k, (sphereDisk (D.across k (zeroDisk 2)), zeroDisk 2))

/-- FROZEN (open): topological cancellation of a certified presentation gives the
marked product of R1/R3 (`TriadProduct`): identity on the lower face, upper face at
time one, and the prescribed side coordinates. Freedman p.451, lines 3894-3901. -/
def cancellationProductTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] {U : Opens P}
    (Z : RelTriad U), TopCertificate Z → CancellingPresentation Z → Nonempty (TriadProduct Z)

end Poincare4D.Section10H6
