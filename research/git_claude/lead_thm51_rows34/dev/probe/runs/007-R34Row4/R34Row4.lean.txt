import R34Row3

/-!
# LEAD-CL-THM51-R34, module 3 (FROZEN): row 4, internal relative moves and `6 → 7`

Freedman 1982 pp. 385–392 (Theorems 4.1–4.4 and their proofs), on the revision-3 corrected carrier.

* `InternalTower Q m T n` : a tower `T_{n+1}` INSIDE the old tower `Q_{m+1}`, with the standing convention
  of p. 385 l. 1216–1217 (`∂T' ∩ ∂T = ∂⁻T' = ∂⁻T`).  The record has NO conclusion of a reembedding
  theorem as a field: agreement, negligibility, nullity, no-linking and smoothness are predicates.
* `RelativeCoreMove` : a homotopy of one core, fixed outside a compact interior set, whose moving part
  misses the lower spine and the old physical boundary (the relative support of a Casson move).
* `CleanAnnulus`, `CleanCollar` : the annuli of the proof of Theorem 4.3 in one collar, each meeting
  its distinguished torus in exactly one point.
* `theorem41Target … theorem44Target`, `cleanCollarTarget` : UNPROVED targets.  `theorem44Target` is
  the row-4 output consumed by row 5 (mitosis).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContractR3

/-- Transport of the root torus along an equality of root kink counts. -/
def castTorus {a b : ℕ} (h : a = b) (x : FiniteKinkPorts.OuterTorus a) : FiniteKinkPorts.OuterTorus b :=
  h ▸ x

@[simp] theorem castTorus_rfl {a : ℕ} (x : FiniteKinkPorts.OuterTorus a) : castTorus rfl x = x := rfl

/-- A tower `T` of height `n+1` inside the old tower `Q` of height `m+1`.

`root_eq` is the pointwise form of `∂⁻T' = ∂⁻T`; `boundary_meet` is `∂T' ∩ ∂T = ∂⁻T`
(p. 385 l. 1216–1217). -/
structure InternalTower (Q : LevelTree) (m : ℕ) (T : LevelTree) (n : ℕ) where
  into : C(Stage T n,Stage Q m)
  embedding : IsEmbedding into
  rootKinks_eq : CoreCassonTarget.rootKinks T = CoreCassonTarget.rootKinks Q
  root_eq : ∀ a : RootTorus T, into (rootMark T n a) = rootMark Q m (castTorus rootKinks_eq a)
  boundary_meet : range into ∩ physicalBoundary Q m = range (rootMark Q m)

/-- The union of the kinky handles at levels `2, …` (Freedman's `T_{2–n}`). -/
def upperPart (T : LevelTree) (m : ℕ) : Set (Stage T m) :=
  ⋃ d : Fin m, ⋃ v : Vertex T (d.val+1), range (blockIn T m (d.val+1) (by omega) v)

namespace InternalTower
variable {Q T : LevelTree} {m n : ℕ} (I : InternalTower Q m T n)

/-- (agreement) `C¹_{1..j+1} = C⁰_{1..j+1}`. -/
def Agreement (D : Spines Q m) (D' : Spines T n) (j : ℕ) (hm : j ≤ m) (hn : j ≤ n) : Prop :=
  I.into '' lowerSpine D' ⟨j,by omega⟩ = lowerSpine D ⟨j,by omega⟩

/-- `T⁰ − T¹`. -/
abbrev Outside := ↥(range I.into)ᶜ

/-- The literal inclusion `T⁰ − T¹ → T⁰ − C₁⁰`. -/
def outsideInclusion (D : Spines Q m) (h : lowerSpine D 0 ⊆ range I.into) :
    C(I.Outside,SpineComplement D 0) :=
  ⟨fun x => ⟨x.val,fun hx => x.property (h hx)⟩,continuous_subtype_val.subtype_mk _⟩

/-- (π₁-negligibility) `π₁(T⁰ − T¹) → π₁(T⁰ − C₁⁰)` is an isomorphism of connected spaces. -/
def Negligible (D : Spines Q m) : Prop :=
  ∃ h : lowerSpine D 0 ⊆ range I.into, PathConnectedSpace I.Outside ∧
    ∀ x : I.Outside, Function.Bijective (FundamentalGroup.map (I.outsideInclusion D h) x)

/-- (nullity, Theorem 4.3 (3)) `π₁(T¹) → π₁(T⁰)` is the zero map. -/
def Nullity : Prop :=
  ∀ (x : Stage T n) (γ : Path x x), (γ.map I.into.continuous).Homotopic (Path.refl (I.into x))

/-- (no linking `C₁`, Theorem 4.2 (3)) every loop of `T¹_{2–}` is freely homotopic in `T⁰ − C₁⁰`
to a loop of `T⁰_{2–}`. -/
def NoLinking (D : Spines Q m) : Prop :=
  ∀ γ : C(S1,Stage T n), (∀ z, γ z ∈ upperPart T n) →
    ∃ H : C(unitInterval × S1,SpineComplement D 0),
      (∀ z, (H (0,z)).val = I.into (γ z)) ∧ ∀ z, (H (1,z)).val ∈ upperPart Q m

/-- Smoothness for chosen rounded structures of the two towers. -/
def IsSmooth (S : SmoothStage Q m) (S' : SmoothStage T n) : Prop :=
  letI := S'.charts; letI := S.charts; SmoothEmbedding4 I.into

end InternalTower

/-- **A relative move of one core** (Casson move / Whitney move of the proofs of 4.1 and 4.3,
Addendum to Lemma 3.1 quoted on p. 389 l. 1363–1365).  A homotopy of the core of `(d,v)`, fixed off a
compact set of the open source disk; the moving part misses `C_{1..j+1}` and the old boundary. -/
structure RelativeCoreMove {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1))
    (d : ℕ) (hd : d ≤ m) (v : Vertex T d) where
  move : C(unitInterval × FiniteKinkCore.SourceDisk (T.kinkCount d v),Stage T m)
  start_eq : ∀ z, move (0,z) = blockIn T m d hd v (FiniteKinkCore.coreDisk (T.sign d v) z)
  support : Set (FiniteKinkCore.SourceDisk (T.kinkCount d v))
  support_compact : IsCompact support
  support_interior : ∀ z ∈ support, ‖(z : ℂ)‖ < FiniteKinkPorts.outerRadius (T.kinkCount d v)
  fixed : ∀ t z, z ∉ support → move (t,z) = move (0,z)
  off_spine : ∀ t, ∀ z ∈ support, move (t,z) ∉ lowerSpine D j
  off_boundary : ∀ t, ∀ z ∈ support, move (t,z) ∉ physicalBoundary T m

/-- **One annulus of the proof of Theorem 4.3** (p. 389 l. 1351–1371) in the collar
`T⁰ − T¹` of an internal tower: from the attaching circle of the next-stage handle at the port `a`
down to the boundary of the internal tower, meeting the distinguished torus of `a` exactly once
and at its top. -/
structure CleanAnnulus {Q T : LevelTree} {m n : ℕ} (I : InternalTower Q m T n)
    (d : ℕ) (hd : d ≤ m) (a : PortIndex Q d) where
  annulus : C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q d a)) × unitInterval,Stage Q m)
  injective : Function.Injective annulus
  top_eq : ∀ z, annulus (z,1) = blockIn Q m d hd a.1 (generatorCircle Q d a z)
  bottom_mem : ∀ z, annulus (z,0) ∈ I.into '' physicalBoundary T n
  collar : ∀ z (t : unitInterval), 0 < (t : ℝ) → annulus (z,t) ∉ range I.into
  meet : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q d a)) × (S1 × S1)
  clean : ∀ p q, annulus p = distinguishedTorus Q m d hd a.1 a.2 q ↔ p = (meet.1,1) ∧ q = meet.2

/-- All annuli of one collar: pairwise disjoint, `aⁱ ∩ τⁱ' = δ_{ii'}` points. -/
structure CleanCollar {Q T : LevelTree} {m n : ℕ} (I : InternalTower Q m T n) (d : ℕ) (hd : d ≤ m) where
  annuli : ∀ a : PortIndex Q d, CleanAnnulus I d hd a
  disjoint : ∀ a b : PortIndex Q d, a ≠ b →
    Disjoint (range (annuli a).annulus) (range (annuli b).annulus)
  other_torus : ∀ a b : PortIndex Q d, a ≠ b →
    Disjoint (range (annuli a).annulus) (range (distinguishedTorus Q m d hd b.1 b.2))

/-! ## Frozen UNPROVED targets of row 4 -/

/-- **Theorem 4.1** (3-stage reimbedding, p. 385 l. 1223–1227). -/
def theorem41Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2),
    ∃ (T : LevelTree) (G' : GeometricTower T 2) (I : InternalTower Q 2 T 2),
      I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 1 (by norm_num) (by norm_num) ∧ I.Negligible G.spines

/-- **Theorem 4.2** (4-stage reimbedding, p. 385 l. 1228–1233). -/
def theorem42Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3),
    ∃ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) ∧ I.Negligible G.spines ∧
      I.NoLinking G.spines

/-- **Theorem 4.3** (5-stage reimbedding, p. 385 l. 1234–1239). -/
def theorem43Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4),
    ∃ (T : LevelTree) (G' : GeometricTower T 4) (I : InternalTower Q 4 T 4),
      I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) ∧ I.Negligible G.spines ∧
      I.Nullity

/-- **Theorem 4.4** (`T₇` imbeds in `T₆`, p. 386 l. 1242–1244).  THE ROW-4 OUTPUT. -/
def theorem44Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5),
    ∃ (T : LevelTree) (G' : GeometricTower T 6) (I : InternalTower Q 5 T 6),
      I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) ∧ I.Negligible G.spines

/-- **The clean configuration of the proof of Theorem 4.3** (p. 389): a 4-stage reembedding with the
conclusions of Theorem 4.2 whose collar carries the clean annuli of all fifth-stage ports. -/
def cleanCollarTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3),
    ∃ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) ∧ I.Negligible G.spines ∧
      I.NoLinking G.spines ∧ Nonempty (CleanCollar I 3 le_rfl)

end Poincare4D.Thm51Rows34
