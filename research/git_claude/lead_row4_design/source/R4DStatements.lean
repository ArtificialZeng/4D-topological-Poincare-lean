import R34Row4R2

/-!
# LEAD-CL-ROW4-DESIGN, module 1 (FROZEN): intermediate statements of row 4

Freedman 1982, Theorems 4.1–4.4 (F:1223–1244), proofs F:1321–1482, Lemma 3.1 and Addendum (F:1059–1105),
Addendum to Theorem 3.2 (F:1195–1202), on the corrected carrier of revision 2.

STATEMENTS ONLY.  No theorem of this file produces any of the targets.  Node names (A9, B4, …) are those of
`PROOF_DAG.md`.  Index convention: `GeometricTower Q m` is an `(m+1)`-stage tower, `lowerSpine D j` is `C_{1..j+1}`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Row4Design
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2

/-! ## Generic inclusions of complements -/

/-- The literal inclusion `X − B → X − A` for `A ⊆ B`. -/
def complInclusion {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) : C(↥Bᶜ,↥Aᶜ) :=
  ⟨fun x => ⟨x.val,fun hx => x.property (h hx)⟩,continuous_subtype_val.subtype_mk _⟩

/-- The literal inclusion `V − B → V − A` for `A ⊆ B`. -/
def diffInclusion {X : Type*} [TopologicalSpace X] (V : Set X) {A B : Set X} (h : A ⊆ B) :
    C(↥(V \ B),↥(V \ A)) :=
  ⟨fun x => ⟨x.val,x.property.1,fun hx => x.property.2 (h hx)⟩,continuous_subtype_val.subtype_mk _⟩

/-! ## A9: Freedman's definition of an algebraic dual (F:1066–1071) -/

/-- The intersection points other than `point` come in pairs with equal group label (the Whitney circle
of the pair is null) and opposite sign; `point`, if present, has label `1` and sign `+1`. -/
structure WhitneyPaired {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} (P : FiniteIntersections F G)
    {base : X} (W : BasedSurface f base) (V : BasedSurface g base)
    (point : Option (Fin P.count)) where
  partner : Fin P.count → Fin P.count
  involutive : ∀ i, partner (partner i) = i
  fixed : ∀ i, partner i = i ↔ point = some i
  point_label : ∀ i, point = some i →
    intersectionLabel W V (P.first i) (P.second i) (P.transverse i).incidence = 1
  point_sign : ∀ i, point = some i → intersectionSign F G (P.first i) (P.second i) = 1
  label_eq : ∀ i,
    intersectionLabel W V (P.first (partner i)) (P.second (partner i))
        (P.transverse (partner i)).incidence =
      intersectionLabel W V (P.first i) (P.second i) (P.transverse i).incidence
  sign_neg : ∀ i, point ≠ some i →
    intersectionSign F G (P.first (partner i)) (P.second (partner i)) =
      -intersectionSign F G (P.first i) (P.second i)

/-- Finitely many transverse double points, no triple points ("normal crossings", F:1040–1041). -/
structure NormalCrossings {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {M : IntersectionAmbient X} {f : C(A,X)} (F : ImmersedSurface M f) where
  count : ℕ
  first : Fin count → A
  second : Fin count → A
  distinct : ∀ i, first i ≠ second i
  transverse : ∀ i, TransverseAt F F (first i) (second i)
  complete : ∀ a b, a ≠ b →
    (f a = f b ↔ ∃ i, (first i = a ∧ second i = b) ∨ (first i = b ∧ second i = a))
  simple : ∀ i j, f (first i) = f (first j) → i = j

/-- The ambient of the complement `T₃ − C₁₋₂` with the charts of a row-3 geometry. -/
abbrev coreAmbient {Q : LevelTree} (E : Row3Geometry Q) :=
  complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 E.charts

/-- Lemma 4.2 in Freedman's own form: the surgered spheres with Whitney-paired intersections. -/
structure Row3WhitneyDual {T : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T) where
  sphere : PortIndex T 1 → C(CylinderSphere,Complement T)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface (coreAmbient E) (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  point : ∀ a b, Option (Fin (intersections a b).count)
  point_isSome : ∀ a b, (point a b).isSome ↔ a = b
  paired : ∀ a b, WhitneyPaired (intersections a b) (based a) (E.core_based b) (point a b)

/-- **A9.** Row 3 as row 4 consumes it: for the consumer's tower, with charts compatible with the
consumer's smooth structure and with normal crossings of the old extended cores. -/
def a9Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      RootChartsCompatible G.smoothStage E.charts ∧
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) ∧ Nonempty (Row3WhitneyDual R E)

/-! ## B4: Lemma 3.1 with its Addendum on the corrected carrier -/

/-- The third-stage extended cores after the Casson moves, with a diagonal family of geometric duals. -/
structure MovedCores {Q : LevelTree} (E : Row3Geometry Q) where
  core : PortIndex Q 1 → C(Plane,Complement Q)
  core_proper : ∀ a, IsProperMap (core a)
  support : PortIndex Q 1 → Set Plane
  support_compact : ∀ a, IsCompact (support a)
  track : PortIndex Q 1 → C(unitInterval × Plane,Complement Q)
  track_zero : ∀ a z, track a (0,z) = E.core a z
  track_one : ∀ a z, track a (1,z) = core a z
  track_fixed : ∀ a t, ∀ z ∉ support a, track a (t,z) = E.core a z
  immersion : ∀ a, ImmersedSurface (coreAmbient E) (core a)
  regular : ∀ a, (immersion a).source.regular = univ
  crossings : ∀ a, NormalCrossings (immersion a)
  disjoint : ∀ a b, a ≠ b → Disjoint (range (core a)) (range (core b))
  dual : PortIndex Q 1 → C(CylinderSphere,Complement Q)
  dual_immersion : ∀ a, ImmersedSurface (coreAmbient E) (dual a)
  dual_regular : ∀ a, (dual_immersion a).source.regular = univ
  geometric : ∀ a, TransverseSingle (dual_immersion a) (immersion a)
  dual_other : ∀ a b, a ≠ b → Disjoint (range (dual a)) (range (core b))

namespace MovedCores
variable {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)

/-- `C₁₋₂ ∪ C₃¹` with the connecting cylinders. -/
def spine : Set (Stage Q 2) :=
  lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ∪ ⋃ a, Subtype.val '' range (M.core a)

theorem spine_sub : lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ⊆ M.spine := subset_union_left

/-- Conclusion of Lemma 3.1: `π₁(T₃ − C₁₋₂ ∪ C₃¹) → π₁(T₃ − C₁₋₂)` is an isomorphism. -/
def Negligible : Prop :=
  PathConnectedSpace ↥M.spineᶜ ∧
    ∀ x : ↥M.spineᶜ, Function.Bijective (FundamentalGroup.map (complInclusion M.spine_sub) x)

end MovedCores

/-- **B4a.** Casson moves and the weak Whitney trick: algebraic duals become geometric. -/
def lemma31MovesTarget : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E → Nonempty (MovedCores E)

/-- **B4b.** Geometric duals make the union of the moved cores `π₁`-negligible. -/
def geometricDualNegligibleTarget : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E), M.Negligible

/-- **B4.** Lemma 3.1 applied to `M = T₃⁰ − nbd C₁₋₂` (F:1324–1326). -/
def lemma31Target : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E → ∃ M : MovedCores E, M.Negligible

/-! ## Reembeddings and the strong forms of Theorems 4.1–4.4 -/

/-- A pinned smooth tower inside the tower `G`. No conclusion of a reembedding theorem is a field. -/
structure Reembedding {Q : LevelTree} {m : ℕ} (G : GeometricTower Q m) (n : ℕ) where
  tree : LevelTree
  tower : GeometricTower tree n
  pin : BlockPin tower
  into : InternalTower Q m tree n
  smooth : into.IsSmooth G.smoothStage tower.smoothStage

/-- Agreement of `C_{1..i+1}` for every `i ≤ j`. -/
def Reembedding.AgreesUpTo {Q : LevelTree} {m n : ℕ} {G : GeometricTower Q m} (R : Reembedding G n)
    (j : ℕ) (hm : j ≤ m) (hn : j ≤ n) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ j), R.into.Agreement G.spines R.tower.spines i (hi.trans hm) (hi.trans hn)

def theorem41Strong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ R : Reembedding G 2, R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines

def theorem42Strong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∃ R : Reembedding G 3, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines ∧
      BasedImageContainment R.into G.spines

def theorem43Strong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G →
    ∃ R : Reembedding G 4, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines ∧
      R.into.Nullity

def theorem44Strong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G →
    ∃ R : Reembedding G 6, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines

/-! ## B5: a regular neighbourhood of `C₁ − C₃¹` is a tower (F:1326–1327) -/

/-- **B5.** No `π₁` hypothesis: the statement about regular neighbourhoods only. -/
def towerNeighbourhoodTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∀ E : Row3Geometry Q, RootChartsCompatible G.smoothStage E.charts → ∀ M : MovedCores E,
      ∃ R : Reembedding G 2, R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧
        R.into.into '' lowerSpine R.tower.spines 2 = M.spine ∧
        PathConnectedSpace R.into.Outside ∧
        ∃ h : M.spine ⊆ range R.into.into,
          ∀ x : R.into.Outside, Function.Bijective (FundamentalGroup.map (complInclusion h) x)

/-! ## B7: sub-towers above the root ports and grafting (F:1328–1337) -/

/-- The root port below a vertex of level `d+1`. -/
def rootPortOf (Q : LevelTree) (d : ℕ) : Vertex Q (d+1) → PortIndex Q 0 :=
  Nat.rec (motive := fun d => Vertex Q (d+1) → PortIndex Q 0) (fun v => Q.children 0 v)
    (fun d ih v => ih (Q.children (d+1) v).1) d

/-- The union of the kinky handles above the root port `a` (one component of Freedman's `T_{2–(m+2)}`). -/
def branchSet (Q : LevelTree) (m : ℕ) (a : PortIndex Q 0) : Set (Stage Q (m+1)) :=
  ⋃ d : Fin (m+1), ⋃ v : Vertex Q (d.val+1), ⋃ _ : rootPortOf Q d.val v = a,
    range (blockIn Q (m+1) (d.val+1) (by omega) v)

/-- The tower above the root port `a`, as a pinned geometric tower with its smooth inclusion. -/
structure SubTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) where
  tree : LevelTree
  tower : GeometricTower tree m
  pin : BlockPin tower
  into : C(Stage tree m,Stage Q (m+1))
  embedding : IsEmbedding into
  range_eq : range into = branchSet Q m a
  smooth : letI := tower.smoothStage.charts; letI := G.smoothStage.charts; SmoothEmbedding4 into
  spine_eq : ∀ j : Fin (m+1),
    into '' lowerSpine tower.spines j = range into ∩ lowerSpine G.spines ⟨j.val+1,by omega⟩
  root_eq : into '' range (rootMark tree m) =
    range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1,k⟩) a.2))

/-- **B7a.** -/
def subTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ a : PortIndex Q 0, Nonempty (SubTower G a)

/-- A reembedding of `G` whose upper part is the union of given reembeddings of the sub-towers. -/
structure Graft {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m) where
  whole : Reembedding G (m+1)
  upper_eq : whole.into.into '' upperPart whole.tree (m+1) =
    ⋃ a, (P a).into '' range (J a).into.into

/-- **B7b.** "Set `T₁¹ = T₁⁰`" (F:1329), with the root block thinned (SPEC finding 4). -/
def graftTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a, Reembedding (P a).tower m)
      (j : ℕ) (hj : j ≤ m), (∀ a, (J a).AgreesUpTo j hj hj) →
      ∃ W : Graft G P J, W.whole.AgreesUpTo (j+1) (by omega) (by omega)

/-- **B7c.** Conclusions 2 and 3 of Theorem 4.2 for a graft of negligible three-stage reembeddings. -/
def graftPi1Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a) (J : ∀ a, Reembedding (P a).tower 2),
      (∀ a, (J a).AgreesUpTo 1 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 2 (by norm_num) (by norm_num) →
        W.whole.into.Negligible G.spines ∧ BasedImageContainment W.whole.into G.spines

/-! ## B8: the collars (F:1344–1378) -/

/-- The `(m+1)`-stage tower of an `(m+2)`-stage tower with a compatible smooth structure. -/
structure RestrictedTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) where
  tower : GeometricTower Q m
  spines_eq : tower.spines = restrictSpines (Nat.le_succ m) G.spines
  smooth : letI := tower.smoothStage.charts; letI := G.smoothStage.charts
    SmoothEmbedding4 (stageMap Q (Nat.le_succ m))

/-- **B8a.** -/
def restrictTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G → Nonempty (RestrictedTower G)

/-- **B8s.** Theorem 4.2 together with the embedded shadow annuli of its collar (strong agreement). -/
def embeddedShadowStrong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∃ R : Reembedding G 3, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines ∧
      BasedImageContainment R.into G.spines ∧ Nonempty (EmbeddedShadowCollar R.into 3 le_rfl)

/-- **B8c.** Correction of the shadow annuli in ONE collar (F:1369–1378): same internal tower, same shadows. -/
def collarCorrectionTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      BlockPin G' → I.IsSmooth G.smoothStage G'.smoothStage →
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) → I.Negligible G.spines →
      BasedImageContainment I G.spines → ∀ S : EmbeddedShadowCollar I 3 le_rfl,
        ∃ C : ImmersedCleanCollar G.smoothStage I, C.shadows = S

/-- The clean configuration of one collar with strong agreement. -/
def cleanCollarStrong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∃ R : Reembedding G 3, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines ∧
      BasedImageContainment R.into G.spines ∧ Nonempty (ImmersedCleanCollar G.smoothStage R.into)

/-- A corrected collar of `I' : T' ⊂ Q'` whose annuli are indexed by the fifth-stage ports of the ORIGINAL
tree `Q`; `p` sends an original port to the persisting port of `Q'`.  Field types follow
`R2.ImmersedCleanCollar`; the ends of the annuli lie on the two boundaries of the collar. -/
structure PortCollar {Q' T' : LevelTree} (S' : SmoothStage Q' 3) (I' : InternalTower Q' 3 T' 3)
    (Q : LevelTree) (p : PortIndex Q 3 → PortIndex Q' 3) where
  charts : OrientedCharts FourSpace (Handle Q')
  compatible : RootChartsCompatible S' charts
  annulus : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q' 3)
  extension : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × ℝ,Handle Q')
  extension_eq : ∀ a z (t : unitInterval), extension a (z,(t : ℝ)) = (annulus a (z,t)).val
  immersion : ∀ a, ImmersedSurface (identityAmbient charts) (extension a)
  regular : ∀ a, annulusStrip Q a ⊆ (immersion a).source.regular
  in_collar : ∀ a, range (annulus a) ⊆ closedCollar I'
  top_mem : ∀ a z, annulus a (z,1) ∈ physicalBoundary Q' 3
  bottom_mem : ∀ a z, annulus a (z,0) ∈ I'.into '' physicalBoundary T' 3
  torus_immersion : ∀ a : PortIndex Q 3, ImmersedSurface (identityAmbient charts)
    ((rootIn Q' 3).comp (distinguishedTorus Q' 3 3 le_rfl (p a).1 (p a).2))
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  incidence : ∀ a, TransverseSingleOn (immersion a) (torus_immersion a) (annulusStrip Q a) univ
  other_torus : ∀ a b, a ≠ b →
    Disjoint (range (annulus a)) (range (distinguishedTorus Q' 3 3 le_rfl (p b).1 (p b).2))
  disjoint : ∀ a b, a ≠ b → Disjoint (range (annulus a)) (range (annulus b))
  sphere : PortIndex Q 3 → C(CylinderSphere,Stage Q' 3)
  sphere_collar : ∀ a, range (sphere a) ⊆ closedCollar I'
  sphere_immersion : ∀ a, ImmersedSurface (identityAmbient charts) ((rootIn Q' 3).comp (sphere a))
  sphere_regular : ∀ a, (sphere_immersion a).source.regular = univ
  geometric_dual : ∀ a, TransverseSingleOn (sphere_immersion a) (immersion a) univ (annulusStrip Q a)
  other_annulus : ∀ a b, a ≠ b → Disjoint (range (sphere a)) (range (annulus b))
  negligible_union : AnnulusUnionNegligible {x : I'.Outside | ∃ a, x.val ∈ range (annulus a)}

/-- The chain `T^{w+1} ⊂ … ⊂ T¹ ⊂ T⁰` of F:1344–1350 with its `w+1` corrected collars.
`stage j` is `T^{j+1}` inside `T⁰`; `step j` is `T^{j+2} ⊂ T^{j+1}`. -/
structure CollarChain {Q : LevelTree} (G : GeometricTower Q 3) (w : ℕ) where
  stage : Fin (w+1) → Reembedding G 3
  first_agrees : (stage 0).AgreesUpTo 2 (by norm_num) (by norm_num)
  first_negligible : (stage 0).into.Negligible G.spines
  first_based : BasedImageContainment (stage 0).into G.spines
  first_collar : ImmersedCleanCollar G.smoothStage (stage 0).into
  step : ∀ j : Fin w, InternalTower (stage j.castSucc).tree 3 (stage j.succ).tree 3
  step_comp : ∀ (j : Fin w) x,
    (stage j.succ).into.into x = (stage j.castSucc).into.into ((step j).into x)
  step_smooth : ∀ j : Fin w,
    (step j).IsSmooth (stage j.castSucc).tower.smoothStage (stage j.succ).tower.smoothStage
  step_agrees : ∀ (j : Fin w) (i : ℕ) (hi : i ≤ 2),
    (step j).Agreement (stage j.castSucc).tower.spines (stage j.succ).tower.spines i
      (hi.trans (by norm_num)) (hi.trans (by norm_num))
  step_negligible : ∀ j : Fin w, (step j).Negligible (stage j.castSucc).tower.spines
  step_based : ∀ j : Fin w, BasedImageContainment (step j) (stage j.castSucc).tower.spines
  port : ∀ j : Fin w, PortIndex Q 3 → PortIndex (stage j.castSucc).tree 3
  port_injective : ∀ j, Function.Injective (port j)
  later : ∀ j : Fin w, PortCollar (stage j.castSucc).tower.smoothStage (step j) Q (port j)
  annulus : Fin (w+1) → ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q 3)
  annulus_zero : ∀ a, annulus 0 a = (first_collar.annuli a).annulus
  annulus_succ : ∀ (j : Fin w) a q,
    annulus j.succ a q = (stage j.castSucc).into.into ((later j).annulus a q)
  matched : ∀ (j : Fin w) a z, annulus j.succ a (z,1) = annulus j.castSucc a (z,0)

/-- **B8 (step).** One more application of Theorem 4.2 with its corrected collar. -/
def collarChainStepTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → ∀ w : ℕ,
    Nonempty (CollarChain G w) → Nonempty (CollarChain G (w+1))

/-- **B8.** -/
def collarChainTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → ∀ w : ℕ, Nonempty (CollarChain G w)

/-! ## B9, B10: the triangular stage and the Addendum to Theorem 3.2 (F:1379–1471, F:1195–1202) -/

/-- Freedman's `w = m + Σ nᵢ` (F:1341–1344) for the fifth layer. -/
def collarCount (Q : LevelTree) : ℕ :=
  Fintype.card (Vertex Q 4) + ∑ v : Vertex Q 4, Q.kinkCount 4 v

/-- Freedman's `V₅¹ = nbd(T₄^w ∪ δ¹ ∪ … ∪ δ^{m+s})` (F:1441–1446) by the properties that are used. -/
structure TriangularStage {Q : LevelTree} (G : GeometricTower Q 4) (G₃ : RestrictedTower (m := 3) G) where
  carrier : Set (Stage Q 4)
  compact : IsCompact carrier
  charts : ChartedSpace (EuclideanHalfSpace 4) ↥carrier
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ ↥carrier
  smooth : letI := charts; letI := G.smoothStage.charts
    SmoothEmbedding4 (Subtype.val : ↥carrier → Stage Q 4)
  spine_mem : lowerSpine G.spines 2 ⊆ carrier
  null : ∀ (x : Stage Q 4) (γ : Path x x), range γ ⊆ carrier → γ.Homotopic (Path.refl x)
  inner : Reembedding G₃.tower 3
  inner_agrees : inner.AgreesUpTo 2 (by norm_num) (by norm_num)
  inner_mem : stageMap Q (Nat.le_succ 3) '' range inner.into.into ⊆ carrier
  core_mem : lowerSpine G.spines 0 ⊆ stageMap Q (Nat.le_succ 3) '' range inner.into.into
  outside_connected : PathConnectedSpace ↥(carrier \ (stageMap Q (Nat.le_succ 3) '' range inner.into.into))
  outside_bijective : ∀ x, Function.Bijective (FundamentalGroup.map (diffInclusion carrier core_mem) x)
  upper_null : ∀ (x : ↥(carrier \ lowerSpine G.spines 0)) (γ : Path x x),
    (∀ t, (γ t).val ∈ stageMap Q (Nat.le_succ 3) '' (inner.into.into '' upperPart inner.tree 3)) →
      γ.Homotopic (Path.refl x)

/-- **B9.** From the collar chain to the triangular stage around its last tower. -/
def triangularStageTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G → ∀ G₃ : RestrictedTower (m := 3) G,
    ∀ C : CollarChain G₃.tower (collarCount Q),
      ∃ V : TriangularStage G G₃, V.inner = C.stage (Fin.last _)

/-- **B10 (five stages).** Addendum to Theorem 3.2 inside `V − C₁`; `T₅¹ = T₁⁰ ∪ T₂₋₅` (F:1453–1456). -/
def addendumFiveTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G → ∀ (G₃ : RestrictedTower (m := 3) G)
    (V : TriangularStage G G₃),
      ∃ R : Reembedding G 4, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
        R.into.Negligible G.spines ∧ range R.into.into ⊆ V.carrier

/-- **B10 (seven stages).** Addendum to Theorem 3.2 with `M = T₆⁰ − nbd C₁₋₂` (F:1472–1482). -/
def addendumSevenTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), BlockPin G →
    ∀ (P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a) (J : ∀ a, Reembedding (P a).tower 4),
      (∀ a, (J a).AgreesUpTo 2 (by norm_num) (by norm_num)) →
      (∀ a, (J a).into.Negligible (P a).tower.spines) → (∀ a, (J a).into.Nullity) →
      ∀ W : Graft G P J, W.whole.AgreesUpTo 3 (by norm_num) (by norm_num) →
        ∃ R : Reembedding G 6, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
          R.into.Negligible G.spines

/-! ## Terminal reduction (review item 5; prose in revision 2) -/

/-- `GeometricTower` without the positivity of the visible kink counts. -/
structure TerminalTower (T : LevelTree) (m : ℕ) where
  calibration : CorrectedCalibration
  spines : Spines T m
  smoothStage : SmoothStage T m

def TerminalTower.Pin {T : LevelTree} {m : ℕ} (G : TerminalTower T m) : Prop :=
  ∀ d v, G.spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)

def toTerminal {T : LevelTree} {m : ℕ} (G : GeometricTower T m) : TerminalTower T m :=
  ⟨G.calibration,G.spines,G.smoothStage⟩

structure TerminalReembedding {Q : LevelTree} {m : ℕ} (G : TerminalTower Q m) (n : ℕ) where
  tree : LevelTree
  tower : TerminalTower tree n
  pin : tower.Pin
  into : InternalTower Q m tree n
  smooth : into.IsSmooth G.smoothStage tower.smoothStage

def TerminalReembedding.AgreesUpTo {Q : LevelTree} {m n : ℕ} {G : TerminalTower Q m}
    (R : TerminalReembedding G n) (j : ℕ) (hm : j ≤ m) (hn : j ≤ n) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ j), R.into.Agreement G.spines R.tower.spines i (hi.trans hm) (hi.trans hn)

def theorem41Terminal : Prop :=
  ∀ (Q : LevelTree) (G : TerminalTower Q 2), G.Pin →
    ∃ R : TerminalReembedding G 2, R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧
      R.into.Negligible G.spines

def theorem42Terminal : Prop :=
  ∀ (Q : LevelTree) (G : TerminalTower Q 3), G.Pin →
    ∃ R : TerminalReembedding G 3, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
      R.into.Negligible G.spines ∧ BasedImageContainment R.into G.spines

def theorem43Terminal : Prop :=
  ∀ (Q : LevelTree) (G : TerminalTower Q 4), G.Pin →
    ∃ R : TerminalReembedding G 4, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
      R.into.Negligible G.spines ∧ R.into.Nullity

def theorem44Terminal : Prop :=
  ∀ (Q : LevelTree) (G : TerminalTower Q 5), G.Pin →
    ∃ R : TerminalReembedding G 6, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
      R.into.Negligible G.spines

/-- **`TerminalRow4Reduction`** as a Prop. OPEN; see SPEC §1.8 for what a proof must contain. -/
def terminalRow4Reduction : Prop :=
  theorem41Strong ∧ theorem42Strong ∧ theorem43Strong ∧ theorem44Strong →
    theorem41Terminal ∧ theorem42Terminal ∧ theorem43Terminal ∧ theorem44Terminal

end Poincare4D.Row4Design
