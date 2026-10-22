import ThreeStageMeridian

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP1b frozen target: source faithfulness of the low spine

The frozen `cp1Target` (`fc2b4231c`, proved `5c5c460f3`) proves endpoint, avoidance and containment
facts. By itself it does NOT identify `lowSpine` with Freedman's `C₁₋₂`, the cores together with the
attachment mapping cylinders (p. 385). Spec `d5b298f2b` and review `239bb994f` ask for that
identification. The old target and its receipts are unchanged. This separate target states it.

**The standard spine model** (`SpineModel T`) is defined independently of the evaluation map. It is
the adjunction space of the cylinders `Σ w, I × S¹_w` onto the base `rootCore ⊔ Σ w, coreImage T 1 w`
along two ORIGINAL maps:
- the bottom circle `(w, 1, z)` goes to the SDR endpoint `p_w z = attachCylinder T w (1, z)` in the
  root core. This is the standard mapping-cylinder relation of `p`;
- the top circle `(w, 0, z)` goes to the second-stage core boundary `blockIn T 1 w (coreDisk z)`.

Its relation is the standard mapping-cylinder/attaching relation. It is not the kernel of the output
map. `spineEval T` evaluates each piece by its actual map.

**Frozen statement `cp1bTarget`.**
1. Joint injectivity before the bottom, across ALL depth-1 vertices: equal cylinder points with
   `t, t' < 1` have equal `(w, t, z)`. All depth-1 vertices share the single root parent
   (`width 0 = 1`), so there is no distinct-parent case at this depth.
2. Cylinders of distinct vertices are disjoint, bottoms included.
3. A cylinder point lies in the root core exactly at `t = 1`.
4. A cylinder point lies in a second-stage core exactly at its own top (`w' = w`, `t = 0`).
5. The root core is disjoint from every second-stage core, and distinct second-stage cores are
   disjoint.
6. `spineEval T` is a closed embedding with range exactly `lowSpine T`. So `lowSpine` IS the
   standard two-stage core/mapping-cylinder spine, up to homeomorphism, with every piece mapped by
   its original map.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The parametrized boundary circles of all second-stage cores. -/
abbrev Circles (T : LevelTree) := Σ w : Vertex T 1, ChildCircle T w

/-- The parametrized attachment cylinders. -/
abbrev Cylinders (T : LevelTree) := Σ w : Vertex T 1, I × ChildCircle T w

/-- The original first-stage core image. -/
abbrev rootCore (T : LevelTree) : Set (BlockUnion T) := ⋃ u : Vertex T 0, coreImage T 0 u

/-- The base of the spine model: the root core and all second-stage cores. -/
abbrev SpineBase (T : LevelTree) := ↥(rootCore T) ⊕ (Σ w : Vertex T 1, ↥(coreImage T 1 w))

/-- Bottom circles go to `t = 1`, top circles to `t = 0`. -/
def spineIncl (T : LevelTree) : Circles T ⊕ Circles T → Cylinders T
  | Sum.inl c => ⟨c.1, (1, c.2)⟩
  | Sum.inr c => ⟨c.1, (0, c.2)⟩

/-- Bottom: the SDR endpoint `p_w` into the root core. Top: the second-stage core boundary. -/
def spineGlue (T : LevelTree) : Circles T ⊕ Circles T → SpineBase T
  | Sum.inl c => Sum.inl ⟨attachCylinder T c.1 (1, c.2),
      mem_iUnion.mpr ⟨parentOf T c.1, attachCylinder_one T c.1 c.2⟩⟩
  | Sum.inr c => Sum.inr ⟨c.1, ⟨blockIn T 1 c.1 (FiniteKinkCore.coreDisk (T.sign 1 c.1)
      ⟨(c.2 : Plane), sphere_subset_closedBall c.2.2⟩), _, ⟨_, rfl⟩, rfl⟩⟩

/-- The standard two-stage spine model: the mapping cylinders of `p` with the second-stage cores on
top. -/
abbrev SpineModel (T : LevelTree) := AdjunctionSpace (spineIncl T) (spineGlue T)

/-- Evaluation of a representative by the original map of its piece. -/
def spineRep (T : LevelTree) : Cylinders T ⊕ SpineBase T → BlockUnion T :=
  Sum.elim (fun c => attachCylinder T c.1 c.2) (Sum.elim Subtype.val (fun x => x.2.val))

theorem spineRep_rel (T : LevelTree) (x y : Cylinders T ⊕ SpineBase T)
    (h : adjunctionRel (spineIncl T) (spineGlue T) x y) : spineRep T x = spineRep T y := by
  have key : ∀ a : Circles T ⊕ Circles T,
      spineRep T (Sum.inl (spineIncl T a)) = spineRep T (Sum.inr (spineGlue T a)) := by
    rintro (c | c)
    · rfl
    · exact attachCylinder_zero T c.1 c.2
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact key a
  · exact (key a).symm

/-- The evaluation of the spine model in the actual quotient. -/
def spineEval (T : LevelTree) : SpineModel T → BlockUnion T :=
  Quot.lift (spineRep T) (spineRep_rel T)

/-- **CP1b frozen target.** -/
def cp1bTarget : Prop :=
  ∀ T : LevelTree,
    (∀ (w w' : Vertex T 1) (t t' : I) (z : ChildCircle T w) (z' : ChildCircle T w'),
      (t : ℝ) < 1 → (t' : ℝ) < 1 → attachCylinder T w (t, z) = attachCylinder T w' (t', z') →
      (⟨w, (t, z)⟩ : Cylinders T) = ⟨w', (t', z')⟩) ∧
    (∀ w w' : Vertex T 1, w ≠ w' →
      Disjoint (range (attachCylinder T w)) (range (attachCylinder T w'))) ∧
    (∀ (w : Vertex T 1) (t : I) (z : ChildCircle T w),
      attachCylinder T w (t, z) ∈ rootCore T ↔ (t : ℝ) = 1) ∧
    (∀ (w : Vertex T 1) (t : I) (z : ChildCircle T w) (w' : Vertex T 1),
      attachCylinder T w (t, z) ∈ coreImage T 1 w' ↔ w' = w ∧ (t : ℝ) = 0) ∧
    (∀ w : Vertex T 1, Disjoint (rootCore T) (coreImage T 1 w)) ∧
    (∀ w w' : Vertex T 1, w ≠ w' → Disjoint (coreImage T 1 w) (coreImage T 1 w')) ∧
    IsClosedEmbedding (spineEval T) ∧ range (spineEval T) = lowSpine T

end Poincare4D.ThreeStageMeridian

#print Poincare4D.ThreeStageMeridian.cp1bTarget
#print Poincare4D.ThreeStageMeridian.spineGlue
