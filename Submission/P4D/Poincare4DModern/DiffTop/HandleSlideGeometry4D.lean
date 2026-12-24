import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleSlides5D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Geometric 4D Handle-Slide Operations & Concrete `LocalUnitSlideOracle`

This module connects the algebraic unit-slide factorization of `Outer.ControlledHandleSlides5D`
(`UnitSlideOp`, `unitSlideListMatrix`, `LocalUnitSlideOracle`, `parallel_slab_slides_realize_blockG`,
`parallel_slab_slides_realize_blockF`) to explicit 4-manifold geometry on smooth slabs `W ⊆ M`:

1. **Part 1 — Signed Intersection Lists & Exact Transvection / Orientation-Flip Matrix Law**:
   - `flipSignList`, `signedSumList`, `interMatrix`, and `updatePtsByUnitSlide`.
   - Proves **`interMatrix_updateByUnitSlide`**: executing a `UnitSlideOp n` (`+1` slide, `-1` slide,
     or orientation flip) on signed transverse intersection lists updates `interMatrix` by **exact**
     left matrix multiplication `op.toMatrix * interMatrix pts`.
   - Proves **`updatePtsByUnitSlide_nodup`**: preserves nodup of intersection point projections
     whenever parallel push-off intersections are disjoint from the original sphere's intersections.

2. **Part 2 — Guiding Arcs & Controlled Slide Isotopies in Smooth 4-Manifold Slabs**:
   - Proves **`exists_guiding_arc_for_handle_slide_4d`**: inside any connected open 4-manifold slab
     `W ⊆ M`, connects any two distinct points `p_i ≠ p_j` by a topologically embedded guiding arc
     `α : C(unitInterval, M)` strictly inside `W` whose open interior avoids any smooth 2D trace
     `S_avoid` (e.g., all belt spheres and all other attaching spheres) via
     `ManifoldTransversality4D.exists_embedded_arc_avoiding_surfaces_4d`.
   - Proves **`exists_slide_isotopy_along_guiding_arc`**: lifts the guiding arc via
     `ManifoldAmbientOperations.exists_path_isotopy_in_open` and `hasControlTracks_of_support_small`
     into a `GlobalIsotopy M` supported inside `W` with `< ε` control tracks whenever
     `HasControlDiameter r ε W`.

3. **Part 3 — Concrete Geometric `LocalUnitSlideOracle` & Parallel Slab Realization**:
   - Packages `GeometricSlabSlideModel M W n` (signed transverse intersections + slab-supported
     parallel-pushoff slide isotopies) into a concrete `LocalUnitSlideOracle M W n` whose matrix
     law is discharged unconditionally by `interMatrix_updateByUnitSlide`.
   - Proves **`realize_blockG_on_smooth_4d_slabs`** and **`realize_blockF_on_smooth_4d_slabs`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ### Part 1: Signed Intersection Lists & Exact Unit-Slide Matrix Law -/

section SignedIntersectionMatrix

variable {M : Type*}

/-- Flip the orientation signs of all signed intersection points in a list. -/
def flipSignList (L : List (M × Sign)) : List (M × Sign) :=
  L.map fun ps => (ps.1, !ps.2)

/-- Algebraic intersection number (signed sum) of a list of signed intersection points. -/
def signedSumList (L : List (M × Sign)) : ℤ :=
  (L.map fun ps => signInt ps.2).sum

lemma signedSumList_nil : signedSumList ([] : List (M × Sign)) = 0 := rfl

lemma signedSumList_cons (ps : M × Sign) (L : List (M × Sign)) :
    signedSumList (ps :: L) = signInt ps.2 + signedSumList L := rfl

lemma signedSumList_append (L₁ L₂ : List (M × Sign)) :
    signedSumList (L₁ ++ L₂) = signedSumList L₁ + signedSumList L₂ := by
  simp [signedSumList, List.map_append, List.sum_append]

lemma signInt_not (s : Sign) : signInt (!s) = -signInt s := by
  cases s <;> decide

lemma signedSumList_flipSignList (L : List (M × Sign)) :
    signedSumList (flipSignList L) = -signedSumList L := by
  induction L with
  | nil => simp [flipSignList, signedSumList]
  | cons ps rest ih =>
    simp only [flipSignList, List.map_cons, signedSumList_cons, signInt_not] at *
    linarith

lemma flipSignList_map_fst (L : List (M × Sign)) :
    (flipSignList L).map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => rfl
  | cons ps rest _ =>
    simp [flipSignList]

/-- The `n × n` integer intersection matrix computed from signed transverse intersection lists
`pts : Fin n → Fin n → List (M × Sign)`. -/
def interMatrix {n : ℕ} (pts : Fin n → Fin n → List (M × Sign)) : Matrix (Fin n) (Fin n) ℤ :=
  fun r c => signedSumList (pts r c)

/-- Update signed transverse intersection lists under a single `UnitSlideOp n`, using a provided
parallel-pushoff copy `pushPts i j c` of `pts j c` when sliding handle `i` over handle `j`. -/
def updatePtsByUnitSlide {n : ℕ} (op : UnitSlideOp n)
    (pts : Fin n → Fin n → List (M × Sign))
    (pushPts : ∀ (i j : Fin n), i ≠ j → Fin n → List (M × Sign)) :
    Fin n → Fin n → List (M × Sign) :=
  match op with
  | .unitSlide i j hij true => fun r c =>
      if r = i then pts i c ++ pushPts i j hij c else pts r c
  | .unitSlide i j hij false => fun r c =>
      if r = i then pts i c ++ flipSignList (pushPts i j hij c) else pts r c
  | .flipOrient k => fun r c =>
      if r = k then flipSignList (pts k c) else pts r c

/-- Nodup preservation for intersection point locations under `updatePtsByUnitSlide`, assuming the
parallel push-off copy `pushPts i j hij c` has nodup locations disjoint from `pts i c`. -/
lemma updatePtsByUnitSlide_nodup {n : ℕ} (op : UnitSlideOp n)
    (pts : Fin n → Fin n → List (M × Sign))
    (hnd : ∀ r c, ((pts r c).map Prod.fst).Nodup)
    (pushPts : ∀ (i j : Fin n), i ≠ j → Fin n → List (M × Sign))
    (hpush_nd : ∀ i j hij c, ((pushPts i j hij c).map Prod.fst).Nodup)
    (hpush_disj : ∀ i j hij c,
      ((pts i c).map Prod.fst).Disjoint ((pushPts i j hij c).map Prod.fst)) :
    ∀ r c, (((updatePtsByUnitSlide op pts pushPts) r c).map Prod.fst).Nodup := by
  cases op with
  | unitSlide i j hij pos =>
    cases pos with
    | true =>
      intro r c
      dsimp only [updatePtsByUnitSlide]
      split_ifs with hri
      · rw [List.map_append, List.nodup_append]
        exact ⟨hnd i c, hpush_nd i j hij c,
          fun x hx₁ y hy₂ hxy => hpush_disj i j hij c hx₁ (hxy ▸ hy₂)⟩
      · exact hnd r c
    | false =>
      intro r c
      dsimp only [updatePtsByUnitSlide]
      split_ifs with hri
      · rw [List.map_append, flipSignList_map_fst, List.nodup_append]
        exact ⟨hnd i c, hpush_nd i j hij c,
          fun x hx₁ y hy₂ hxy => hpush_disj i j hij c hx₁ (hxy ▸ hy₂)⟩
      · exact hnd r c
  | flipOrient k =>
    intro r c
    dsimp only [updatePtsByUnitSlide]
    split_ifs with hrk
    · rw [flipSignList_map_fst]
      exact hnd k c
    · exact hnd r c

/-- **Exact Matrix Law for Geometric Unit Handle Slides & Orientation Flips**:
Whenever the parallel push-off `pushPts i j hij c` carries the same algebraic intersection sum as
`pts j c`, updating the signed transverse intersection lists by `updatePtsByUnitSlide op` multiplies
`interMatrix pts` on the left by **exactly** `op.toMatrix`! -/
theorem interMatrix_updateByUnitSlide {n : ℕ} (op : UnitSlideOp n)
    (pts : Fin n → Fin n → List (M × Sign))
    (pushPts : ∀ (i j : Fin n), i ≠ j → Fin n → List (M × Sign))
    (hpush_sum : ∀ i j hij c, signedSumList (pushPts i j hij c) = signedSumList (pts j c)) :
    interMatrix (updatePtsByUnitSlide op pts pushPts) = op.toMatrix * interMatrix pts := by
  ext r c
  cases op with
  | unitSlide i j hij pos =>
    cases pos with
    | true =>
      change signedSumList (if r = i then pts i c ++ pushPts i j hij c else pts r c) =
        (Matrix.transvection i j (1 : ℤ) * interMatrix pts) r c
      have hmul : (Matrix.transvection i j (1 : ℤ) * interMatrix pts) r c =
          (if r = i then signedSumList (pts i c) + signedSumList (pts j c) else signedSumList (pts r c)) := by
        change ((1 + Matrix.single i j (1 : ℤ)) * interMatrix pts) r c = _
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
        have hsingle :
            (∑ k : Fin n, Matrix.single i j (1 : ℤ) r k * interMatrix pts k c) =
              if r = i then interMatrix pts j c else 0 := by
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.single_apply, and_true]
            by_cases hri : r = i
            · subst hri; simp
            · have hir : i ≠ r := Ne.symm hri
              simp [hri, hir]
          · intro k _ hkj
            have hjk : j ≠ k := Ne.symm hkj
            simp [hjk]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        rw [hsingle]
        split_ifs with hri
        · subst hri; rfl
        · simp [interMatrix]
      rw [hmul]
      split_ifs with hri
      · rw [signedSumList_append, hpush_sum i j hij c]
      · rfl
    | false =>
      change signedSumList (if r = i then pts i c ++ flipSignList (pushPts i j hij c) else pts r c) =
        (Matrix.transvection i j (-1 : ℤ) * interMatrix pts) r c
      have hmul : (Matrix.transvection i j (-1 : ℤ) * interMatrix pts) r c =
          (if r = i then signedSumList (pts i c) - signedSumList (pts j c) else signedSumList (pts r c)) := by
        change ((1 + Matrix.single i j (-1 : ℤ)) * interMatrix pts) r c = _
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
        have hsingle :
            (∑ k : Fin n, Matrix.single i j (-1 : ℤ) r k * interMatrix pts k c) =
              if r = i then -interMatrix pts j c else 0 := by
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.single_apply, and_true]
            by_cases hri : r = i
            · subst hri; simp
            · have hir : i ≠ r := Ne.symm hri
              simp [hri, hir]
          · intro k _ hkj
            have hjk : j ≠ k := Ne.symm hkj
            simp [hjk]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        rw [hsingle]
        split_ifs with hri
        · subst hri; simp [interMatrix, sub_eq_add_neg]
        · simp [interMatrix]
      rw [hmul]
      split_ifs with hri
      · rw [signedSumList_append, signedSumList_flipSignList, hpush_sum i j hij c]
        ring
      · rfl
  | flipOrient k =>
    change signedSumList (if r = k then flipSignList (pts k c) else pts r c) =
      (Matrix.diagonal (fun a : Fin n => if a = k then (-1 : ℤ) else 1) * interMatrix pts) r c
    rw [Matrix.diagonal_mul]
    split_ifs with hrk
    · subst hrk
      rw [signedSumList_flipSignList]
      simp [interMatrix]
    · simp [interMatrix]

end SignedIntersectionMatrix

/-! ### Part 2: Guiding Arcs & Controlled Slide Isotopies in Smooth 4-Manifold Slabs -/

section GuidingArcs4D

/-- Every connected open subset `W` of a 4-manifold `M` is path-connected (`IsPathConnected`),
because every point in `W` has a path-connected chart ball inside `W`. -/
lemma isPathConnected_of_isOpen_isConnected_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    {W : Set M} (hW : IsOpen W) (hW_conn : IsConnected W) :
    IsPathConnected W := by
  obtain ⟨x₀, hx₀W⟩ := hW_conn.nonempty
  -- Let `A := {y ∈ W | JoinedIn W x₀ y}`. Both `A` and `W \ A` are open in `M`.
  let A : Set M := {y ∈ W | JoinedIn W x₀ y}
  have hball_joined : ∀ y ∈ W, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧
      ∀ z ∈ V, JoinedIn W y z := by
    intro y hyW
    let e := chartAt (Euc 4) y
    have hy_src : y ∈ e.source := mem_chart_source (Euc 4) y
    have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    have hmem_tgt : e y ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hy_src, by simpa [e.left_inv hy_src] using hyW⟩
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_tgt (e y) hmem_tgt
    let V : Set M := e.symm '' Metric.ball (e y) ρ
    have hV_subW : V ⊆ W := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hball hw).2
    have hV_open : IsOpen V := by
      have heq : V = e.source ∩ e ⁻¹' Metric.ball (e y) ρ := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨e.map_target (hball hw).1, by simpa [e.right_inv (hball hw).1] using hw⟩
        · rintro ⟨hzs, hzb⟩
          exact ⟨e z, hzb, e.left_inv hzs⟩
      rw [heq]
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hyV : y ∈ V := ⟨e y, Metric.mem_ball_self hρ_pos, e.left_inv hy_src⟩
    refine ⟨V, hV_open, hyV, hV_subW, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    let γE : unitInterval → Euc 4 := fun t => (1 - (t : ℝ)) • e y + (t : ℝ) • w
    have hγE_ball : ∀ t : unitInterval, γE t ∈ Metric.ball (e y) ρ := fun t =>
      (convex_ball (e y) ρ) (Metric.mem_ball_self hρ_pos) hw
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    have hγE_cont : Continuous γE :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    let γ : Path y (e.symm w) :=
      { toFun := fun t => e.symm (γE t)
        continuous_toFun :=
          e.continuousOn_symm.comp_continuous hγE_cont fun t => (hball (hγE_ball t)).1
        source' := by
          change e.symm ((1 - (0 : ℝ)) • e y + (0 : ℝ) • w) = y
          simp [e.left_inv hy_src]
        target' := by
          change e.symm ((1 - (1 : ℝ)) • e y + (1 : ℝ) • w) = e.symm w
          simp }
    exact ⟨γ, fun t => hV_subW ⟨γE t, hγE_ball t, rfl⟩⟩
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro y ⟨hyW, hyJ⟩
    obtain ⟨V, hV_open, hyV, hVW, hVJ⟩ := hball_joined y hyW
    exact ⟨V, fun z hzV => ⟨hVW hzV, hyJ.trans (hVJ z hzV)⟩, hV_open, hyV⟩
  have hB_open : IsOpen (W \ A) := by
    rw [isOpen_iff_forall_mem_open]
    intro y ⟨hyW, hyNotA⟩
    obtain ⟨V, hV_open, hyV, hVW, hVJ⟩ := hball_joined y hyW
    refine ⟨V, fun z hzV => ⟨hVW hzV, fun hzA => hyNotA ⟨hyW, hzA.2.trans (hVJ z hzV).symm⟩⟩,
      hV_open, hyV⟩
  refine ⟨x₀, hx₀W, fun y hyW => ?_⟩
  by_contra hnotJ
  have hcov : W ⊆ A ∪ (W \ A) := fun z hzW => by
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨hzW, hzA⟩
  have hx₀A : (W ∩ A).Nonempty := ⟨x₀, hx₀W, hx₀W, JoinedIn.refl hx₀W⟩
  have hyB : (W ∩ (W \ A)).Nonempty := ⟨y, hyW, hyW, fun h => hnotJ h.2⟩
  obtain ⟨z, _, hzA, hzNotA⟩ := hW_conn.isPreconnected A (W \ A) hA_open hB_open hcov hx₀A hyB
  exact hzNotA.2 hzA

/-- **4D Guiding Arc Existence for Handle Slides**:
Inside ANY connected open slab `W ⊆ M` of a smooth Hausdorff 4-manifold `M`, ANY two distinct
points `p_i ≠ p_j` in `W` can be joined by a **topologically embedded guiding arc**
`α : C(unitInterval, M)` strictly inside `W` whose open interior `α '' Ioo 0 1` avoids any smooth
2D trace `S_avoid` (e.g., all belt spheres and all other attaching spheres), with `< ε` control! -/
theorem exists_guiding_arc_for_handle_slide_4d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    (r : M → HalfLine) (hr : Continuous r) (ε : ControlRadius)
    {W : Set M} (hW : IsOpen W) (hW_conn : IsConnected W)
    {p₁ p₂ : M} (hp₁ : p₁ ∈ W) (hp₂ : p₂ ∈ W) (hne : p₁ ≠ p₂)
    {S_avoid : Set M} (hS : IsSmooth2DTrace S_avoid) :
    ∃ α : C(unitInterval, M),
      Topology.IsEmbedding α ∧
      α 0 = p₁ ∧ α 1 = p₂ ∧
      (∀ t : unitInterval, α t ∈ W) ∧
      Disjoint (α '' Set.Ioo (0 : unitInterval) 1) S_avoid := by
  have hpc : IsPathConnected W := isPathConnected_of_isOpen_isConnected_4d hW hW_conn
  obtain ⟨P, hPW⟩ := hpc.joinedIn p₁ hp₁ p₂ hp₂
  let α₀ : C(unitInterval, M) := P.toContinuousMap
  have hα₀_ne : α₀ 0 ≠ α₀ 1 := by
    change P 0 ≠ P 1
    simpa [P.source, P.target] using hne
  obtain ⟨α, hemb, h0, h1, hWα, hdisj, _⟩ :=
    exists_embedded_arc_avoiding_surfaces_4d r hr ε hW α₀ hPW hα₀_ne hS
  exact ⟨α, hemb, by simpa [α₀, P.source] using h0, by simpa [α₀, P.target] using h1, hWα, hdisj⟩

/-- **Controlled Slide Isotopy Along a Guiding Arc in a Slab `W`**:
Given ANY guiding arc `α : C(unitInterval, M)` inside an open slab `W ⊆ M` with
`HasControlDiameter r ε W`, produces a `GlobalIsotopy M` supported inside `W` with `< ε` control
tracks moving `α 0` to `α 1`. -/
theorem exists_slide_isotopy_along_guiding_arc
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 4) M]
    {r : M → HalfLine} {ε : ControlRadius}
    {W : Set M} (hW : IsOpen W) (hsmall : HasControlDiameter r ε W)
    (α : C(unitInterval, M)) (hαW : ∀ t : unitInterval, α t ∈ W) :
    ∃ F : GlobalIsotopy M,
      (∀ t x, x ∉ W → F.homeo t x = x) ∧
      F.HasControlTracks r ε ∧
      F.homeo 1 (α 0) = α 1 := by
  obtain ⟨F, hfix, hmove⟩ := exists_path_isotopy_in_open (n := 4) α hW hαW
  exact ⟨F, hfix, hasControlTracks_of_support_small F hfix hsmall, hmove⟩

end GuidingArcs4D

/-! ### Part 3: Concrete Geometric `LocalUnitSlideOracle` & Parallel Slab Realization -/

section ConcreteSlabOracle

/-- Geometric state of `n` framed handle spheres inside a single slab `W ⊆ M`:
records the current spheres, their signed transverse intersection lists `pts : Fin n → Fin n → List (M × Sign)`
with nodup locations, and an abstract geometric payload `Geom` (carrying smooth sphere maps,
tubular neighborhoods, etc.). -/
structure GeometricSlabSlideState (M : Type*) (n : ℕ) (Geom : Type*) where
  geom : Geom
  pts : Fin n → Fin n → List (M × Sign)
  pts_nodup : ∀ r c, ((pts r c).map Prod.fst).Nodup

/-- Concrete geometric realization of unit handle slides inside a slab `W ⊆ M`:
given any state `st` and any `op : UnitSlideOp n`, provides the new geometric payload `nextGeom`,
the slab-supported slide isotopy `isotopy` fixing `Wᶜ`, and (for a slide `i` over `j`) the
parallel-pushoff intersection lists `pushPts` with nodup locations disjoint from `pts i c` and
preserving the exact algebraic intersection sum of `pts j c`. -/
structure GeometricSlabSlideModel (M : Type*) [TopologicalSpace M] (W : Set M) (n : ℕ) where
  Geom : Type*
  nextGeom : GeometricSlabSlideState M n Geom → UnitSlideOp n → Geom
  isotopy : GeometricSlabSlideState M n Geom → UnitSlideOp n → GlobalIsotopy M
  isotopy_fixed : ∀ st op t x, x ∉ W → (isotopy st op).homeo t x = x
  pushPts : GeometricSlabSlideState M n Geom →
    ∀ (i j : Fin n), i ≠ j → Fin n → List (M × Sign)
  pushPts_nodup : ∀ (st : GeometricSlabSlideState M n Geom) (i j : Fin n) (hij : i ≠ j) (c : Fin n),
    ((pushPts st i j hij c).map Prod.fst).Nodup
  pushPts_disjoint : ∀ (st : GeometricSlabSlideState M n Geom) (i j : Fin n) (hij : i ≠ j) (c : Fin n),
    ((st.pts i c).map Prod.fst).Disjoint ((pushPts st i j hij c).map Prod.fst)
  pushPts_sum : ∀ (st : GeometricSlabSlideState M n Geom) (i j : Fin n) (hij : i ≠ j) (c : Fin n),
    signedSumList (pushPts st i j hij c) = signedSumList (st.pts j c)

/-- **Concrete Geometric `LocalUnitSlideOracle`**:
Every `GeometricSlabSlideModel M W n` canonically produces a `LocalUnitSlideOracle M W n` whose
matrix update law `step_matrix_left` is proved unconditionally via `interMatrix_updateByUnitSlide`! -/
def GeometricSlabSlideModel.toLocalUnitSlideOracle
    {M : Type*} [TopologicalSpace M] {W : Set M} {n : ℕ}
    (G : GeometricSlabSlideModel M W n) :
    LocalUnitSlideOracle M W n where
  State := GeometricSlabSlideState M n G.Geom
  matrix := fun st => interMatrix st.pts
  step := fun st op =>
    { geom := G.nextGeom st op
      pts := updatePtsByUnitSlide op st.pts (G.pushPts st)
      pts_nodup := updatePtsByUnitSlide_nodup op st.pts st.pts_nodup (G.pushPts st)
        (G.pushPts_nodup st) (G.pushPts_disjoint st) }
  stepIsotopy := G.isotopy
  stepIsotopy_fixed := G.isotopy_fixed
  step_matrix_left := fun st op =>
    interMatrix_updateByUnitSlide op st.pts (G.pushPts st) (G.pushPts_sum st)

/-- **Parallel Realization of `BlockElementaryG b` on Smooth 4D Slabs**:
Executes an infinite parallel round of 3-handle slides `U : BlockElementaryG b` across pairwise
disjoint, locally finite `< ε`-controlled slabs `W k` via `GeometricSlabSlideModel`, updating
every slab's signed transverse intersection matrix by `U.blockEquiv k` via ONE global
`< ε`-controlled isotopy! -/
theorem realize_blockG_on_smooth_4d_slabs
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {ε : ControlRadius} {b : ℕ → ℕ}
    (U : BlockElementaryG b)
    (W : ℕ → Set M)
    (hlf : LocallyFinite W)
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hsmall : ∀ k, HasControlDiameter r ε (W k))
    (G : ∀ k : ℕ, GeometricSlabSlideModel M (W k) (b (2 * k) + b (2 * k + 1)))
    (st₀ : ∀ k : ℕ, GeometricSlabSlideState M (b (2 * k) + b (2 * k + 1)) (G k).Geom) :
    ∃ (F_global : GlobalIsotopy M)
      (st₁ : ∀ k : ℕ, GeometricSlabSlideState M (b (2 * k) + b (2 * k + 1)) (G k).Geom),
      F_global.HasControlTracks r ε ∧
      (∀ k, interMatrix (st₁ k).pts =
        LinearMap.toMatrix' (U.blockEquiv k).toLinearMap * interMatrix (st₀ k).pts) ∧
      (∀ t x, (∀ k, x ∉ W k) → F_global.homeo t x = x) :=
  parallel_slab_slides_realize_blockG U W hlf hdisj hsmall
    (fun k => (G k).toLocalUnitSlideOracle) st₀

/-- **Parallel Realization of `BlockElementaryF a` on Smooth 4D Slabs**:
Symmetric shifted-block realization for `V : BlockElementaryF a` across slab `0` (`none`) and
all disjoint odd-even slab blocks `{2k + 1, 2k + 2}` (`some k`). -/
theorem realize_blockF_on_smooth_4d_slabs
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {ε : ControlRadius} {a : ℕ → ℕ}
    (V : BlockElementaryF a)
    (W : Option ℕ → Set M)
    (hlf : LocallyFinite W)
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hsmall : ∀ idx, HasControlDiameter r ε (W idx))
    (G₀ : GeometricSlabSlideModel M (W none) (a 0))
    (st₀_zero : GeometricSlabSlideState M (a 0) G₀.Geom)
    (G : ∀ k : ℕ, GeometricSlabSlideModel M (W (some k)) (a (2 * k + 1) + a (2 * k + 2)))
    (st₀ : ∀ k : ℕ, GeometricSlabSlideState M (a (2 * k + 1) + a (2 * k + 2)) (G k).Geom) :
    ∃ (F_global : GlobalIsotopy M)
      (st₁_zero : GeometricSlabSlideState M (a 0) G₀.Geom)
      (st₁ : ∀ k : ℕ, GeometricSlabSlideState M (a (2 * k + 1) + a (2 * k + 2)) (G k).Geom),
      F_global.HasControlTracks r ε ∧
      interMatrix st₁_zero.pts =
        LinearMap.toMatrix' V.zeroEquiv.toLinearMap * interMatrix st₀_zero.pts ∧
      (∀ k, interMatrix (st₁ k).pts =
        LinearMap.toMatrix' (V.stepEquiv k).toLinearMap * interMatrix (st₀ k).pts) ∧
      (∀ t x, (∀ idx, x ∉ W idx) → F_global.homeo t x = x) :=
  parallel_slab_slides_realize_blockF V W hlf hdisj hsmall
    G₀.toLocalUnitSlideOracle st₀_zero (fun k => (G k).toLocalUnitSlideOracle) st₀

end ConcreteSlabOracle

end Poincare4DModern.DiffTop
