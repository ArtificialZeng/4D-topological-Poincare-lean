import Poincare4D.CWLimitPasting
import PoincareLib.Topology.CWComplex.Construction.CWRelativeHomotopy
import PoincareLib.Topology.CWComplex.Construction.CWHomotopyPasting

/-! Maps from actual arbitrary-dimensional CW complexes to a path-connected
space with all positive homotopy groups trivial are null-homotopic. The
homotopies on successive skeleta agree exactly. The final infinite pasting is
proved by the actual weak topology on characteristic disks, after currying
into continuous paths. No CW structure on a benchmark puncture is assumed. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped Topology unitInterval ContinuousMap

namespace Poincare4D.CWNullHomotopy

open _root_.Topology.RelCWComplex

universe u v

theorem homotopic_const
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y]
    (C : Set X) [_root_.Topology.CWComplex C]
    (hpi : ∀ (n : ℕ), 1 ≤ n → ∀ y : Y, Subsingleton (HomotopyGroup.Pi n Y y))
    (f : C(C, Y)) (y0 : Y) : f.Homotopic (ContinuousMap.const C y0) := by
  classical
  let S (n : ℕ) := ↥(skeletonLT C (n : ℕ∞))
  let fn (n : ℕ) : C(S n, Y) :=
    f.comp ⟨fun x => ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let gn (n : ℕ) : C(S n, Y) := ContinuousMap.const _ y0
  have empty0 (x : S 0) : False := by
    have hx := x.property
    change x.val ∈ (skeletonLT C 0 : Set X) at hx
    rw [_root_.Topology.CWComplex.skeletonLT_zero_eq_empty] at hx
    exact hx
  let initial : (fn 0).Homotopy (gn 0) :=
    { toContinuousMap := ContinuousMap.const _ y0
      map_zero_left := fun x => (empty0 x).elim
      map_one_left := fun x => (empty0 x).elim }
  have step (n : ℕ) (H : (fn n).Homotopy (gn n)) :
      ∃ K : (fn (n + 1)).Homotopy (gn (n + 1)),
        ∀ (t : unitInterval) (x : S n),
          K (t, ⟨x.val, skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.property⟩) = H (t, x) := by
    cases n with
    | zero =>
      let c (j : cell C 0) : C :=
        ⟨map 0 j 0, closedCell_subset_complex 0 j ⟨0, by simp, rfl⟩⟩
      let path (j : cell C 0) : Path (f (c j)) y0 := PathConnectedSpace.somePath _ _
      let G (j : cell C 0) : C(unitInterval × closedBall (0 : Fin 0 → ℝ) 1, Y) :=
        (path j).toContinuousMap.comp ContinuousMap.fst
      have hG0 (j : cell C 0) (z : closedBall (0 : Fin 0 → ℝ) 1) :
          G j (0, z) = fn 1 ⟨map 0 j z,
            closedCell_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩⟩ := by
        change path j 0 = f ⟨map 0 j z, _⟩
        rw [(path j).source]
        exact congrArg f (Subtype.ext (congrArg (map 0 j) (Subsingleton.elim _ _)))
      have hG1 (j : cell C 0) (z : closedBall (0 : Fin 0 → ℝ) 1) :
          G j (1, z) = gn 1 ⟨map 0 j z,
            closedCell_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩⟩ := (path j).target
      have hGside (j : cell C 0) (t : unitInterval) (z : sphere (0 : Fin 0 → ℝ) 1) :
          G j (t, ⟨z.val, sphere_subset_closedBall z.property⟩) =
            H (t, ⟨map 0 j z, cellFrontier_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩⟩) := by
        have hs : sphere (0 : Fin 0 → ℝ) 1 = ∅ := sphere_eq_empty_of_subsingleton one_ne_zero
        rw [hs] at z
        exact z.property.elim
      obtain ⟨K, hK⟩ := Poincare.Topology.exists_cw_skeleton_homotopy_pasting
        C (∅ : Set X) 0 (fn 1) (gn 1) H.toContinuousMap
        (fun x => H.apply_zero x) (fun x => H.apply_one x) G hG0 hG1 hGside
      exact ⟨K, hK⟩
    | succ n =>
      obtain ⟨K, hK0, hK1, hKold⟩ := Poincare.Topology.exists_cw_skeleton_relative_homotopy
        C (∅ : Set X) n (hpi (n + 1) (by omega)) (fn (n + 2)) (gn (n + 2))
        H.toContinuousMap (fun x => H.apply_zero x) (fun x => H.apply_one x)
      exact ⟨{ toContinuousMap := K, map_zero_left := hK0, map_one_left := hK1 }, hKold⟩
  choose next hnext using step
  let H : ∀ n : ℕ, (fn n).Homotopy (gn n) :=
    Nat.rec initial (fun n K => next n K)
  let K (n : ℕ) : C(S n, C(unitInterval, Y)) :=
    ContinuousMap.curry ((H n).toContinuousMap.comp
      (Homeomorph.prodComm (S n) unitInterval : C(_, _)))
  have hK (n : ℕ) (x : S n) :
      K (n + 1) ⟨x.val, skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.property⟩ = K n x := by
    ext t
    exact hnext n (H n) t x
  obtain ⟨L, hL⟩ := Poincare4D.CWLimitPasting.exists_limit C (∅ : Set X) K hK
  let T : C(unitInterval × C, Y) :=
    L.uncurry.comp (Homeomorph.prodComm unitInterval C : C(_, _))
  have hvalue (t : unitInterval) (x : C) (n : ℕ) (hx : x.val ∈ skeletonLT C (n : ℕ∞)) :
      T (t, x) = H n (t, ⟨x.val, hx⟩) :=
    congrArg (fun q : C(unitInterval, Y) => q t) (hL n ⟨x.val, hx⟩)
  have hcover (x : C) : ∃ n : ℕ, x.val ∈ skeletonLT C (n : ℕ∞) := by
    apply Set.mem_iUnion.mp
    rw [iUnion_skeletonLT_eq_complex]
    exact x.property
  refine ⟨{ toContinuousMap := T, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    obtain ⟨n, hn⟩ := hcover x
    exact (hvalue 0 x n hn).trans ((H n).apply_zero ⟨x.val, hn⟩)
  · intro x
    obtain ⟨n, hn⟩ := hcover x
    exact (hvalue 1 x n hn).trans ((H n).apply_one ⟨x.val, hn⟩)

theorem nullhomotopic
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y]
    (C : Set X) [_root_.Topology.CWComplex C]
    (hpi : ∀ (n : ℕ), 1 ≤ n → ∀ y : Y, Subsingleton (HomotopyGroup.Pi n Y y))
    (f : C(C, Y)) : f.Nullhomotopic :=
  ⟨Classical.choice inferInstance, homotopic_const C hpi f _⟩

end Poincare4D.CWNullHomotopy
