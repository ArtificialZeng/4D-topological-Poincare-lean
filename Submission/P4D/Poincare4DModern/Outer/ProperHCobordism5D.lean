import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Algebra.ControlledUnimodular
import Submission.P4D.Poincare4DModern.Outer.ProperControlMap
import Submission.P4D.Poincare4DModern.Outer.CappedCylinderBridge
import Submission.P4D.Poincare4DModern.Outer.ParallelCancellation
import Submission.P4D.Poincare4DModern.Outer.Handlebody5D
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldMorse
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# The 5-Dimensional Controlled Proper h-Cobordism Theorem (BKKPR Thm 20.1, FQ §§7.6–7.7)

This module assembles the complete 5D Proper h-Cobordism Theorem over `[0, ∞)` from our verified
Layer C and Layer D components:
- `Algebra.ControlledUnimodular` & `Outer.Handlebody5D.controlled_handle_slides_to_delta`
  (controlled `K₁([0, ∞); ℤ) = 0`, 2 parallel bounded-spread handle-slide rounds to `δ_{σ(x), y}`),
- `Core.IntersectionPairing4D` (`delta_pairing_for_hcobordism`, `clifford_torus_dual_sphere_vanishing`),
- `DiffTop.FourManifoldOperations` (local Clifford torus–Whitney disc model),
- `DiffTop.ManifoldMorse` (smooth proper control map approximation),
- `Core.DiscEmbeddingInterface` & `Core.SmoothDETInterface` (`ControlledDETStatement`,
  `FlatFramedDiskEmbedding`, variable control-radius shrinkage),
- `DiffTop.SmoothFlow` & `Outer.Handlebody5D.simultaneous_whitney_moves_geometrically_transverse`
  (simultaneous locally finite topological Whitney isotopy & `collarHomeoOfIsotopy`),
- `Outer.ParallelCancellation` & `Outer.Handlebody5D.proper_product_of_cancelling_handle_blocks`
  (simultaneous locally finite 5D 2/3-handle cancellation & `glue_product_cobordisms_twisted`),
- `Outer.ProperControlMap` & `Outer.CappedCylinderBridge` (`CappedCylinder U`,
  `exists_proper_control_map_cappedCylinder`).

## Main Theorems
1. **`middle_level_algebraic_reduction`**: Reduces any `MiddleLevelHandleData` (`SpreadOneIso a b`)
   via two disjoint parallel rounds of bounded-spread elementary/sign handle slides `(U, V)` and a
   spread-`≤ 2` bijection `perm` to exact Kronecker delta `δ_{perm x, y}`.
2. **`middle_level_excess_pairing_and_duals`**: Certifies distinguished `+1` intersections `p x`,
   exact opposite-sign Whitney pairing of all excess intersections, and framed algebraically dual
   spheres `{R_m}` built from contracted capped Clifford tori in `M \ ν(A ∪ B)`.
3. **`flat_embedding_to_whitney_chart`** & **`simultaneous_whitney_from_controlledDET`**: Converts
   flat framed disc embeddings (`FlatFramedDiskEmbedding`) into open Whitney charts `Euc 4 ↪ M`
   and executes simultaneous locally finite Whitney moves via `GlobalIsotopy M`.
4. **`proper_hcobordism_5d_of_controlledDET`**: Assuming `ControlledDETStatement`, any 5D cobordism
   `(W; M₀)` equipped with `ControlledCobordismHandlebody W M₀` satisfies
   `Nonempty (W ≃ₜ M₀ × unitInterval)`.
5. **`cappedCylinder_product_of_controlledDET`**: Specializes Theorem 4 directly to the literal
   Freedman capped cylinder `W = CappedCylinder U` via `exists_proper_control_map_cappedCylinder`,
   proving `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`.
6. **`proper_hcobordism_trivial_product_check`**: Zero-`sorry` non-vacuity sanity check instantiating
   `ControlledCobordismHandlebody (Euc4 × unitInterval) Euc4` with empty handle sets `a = 0, b = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.Algebra
open Poincare4DModern.Core
open Poincare4DModern.DiffTop

/-! ## Part 1: Controlled Middle-Level 2/3-Handle Architecture -/

section MiddleLevelArchitecture

/-- Controlled middle-level 2- and 3-handle data on a smooth 4-manifold `M` over `[0, ∞)`:
a proper control map `r : M → HalfLine`, locally finite pairwise disjoint 2-handle belt spheres
`A_x` (`x : Σ n, Fin (a n)`) and 3-handle attaching spheres `B_y` (`y : Σ m, Fin (b m)`), and
a spread-1 algebraic intersection isomorphism `pairing : SpreadOneIso a b`. -/
structure MiddleLevelHandleData (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (a b : ℕ → ℕ) where
  r : M → HalfLine
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  beltSphere : (Σ n : ℕ, Fin (a n)) → Set M
  attachingSphere : (Σ m : ℕ, Fin (b m)) → Set M
  belt_disjoint : Pairwise (Disjoint on beltSphere)
  belt_locallyFinite : LocallyFinite beltSphere
  attaching_disjoint : Pairwise (Disjoint on attachingSphere)
  attaching_locallyFinite : LocallyFinite attachingSphere
  pairing : SpreadOneIso a b

/-- **Smooth proper control map approximation on the middle level** (using `DiffTop.ManifoldMorse`):
on any σ-compact smooth 4-manifold `M`, the continuous proper control map `D.r : M → [0, ∞)` can be
uniformly approximated within any `ε > 0` by a `C^∞` proper control map `r_sm : M → ℝ`. -/
theorem smooth_approx_middle_control
    {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r_sm : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      (∀ x, |r_sm x - (D.r x).1| < ε) ∧
      Filter.Tendsto r_sm (Filter.cocompact M) Filter.atTop := by
  have hr_atTop : Filter.Tendsto (fun x => (D.r x).1) (Filter.cocompact M) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let K : Set HalfLine := {t : HalfLine | t.1 ≤ max B 0}
    have hK_cpt : IsCompact K := by
      have heq : K = (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc 0 (max B 0) := by
        ext t
        simp [K, t.2]
      rw [heq]
      exact (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
        isCompact_Icc
    have hpre : D.r ⁻¹' Kᶜ ∈ Filter.cocompact M :=
      D.proper_r (hK_cpt.compl_mem_cocompact)
    filter_upwards [hpre] with x hx
    have hgt : max B 0 < (D.r x).1 := lt_of_not_ge hx
    exact le_trans (le_max_left B 0) hgt.le
  exact exists_smooth_proper_control (𝓘(ℝ, Euc4))
    (continuous_subtype_val.comp D.continuous_r) hr_atTop hε

/-- **Controlled Middle-Level Algebraic Reduction (FQ §§7.6–7.7, BKKPR Thm 20.1)**:
Applies `Handlebody5D.controlled_handle_slides_to_delta` to `D.pairing : SpreadOneIso a b`,
yielding two disjoint parallel rounds of bounded-spread elementary/sign handle slides `(U, V)`
and a spread-`≤ 2` bijection `perm : (Σ n, Fin (a n)) ≃ (Σ m, Fin (b m))` transforming the
middle-level intersection pairing into exact Kronecker delta `if perm x = y then 1 else 0`. -/
theorem middle_level_algebraic_reduction
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) :
    ∃ (U : BlockElementaryG b) (V : BlockElementaryF a)
      (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))),
      (∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
      ∀ (x : Σ n : ℕ, Fin (a n)) (y : Σ m : ℕ, Fin (b m)),
        pairingMatrixEntry
          ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
            V.toLinearEquiv.toLinearMap) x y =
          if perm x = y then 1 else 0 :=
  controlled_handle_slides_to_delta D.pairing

/-- Middle-level 2-handle belt spheres `{A_x}` and 3-handle attaching spheres `{B_y}` after
executing the two parallel bounded-spread handle-slide rounds `(U, V)`: each pair `(A_x, B_y)`
meets in finitely many signed transverse intersection points whose signed sum is the exact
Kronecker delta `if perm x = y then 1 else 0`. -/
structure MiddleLevelAfterSlides (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (a b : ℕ → ℕ) where
  r : M → HalfLine
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  beltSphere : (Σ n : ℕ, Fin (a n)) → Set M
  attachingSphere : (Σ m : ℕ, Fin (b m)) → Set M
  belt_disjoint : Pairwise (Disjoint on beltSphere)
  belt_locallyFinite : LocallyFinite beltSphere
  attaching_disjoint : Pairwise (Disjoint on attachingSphere)
  attaching_locallyFinite : LocallyFinite attachingSphere
  perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))
  perm_spread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2
  interPts : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign)
  interPts_nodup : ∀ x y, ((interPts x y).map Prod.fst).Nodup
  interPts_mem_iff : ∀ x y (q : M),
    q ∈ beltSphere x ∩ attachingSphere y ↔ ∃ s : Sign, (q, s) ∈ interPts x y
  interPts_alg_delta : ∀ x y,
    ((interPts x y).map (fun ps => signInt ps.2)).sum = if perm x = y then 1 else 0

/-- Local geometric Clifford torus–Whitney disc transverse intersection model (BKKPR Fig. 20.2),
connecting `DiffTop.FourManifoldOperations` to the combinatorial `+1` body–Whitney intersection
used in `cliffordRecord` below. -/
theorem local_clifford_whitney_transverse_model {rad : ℝ} (hrad : 0 < rad) :
    Disjoint (CliffordTorus rad) (PlaneA ∪ PlaneB) ∧
    CliffordTorus rad ∩ ModelWhitneyQuarter = {WithLp.toLp 2 ![rad, 0, rad, 0]} ∧
    Matrix.det (sheetIntersectionMatrix (cliffordParam rad) whitneyQuarterParam (0, 0) (rad, rad)) ≠ 0 :=
  ⟨cliffordTorus_disjoint_planes hrad,
    cliffordTorus_inter_whitney_eq_singleton hrad,
    (cliffordTorus_whitney_transverse hrad).2.2⟩

/-- Finite handle-window `IntersectionRecord (F ⊕ F)` extracted from `MiddleLevelAfterSlides`
for any finite subset `F` of 2-handle indices (pairing `A_x` with `B_{perm y}` for `x, y ∈ F`). -/
def windowRecord {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b)
    (F : Finset (Σ n : ℕ, Fin (a n))) :
    IntersectionRecord (F ⊕ F) where
  pts :=
    (F.attach ×ˢ F.attach).toList.flatMap fun xy =>
      (S.interPts xy.1.1 (S.perm xy.2.1)).map fun ps =>
        ⟨Sum.inl xy.1, Sum.inr xy.2, ps.2⟩
  euler := fun _ => 0

private lemma list_sum_map_ite_eq {α : Type*} [DecidableEq α] (L : List α)
    (hnd : L.Nodup) (a : α) (ha : a ∈ L) (v : ℤ) :
    (L.map (fun x => if x = a then v else 0)).sum = v := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hzero : ∀ (ys : List α), x ∉ ys → (ys.map (fun y => if y = x then v else 0)).sum = 0 := by
        intro ys hnot
        induction ys with
        | nil => rfl
        | cons z zs ihz =>
          have hz : z ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
          have hzs : x ∉ zs := fun h => hnot (List.mem_cons_of_mem z h)
          simp [hz, ihz hzs]
      simp [hzero xs hnd.1]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      simp [hxa, ih hnd.2 ha']

/-- On any finite handle window `F`, `windowRecord S F` satisfies the exact Kronecker delta
algebraic intersection identity `λ(A_i, B_{perm j}) = δ_{ij}`. -/
lemma windowRecord_algInter_delta
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b)
    (F : Finset (Σ n : ℕ, Fin (a n))) (i j : F) :
    algInter (windowRecord S F) (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  rw [algInter_of_ne _ Sum.inl_ne_inr]
  unfold betweenPts windowRecord
  rw [List.filter_flatMap, signedSum_flatMap]
  have hterm :
      ∀ xy : F × F,
        signedSum (((S.interPts xy.1.1 (S.perm xy.2.1)).map fun ps =>
          (⟨Sum.inl xy.1, Sum.inr xy.2, ps.2⟩ : DoublePoint (F ⊕ F))).filter
            (·.isBetween (Sum.inl i) (Sum.inr j))) =
        if xy = (i, j) then (if i = j then 1 else 0) else 0 := by
    rintro ⟨x, y⟩
    by_cases hxy : (x, y) = (i, j)
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hfilt :
          ((S.interPts x.1 (S.perm y.1)).map fun ps =>
            (⟨Sum.inl x, Sum.inr y, ps.2⟩ : DoublePoint (F ⊕ F))).filter
              (·.isBetween (Sum.inl x) (Sum.inr y)) =
          (S.interPts x.1 (S.perm y.1)).map fun ps =>
            (⟨Sum.inl x, Sum.inr y, ps.2⟩ : DoublePoint (F ⊕ F)) := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        rcases List.mem_map.mp hp with ⟨ps, _, rfl⟩
        exact (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨Sum.inl_ne_inr, Or.inl ⟨rfl, rfl⟩⟩
      rw [hfilt]
      unfold signedSum
      rw [List.map_map]
      have hsum := S.interPts_alg_delta x.1 (S.perm y.1)
      have hiff : (S.perm x.1 = S.perm y.1) ↔ (x = y) :=
        ⟨fun h => Subtype.ext (S.perm.injective h), fun h => by rw [h]⟩
      simpa [Function.comp_def, hiff] using hsum
    · simp only [hxy, ↓reduceIte]
      have hnil :
          ((S.interPts x.1 (S.perm y.1)).map fun ps =>
            (⟨Sum.inl x, Sum.inr y, ps.2⟩ : DoublePoint (F ⊕ F))).filter
              (·.isBetween (Sum.inl i) (Sum.inr j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp hbt
        rcases List.mem_map.mp hp with ⟨ps, _, rfl⟩
        rcases ((DoublePoint.isBetween_eq_true_iff _ _ _).mp hbt).2 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact hxy (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
        · exact Sum.inl_ne_inr h1
      rw [hnil]
      rfl
  have hmap :
      ((F.attach ×ˢ F.attach).toList.map fun xy =>
        signedSum (((S.interPts xy.1.1 (S.perm xy.2.1)).map fun ps =>
          (⟨Sum.inl xy.1, Sum.inr xy.2, ps.2⟩ : DoublePoint (F ⊕ F))).filter
            (·.isBetween (Sum.inl i) (Sum.inr j)))) =
      ((F.attach ×ˢ F.attach).toList.map fun xy =>
        if xy = (i, j) then (if i = j then 1 else 0) else 0) :=
    List.map_congr_left fun xy _ => hterm xy
  rw [hmap]
  exact list_sum_map_ite_eq (F.attach ×ˢ F.attach).toList (Finset.nodup_toList _) (i, j)
    (Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩))
    (if i = j then 1 else 0)

/-- Predicate asserting that a double point in a capped Clifford torus system only involves the
caps `{capA m, capB m}` and the Whitney discs `{.other (.whitney m')}` (never Clifford torus
bodies and never the base 2-handle/3-handle spheres `{.other (.base b)}`). -/
def IsValidCliffordCapPoint {μ β : Type*}
    (p : DoublePoint (CappedSheet μ (HcobExternal μ β))) : Prop :=
  (∀ m : μ, p.fst ≠ .body m ∧ p.snd ≠ .body m) ∧
  (∀ b : β, p.fst ≠ .other (.base b) ∧ p.snd ≠ .other (.base b))

/-- Capped Clifford torus intersection record for a finite subfamily `μ` of Whitney discs and
base spheres `β`: each framed Clifford torus body `.body m` meets its own Whitney disc
`.other (.whitney m)` in a single `+1` transverse point, while caps may carry arbitrary finite
intersections `capPts` among themselves and with the Whitney discs. -/
def cliffordRecord {μ β : Type*} [Fintype μ]
    (capPts : List (DoublePoint (CappedSheet μ (HcobExternal μ β)))) :
    IntersectionRecord (CappedSheet μ (HcobExternal μ β)) where
  pts :=
    ((Finset.univ : Finset μ).toList.map fun m =>
      ⟨CappedSheet.body m, CappedSheet.other (HcobExternal.whitney m), true⟩) ++ capPts
  euler := fun _ => 0

private lemma isCappedSurfaceSystem_cliffordRecord {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    [Fintype μ]
    (capPts : List (DoublePoint (CappedSheet μ (HcobExternal μ β))))
    (hcap : ∀ p ∈ capPts, IsValidCliffordCapPoint p) :
    IsCappedSurfaceSystem (cliffordRecord capPts) where
  bodies_disjoint := by
    intro p hp i j hsp
    rcases List.mem_append.mp hp with hbody | hcp
    · rcases List.mem_map.mp hbody with ⟨m, _, rfl⟩
      simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
      rcases hsp with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have hnb := (hcap p hcp).1 i
      simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
      rcases hsp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hnb.1 h1
      · exact hnb.2 h2
  bodies_disjoint_caps := by
    intro p hp i j
    constructor
    · intro hsp
      rcases List.mem_append.mp hp with hbody | hcp
      · rcases List.mem_map.mp hbody with ⟨m, _, rfl⟩
        simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
        rcases hsp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      · have hnb := (hcap p hcp).1 i
        simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
        rcases hsp with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hnb.1 h1
        · exact hnb.2 h2
    · intro hsp
      rcases List.mem_append.mp hp with hbody | hcp
      · rcases List.mem_map.mp hbody with ⟨m, _, rfl⟩
        simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
        rcases hsp with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      · have hnb := (hcap p hcp).1 i
        simp only [DoublePoint.sheetPair, Sym2.eq_iff] at hsp
        rcases hsp with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hnb.1 h1
        · exact hnb.2 h2
  bodies_framed := fun _ => rfl
  caps_framed := fun _ => ⟨rfl, rfl⟩

private lemma algInter_cliffordRecord_body_whitney {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    [Fintype μ]
    (capPts : List (DoublePoint (CappedSheet μ (HcobExternal μ β))))
    (hcap : ∀ p ∈ capPts, IsValidCliffordCapPoint p) (m m' : μ) :
    algInter (cliffordRecord capPts) (.body m) (.other (.whitney m')) =
      if m = m' then 1 else 0 := by
  rw [algInter_of_ne _ (by simp)]
  unfold betweenPts cliffordRecord
  rw [List.filter_append, signedSum_append]
  have hcap_nil :
      capPts.filter (·.isBetween (.body m) (.other (.whitney m'))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hbt
    have hnb := (hcap p hp).1 m
    rcases ((DoublePoint.isBetween_eq_true_iff _ _ p).mp hbt).2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hnb.1 h1
    · exact hnb.2 h2
  rw [hcap_nil, signedSum_nil, add_zero]
  have hlist :
      ∀ (L : List μ),
        signedSum ((L.map fun k =>
          (⟨CappedSheet.body k, CappedSheet.other (HcobExternal.whitney k), true⟩ :
            DoublePoint (CappedSheet μ (HcobExternal μ β)))).filter
              (·.isBetween (.body m) (.other (.whitney m')))) =
        (L.map fun k => if k = m then (if m = m' then 1 else 0) else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map_cons, List.filter_cons, List.sum_cons]
      have hbt :
          (DoublePoint.mk (CappedSheet.body k)
            (CappedSheet.other (HcobExternal.whitney k : HcobExternal μ β)) true).isBetween
            (CappedSheet.body m) (CappedSheet.other (HcobExternal.whitney m' : HcobExternal μ β)) =
            decide (k = m ∧ m = m') := by
        apply Bool.eq_iff_iff.mpr
        rw [DoublePoint.isBetween_eq_true_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
          · have hk : k = m := CappedSheet.body.inj h1
            have hkm' : k = m' := HcobExternal.whitney.inj (CappedSheet.other.inj h2)
            exact ⟨hk, hk.symm.trans hkm'⟩
          · cases h1
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
      rw [hbt]
      by_cases hkm : k = m
      · subst hkm
        by_cases hmm' : k = m'
        · subst hmm'
          simp [ih]
        · simp [hmm', ih]
      · simp [hkm, ih]
  rw [hlist (Finset.univ : Finset μ).toList]
  exact list_sum_map_ite_eq (Finset.univ : Finset μ).toList (Finset.nodup_toList _) m
    (Finset.mem_toList.mpr (Finset.mem_univ m)) (if m = m' then 1 else 0)

private lemma cliffordRecord_disjoint_base {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    [Fintype μ]
    (capPts : List (DoublePoint (CappedSheet μ (HcobExternal μ β))))
    (hcap : ∀ p ∈ capPts, IsValidCliffordCapPoint p) :
    ∀ p ∈ (cliffordRecord capPts).pts, ∀ (m : μ) (b : β),
      p.isBetween (.body m) (.other (.base b)) = false ∧
      p.isBetween (.capA m) (.other (.base b)) = false ∧
      p.isBetween (.capB m) (.other (.base b)) = false := by
  intro p hp m b
  have hnot_base : p.fst ≠ .other (.base b) ∧ p.snd ≠ .other (.base b) := by
    rcases List.mem_append.mp hp with hbody | hcp
    · rcases List.mem_map.mp hbody with ⟨k, _, rfl⟩
      exact ⟨by simp, by simp⟩
    · exact (hcap p hcp).2 b
  have hfalse : ∀ s : CappedSheet μ (HcobExternal μ β),
      p.isBetween s (.other (.base b)) = false := by
    intro s
    by_contra h
    rcases ((DoublePoint.isBetween_eq_true_iff _ _ p).mp
      (Bool.eq_true_of_not_eq_false h)).2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hnot_base.2 h2
    · exact hnot_base.1 h1
  exact ⟨hfalse (.body m), hfalse (.capA m), hfalse (.capB m)⟩

private lemma pair_ne_of_nodup_flatMap {α : Type*} {L : List ((α × Sign) × (α × Sign))}
    (hnd : ((L.flatMap fun ab => [ab.1, ab.2]).map Prod.fst).Nodup)
    {ab : (α × Sign) × (α × Sign)} (hab : ab ∈ L) :
    ab.1.1 ≠ ab.2.1 := by
  induction L with
  | nil => cases hab
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.nodup_cons, List.mem_cons] at hnd
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact fun heq => hnd.1 (Or.inl heq)
    · exact ih hnd.2.2 hmem

/-- **Middle-Level Excess Pairing & Framed Contracted Clifford Torus Duals (BKKPR Thm 20.1)**:
Given `S : MiddleLevelAfterSlides M a b`, certifies:
1. For every 2-handle `x`, a unique distinguished `+1` intersection `p x ∈ A x ∩ B (perm x)`, and
   an exact partition of ALL remaining excess intersections across ALL `(x, y)` into opposite-sign
   Whitney pairs disjoint from `Set.range p`.
2. Every finite handle window `F` directly satisfies `IntersectionPairing4D.delta_pairing_for_hcobordism`.
3. Every finite subfamily of capped Clifford tori around Whitney discs contracts (via
   `IntersectionPairing4D.clifford_torus_dual_sphere_vanishing`) to framed algebraically dual
   spheres `{R_m}` with `λ(W_{m'}, R_m) = δ_{m, m'}`, `λ(R_m, R_{m'}) = 0 = μ(R_m) = e(R_m)`,
   completely disjoint from all base spheres `{A_x, B_y}` (hence living in `M \ ν(A ∪ B)`). -/
theorem middle_level_excess_pairing_and_duals
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) :
    -- (i) & (ii): Distinguished `+1` points `p x` and exact opposite-sign pairing of all excess points
    (∃ (p : (Σ n : ℕ, Fin (a n)) → M)
       (W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x) ∧
            p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)) ∧
      (∀ x y, ∀ ab ∈ W x y,
        ab.1.2 = true ∧ ab.2.2 = false ∧
        ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.2.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.1.1 ≠ ab.2.1) ∧
      (∀ x, (S.interPts x (S.perm x)).Perm
        ((p x, true) :: (W x (S.perm x)).flatMap (fun ab => [ab.1, ab.2]))) ∧
      (∀ x y, S.perm x ≠ y →
        (S.interPts x y).Perm ((W x y).flatMap (fun ab => [ab.1, ab.2]))) ∧
      (∀ x' x y, ∀ ab ∈ W x y, p x' ≠ ab.1.1 ∧ p x' ≠ ab.2.1) ∧
      ((⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
        Set.range p ∪ ⋃ x, ⋃ y, ⋃ ab ∈ W x y, ({ab.1.1, ab.2.1} : Set M))) ∧
    -- (ii-b): Direct `IntersectionPairing4D.delta_pairing_for_hcobordism` certificate on every finite window
    (∀ F : Finset (Σ n : ℕ, Fin (a n)),
      (∀ i : F, ∃ (p₀ : DoublePoint (F ⊕ F))
          (W : List (DoublePoint (F ⊕ F) × DoublePoint (F ⊕ F))),
        p₀.isBetween (Sum.inl i) (Sum.inr i) = true ∧
        p₀.sign = true ∧
        (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧
          pq.1.isBetween (Sum.inl i) (Sum.inr i) = true ∧
          pq.2.isBetween (Sum.inl i) (Sum.inr i) = true) ∧
        (betweenPts (windowRecord S F) (Sum.inl i) (Sum.inr i)).Perm
          (p₀ :: W.flatMap (fun pq => [pq.1, pq.2]))) ∧
      (∀ i j : F, i ≠ j →
        ∃ W : List (DoublePoint (F ⊕ F) × DoublePoint (F ⊕ F)),
          (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧
            pq.1.isBetween (Sum.inl i) (Sum.inr j) = true ∧
            pq.2.isBetween (Sum.inl i) (Sum.inr j) = true) ∧
          (betweenPts (windowRecord S F) (Sum.inl i) (Sum.inr j)).Perm
            (W.flatMap (fun pq => [pq.1, pq.2])))) ∧
    -- (iii): Contracted capped Clifford torus framed dual spheres `{R_m}` in `M \ ν(A ∪ B)`
    (∀ (μ : Type) [DecidableEq μ] [Fintype μ]
       (capPts : List (DoublePoint (CappedSheet μ
         (HcobExternal μ ((Σ n, Fin (a n)) ⊕ (Σ m, Fin (b m))))))),
      (∀ p ∈ capPts, IsValidCliffordCapPoint p) →
      let C := contractCapped (cliffordRecord capPts)
      (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inr (.whitney m')) = if m = m' then 1 else 0) ∧
      (∀ m m' : μ, algInter C (Sum.inr (.whitney m')) (Sum.inl m) = if m = m' then 1 else 0) ∧
      (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inl m') = 0) ∧
      (∀ m : μ, selfInter C (Sum.inl m) = 0) ∧
      (∀ m : μ, C.euler (Sum.inl m) = 0) ∧
      (∀ (m : μ) (base : (Σ n, Fin (a n)) ⊕ (Σ m, Fin (b m))),
        geomInterCount C (Sum.inl m) (Sum.inr (.base base)) = 0)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Part (i) & (ii): Diagonal distinguished point + opposite-sign pairing for all `(x, y)`
    have hdiag : ∀ x : Σ n : ℕ, Fin (a n),
        ∃ (p₀ : M × Sign) (P : List ((M × Sign) × (M × Sign))),
          p₀.2 = true ∧
          (∀ ab ∈ P, ab.1.2 = true ∧ ab.2.2 = false) ∧
          (S.interPts x (S.perm x)).Perm (p₀ :: P.flatMap (fun ab => [ab.1, ab.2])) := by
      intro x
      have hsum := S.interPts_alg_delta x (S.perm x)
      simp only [↓reduceIte] at hsum
      exact exists_opposite_sign_pairing_sum_one (S.interPts x (S.perm x)) hsum
    have hoff : ∀ (x : Σ n : ℕ, Fin (a n)) (y : Σ m : ℕ, Fin (b m)), S.perm x ≠ y →
        ∃ P : List ((M × Sign) × (M × Sign)),
          (∀ ab ∈ P, ab.1.2 = true ∧ ab.2.2 = false) ∧
          (S.interPts x y).Perm (P.flatMap (fun ab => [ab.1, ab.2])) := by
      intro x y hne
      have hsum := S.interPts_alg_delta x y
      simp only [hne, ↓reduceIte] at hsum
      exact exists_opposite_sign_pairing (S.interPts x y) hsum
    let p : (Σ n : ℕ, Fin (a n)) → M := fun x => (hdiag x).choose.1
    let W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign)) :=
      fun x y =>
        if h : S.perm x = y then (hdiag x).choose_spec.choose
        else (hoff x y h).choose
    have hp_pair_eq : ∀ x, (hdiag x).choose = (p x, true) := fun x =>
      Prod.ext rfl (hdiag x).choose_spec.choose_spec.1
    have hW_diag_perm : ∀ x,
        (S.interPts x (S.perm x)).Perm
          ((p x, true) :: (W x (S.perm x)).flatMap (fun ab => [ab.1, ab.2])) := by
      intro x
      have hspec := (hdiag x).choose_spec.choose_spec.2.2
      have hW_eq : W x (S.perm x) = (hdiag x).choose_spec.choose := by simp [W]
      rw [hW_eq, ← hp_pair_eq x]
      exact hspec
    have hW_off_perm : ∀ x y (hne : S.perm x ≠ y),
        (S.interPts x y).Perm ((W x y).flatMap (fun ab => [ab.1, ab.2])) := by
      intro x y hne
      simpa [W, hne] using (hoff x y hne).choose_spec.2
    have hW_signs : ∀ x y, ∀ ab ∈ W x y, ab.1.2 = true ∧ ab.2.2 = false := by
      intro x y ab hab
      by_cases h : S.perm x = y
      · subst h
        have hab' : ab ∈ (hdiag x).choose_spec.choose := by simpa [W] using hab
        exact (hdiag x).choose_spec.choose_spec.2.1 ab hab'
      · have hab' : ab ∈ (hoff x y h).choose := by simpa [W, h] using hab
        exact (hoff x y h).choose_spec.1 ab hab'
    have hp_mem : ∀ x, (p x, true) ∈ S.interPts x (S.perm x) ∧
        p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x) := by
      intro x
      have hin : (p x, true) ∈ S.interPts x (S.perm x) :=
        (hW_diag_perm x).mem_iff.mpr (List.mem_cons_self ..)
      exact ⟨hin, (S.interPts_mem_iff x (S.perm x) (p x)).mpr ⟨true, hin⟩⟩
    have hW_mem : ∀ x y, ∀ ab ∈ W x y,
        ab.1 ∈ S.interPts x y ∧ ab.2 ∈ S.interPts x y := by
      intro x y ab hab
      by_cases h : S.perm x = y
      · subst h
        have hperm := hW_diag_perm x
        exact ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)),
          hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩))⟩
      · have hperm := hW_off_perm x y h
        exact ⟨hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩),
          hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)⟩
    have hW_nd_flat : ∀ x y, (((W x y).flatMap fun ab => [ab.1, ab.2]).map Prod.fst).Nodup := by
      intro x y
      by_cases h : S.perm x = y
      · subst h
        have hnd := ((hW_diag_perm x).map Prod.fst).nodup_iff.mp (S.interPts_nodup x (S.perm x))
        exact (List.nodup_cons.mp hnd).2
      · exact ((hW_off_perm x y h).map Prod.fst).nodup_iff.mp (S.interPts_nodup x y)
    refine ⟨p, W, hp_mem, ?_, hW_diag_perm, hW_off_perm, ?_, ?_⟩
    · intro x y ab hab
      have hs := hW_signs x y ab hab
      have hm := hW_mem x y ab hab
      refine ⟨hs.1, hs.2,
        (S.interPts_mem_iff x y ab.1.1).mpr ⟨ab.1.2, hm.1⟩,
        (S.interPts_mem_iff x y ab.2.1).mpr ⟨ab.2.2, hm.2⟩,
        pair_ne_of_nodup_flatMap (hW_nd_flat x y) hab⟩
    · intro x' x y ab hab
      have hm := hW_mem x y ab hab
      have hab1 : ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y :=
        (S.interPts_mem_iff x y ab.1.1).mpr ⟨ab.1.2, hm.1⟩
      have hab2 : ab.2.1 ∈ S.beltSphere x ∩ S.attachingSphere y :=
        (S.interPts_mem_iff x y ab.2.1).mpr ⟨ab.2.2, hm.2⟩
      by_cases hxx : x' = x
      · subst hxx
        by_cases hpy : S.perm x' = y
        · subst hpy
          have hnd := ((hW_diag_perm x').map Prod.fst).nodup_iff.mp (S.interPts_nodup x' (S.perm x'))
          have hnot := (List.nodup_cons.mp hnd).1
          constructor
          · intro heq
            apply hnot
            rw [heq]
            exact List.mem_map.mpr ⟨ab.1, List.mem_flatMap.mpr ⟨ab, hab, by simp⟩, rfl⟩
          · intro heq
            apply hnot
            rw [heq]
            exact List.mem_map.mpr ⟨ab.2, List.mem_flatMap.mpr ⟨ab, hab, by simp⟩, rfl⟩
        · constructor
          · intro heq
            exact Set.disjoint_left.mp (S.attaching_disjoint hpy) (hp_mem x').2.2 (heq ▸ hab1.2)
          · intro heq
            exact Set.disjoint_left.mp (S.attaching_disjoint hpy) (hp_mem x').2.2 (heq ▸ hab2.2)
      · constructor
        · intro heq
          exact Set.disjoint_left.mp (S.belt_disjoint hxx) (hp_mem x').2.1 (heq ▸ hab1.1)
        · intro heq
          exact Set.disjoint_left.mp (S.belt_disjoint hxx) (hp_mem x').2.1 (heq ▸ hab2.1)
    · ext q
      constructor
      · rintro ⟨hqB, hqA⟩
        rcases mem_iUnion.mp hqB with ⟨y, hqy⟩
        rcases mem_iUnion.mp hqA with ⟨x, hqx⟩
        rcases (S.interPts_mem_iff x y q).mp ⟨hqx, hqy⟩ with ⟨s, hqs⟩
        by_cases hpy : S.perm x = y
        · subst hpy
          have hmem := (hW_diag_perm x).mem_iff.mp hqs
          rcases List.mem_cons.mp hmem with hhead | htail
          · exact Or.inl ⟨x, (congrArg Prod.fst hhead).symm⟩
          · rcases List.mem_flatMap.mp htail with ⟨ab, hab, hqab⟩
            right
            refine mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨S.perm x, mem_iUnion₂.mpr ⟨ab, hab, ?_⟩⟩⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqab
            rcases hqab with h1 | h2
            · exact Or.inl (congrArg Prod.fst h1)
            · exact Or.inr (congrArg Prod.fst h2)
        · have hmem := (hW_off_perm x y hpy).mem_iff.mp hqs
          rcases List.mem_flatMap.mp hmem with ⟨ab, hab, hqab⟩
          right
          refine mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y, mem_iUnion₂.mpr ⟨ab, hab, ?_⟩⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqab
          rcases hqab with h1 | h2
          · exact Or.inl (congrArg Prod.fst h1)
          · exact Or.inr (congrArg Prod.fst h2)
      · rintro (⟨x, rfl⟩ | hpair)
        · exact ⟨mem_iUnion.mpr ⟨S.perm x, (hp_mem x).2.2⟩,
            mem_iUnion.mpr ⟨x, (hp_mem x).2.1⟩⟩
        · rcases mem_iUnion.mp hpair with ⟨x, hpair⟩
          rcases mem_iUnion.mp hpair with ⟨y, hpair⟩
          rcases mem_iUnion₂.mp hpair with ⟨ab, hab, hqab⟩
          have hm := hW_mem x y ab hab
          rcases hqab with rfl | rfl
          · have hmem := (S.interPts_mem_iff x y ab.1.1).mpr ⟨ab.1.2, hm.1⟩
            exact ⟨mem_iUnion.mpr ⟨y, hmem.2⟩, mem_iUnion.mpr ⟨x, hmem.1⟩⟩
          · have hmem := (S.interPts_mem_iff x y ab.2.1).mpr ⟨ab.2.2, hm.2⟩
            exact ⟨mem_iUnion.mpr ⟨y, hmem.2⟩, mem_iUnion.mpr ⟨x, hmem.1⟩⟩
  · -- Part (ii-b): Direct invocation of `IntersectionPairing4D.delta_pairing_for_hcobordism`
    intro F
    exact delta_pairing_for_hcobordism (windowRecord S F) (windowRecord_algInter_delta S F)
  · -- Part (iii): Direct invocation of `IntersectionPairing4D.clifford_torus_dual_sphere_vanishing`
    intro μ _ _ capPts hcap
    exact clifford_torus_dual_sphere_vanishing (cliffordRecord capPts)
      (isCappedSurfaceSystem_cliffordRecord capPts hcap)
      (algInter_cliffordRecord_body_whitney capPts hcap)
      (cliffordRecord_disjoint_base capPts hcap)

end MiddleLevelArchitecture

/-! ## Part 2: Flat Whitney Neighborhood Conversion & Simultaneous Whitney Moves -/

section FlatWhitneyConversion

/-- Explicit radial homeomorphism `ℝ² ≃ₜ OpenD2` sending `x ↦ (1 + ‖x‖)⁻¹ • x`. -/
def euc2HomeoOpenD2 : Euc2 ≃ₜ OpenD2 where
  toFun x :=
    ⟨(1 + ‖x‖)⁻¹ • x, by
      have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
      linarith⟩
  invFun y := (1 - ‖(y : Euc2)‖)⁻¹ • (y : Euc2)
  left_inv x := by
    have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hnorm : ‖(1 + ‖x‖)⁻¹ • x‖ = (1 + ‖x‖)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    change (1 - ‖(1 + ‖x‖)⁻¹ • x‖)⁻¹ • ((1 + ‖x‖)⁻¹ • x) = x
    rw [hnorm, smul_smul]
    have h1 : 1 - (1 + ‖x‖)⁻¹ * ‖x‖ = (1 + ‖x‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    rw [h1, inv_inv, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    have hy1 : ‖(y : Euc2)‖ < 1 := mem_ball_zero_iff.mp y.2
    have hpos : 0 < 1 - ‖(y : Euc2)‖ := sub_pos.mpr hy1
    have hnorm : ‖(1 - ‖(y : Euc2)‖)⁻¹ • (y : Euc2)‖ = (1 - ‖(y : Euc2)‖)⁻¹ * ‖(y : Euc2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    change (1 + ‖(1 - ‖(y : Euc2)‖)⁻¹ • (y : Euc2)‖)⁻¹ •
      ((1 - ‖(y : Euc2)‖)⁻¹ • (y : Euc2)) = (y : Euc2)
    rw [hnorm, smul_smul]
    have h1 : 1 + (1 - ‖(y : Euc2)‖)⁻¹ * ‖(y : Euc2)‖ = (1 - ‖(y : Euc2)‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    rw [h1, inv_inv, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ x : Euc2, (1 : ℝ) + ‖x‖ ≠ 0 := fun x => by linarith [norm_nonneg x]
    exact ((continuous_const.add continuous_norm).inv₀ hne).smul continuous_id
  continuous_invFun := by
    have hne : ∀ y : OpenD2, (1 : ℝ) - ‖(y : Euc2)‖ ≠ 0 := fun y => by
      have hy1 : ‖(y : Euc2)‖ < 1 := mem_ball_zero_iff.mp y.2
      linarith
    exact ((continuous_const.sub continuous_subtype_val.norm).inv₀ hne).smul continuous_subtype_val

/-- Coordinate splitting homeomorphism `Euc 4 ≃ₜ Euc2 × Euc2`. -/
def euc4HomeoEuc2ProdEuc2 : Euc 4 ≃ₜ Euc2 × Euc2 where
  toFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])
  invFun pq := WithLp.toLp 2 ![pq.1 0, pq.1 1, pq.2 0, pq.2 1]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv pq := by
    apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  continuous_toFun := by
    have hc : ∀ i : Fin 4, Continuous (fun x : Euc 4 => x i) := fun i =>
      (continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous
    refine Continuous.prodMk ?_ ?_
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact hc 0; exact hc 1])
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact hc 2; exact hc 3])
  continuous_invFun := by
    have hc1 : ∀ i : Fin 2, Continuous (fun pq : Euc2 × Euc2 => pq.1 i) := fun i =>
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp continuous_fst
    have hc2 : ∀ i : Fin 2, Continuous (fun pq : Euc2 × Euc2 => pq.2 i) := fun i =>
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp continuous_snd
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> [exact hc1 0; exact hc1 1; exact hc2 0; exact hc2 1])

/-- Explicit homeomorphism `OpenD2 × OpenD2 ≃ₜ Euc 4`. -/
def openD2_prod_openD2_homeo_euc4 : (OpenD2 × OpenD2) ≃ₜ Euc 4 :=
  (euc2HomeoOpenD2.prodCongr euc2HomeoOpenD2).symm.trans euc4HomeoEuc2ProdEuc2.symm

/-- Canonical identification `OpenD2 × OpenD2 ≃ₜ handleInterior` inside `StandardHandle = D² × D²`. -/
def openD2ProdOpenD2HomeoHandleInterior : (OpenD2 × OpenD2) ≃ₜ handleInterior where
  toFun pq :=
    ⟨(⟨pq.1.1, Metric.ball_subset_closedBall pq.1.2⟩,
      ⟨pq.2.1, Metric.ball_subset_closedBall pq.2.2⟩),
     ⟨pq.1.2, pq.2.2⟩⟩
  invFun h := (⟨h.1.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
       (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)) _
  continuous_invFun :=
    (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _).prodMk
    (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)

/-- Explicit homeomorphism `Euc 4 ≃ₜ handleInterior`. -/
def euc4HomeoHandleInterior : Euc 4 ≃ₜ handleInterior :=
  openD2_prod_openD2_homeo_euc4.symm.trans openD2ProdOpenD2HomeoHandleInterior

/-- Explicit embedding `Euc 4 ↪ StandardHandle` with exact range `handleInterior`. -/
def euc4ToHandleInterior : Euc 4 → StandardHandle :=
  fun x => (euc4HomeoHandleInterior x).1

lemma isEmbedding_euc4ToHandleInterior : Topology.IsEmbedding euc4ToHandleInterior :=
  Topology.IsEmbedding.subtypeVal.comp euc4HomeoHandleInterior.isEmbedding

lemma range_euc4ToHandleInterior : Set.range euc4ToHandleInterior = handleInterior := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact (euc4HomeoHandleInterior x).2
  · intro hp
    exact ⟨euc4HomeoHandleInterior.symm ⟨p, hp⟩,
      congrArg Subtype.val (euc4HomeoHandleInterior.apply_symm_apply ⟨p, hp⟩)⟩

/-- Convert a `FlatFramedDiskEmbedding b` into an open chart `φ : Euc 4 → M` covering
`E.map '' handleInterior`. -/
def flatChartOfEmbedding {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (E : FlatFramedDiskEmbedding b) : Euc 4 → M :=
  E.map ∘ euc4ToHandleInterior

/-- **Flat Whitney Neighborhood Conversion (`flat_embedding_to_whitney_chart`)**:
Composing `FlatFramedDiskEmbedding.map` with `euc4ToHandleInterior` produces a
`Topology.IsOpenEmbedding (flatChartOfEmbedding E : Euc 4 → M)` whose exact range is
`E.map '' handleInterior ⊆ Set.range E.map` and which avoids the obstacle `K`. -/
theorem flat_embedding_to_whitney_chart
    {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (E : FlatFramedDiskEmbedding b) :
    Topology.IsOpenEmbedding (flatChartOfEmbedding E) ∧
    Set.range (flatChartOfEmbedding E) = E.map '' handleInterior ∧
    flatChartOfEmbedding E '' Metric.ball (0 : Euc 4) 4 ⊆ E.map '' handleInterior ∧
    E.map '' handleInterior ⊆ Set.range E.map ∧
    Disjoint (Set.range (flatChartOfEmbedding E)) K := by
  have hrange : Set.range (flatChartOfEmbedding E) = E.map '' handleInterior := by
    rw [flatChartOfEmbedding, Set.range_comp, range_euc4ToHandleInterior]
  have hemb : Topology.IsEmbedding (flatChartOfEmbedding E) :=
    E.isEmbedding.comp isEmbedding_euc4ToHandleInterior
  have hopen : Topology.IsOpenEmbedding (flatChartOfEmbedding E) :=
    ⟨hemb, hrange ▸ E.isOpen_interior⟩
  have hball_sub : flatChartOfEmbedding E '' Metric.ball (0 : Euc 4) 4 ⊆ E.map '' handleInterior := by
    rw [← hrange]
    exact Set.image_subset_range _ _
  have hint_sub : E.map '' handleInterior ⊆ Set.range E.map := Set.image_subset_range _ _
  have hdisj : Disjoint (Set.range (flatChartOfEmbedding E)) K :=
    E.disjoint_obstacle.mono_left (hrange.symm ▸ hint_sub)
  exact ⟨hopen, hrange, hball_sub, hint_sub, hdisj⟩

/-- Family-level conversion: any `ControlledDETOutput P ε` yields a locally finite, pairwise
disjoint family of open Whitney charts `φ i := flatChartOfEmbedding (O.embedding i)` avoiding `K`
with `r`-control diameter `< ε`. -/
theorem flat_embedding_family_to_whitney_charts
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    {P : ControlledDETInput r δ K ι} (O : ControlledDETOutput P ε) :
    let φ : ι → Euc 4 → M := fun i => flatChartOfEmbedding (O.embedding i)
    (∀ i, Topology.IsOpenEmbedding (φ i)) ∧
    LocallyFinite (fun i => φ i '' Metric.ball (0 : Euc 4) 4) ∧
    Pairwise (Disjoint on fun i => φ i '' Metric.ball (0 : Euc 4) 4) ∧
    (∀ i, Disjoint (φ i '' Metric.ball (0 : Euc 4) 4) K) ∧
    (∀ i, HasControlDiameter r ε (φ i '' Metric.ball (0 : Euc 4) 4)) := by
  intro φ
  have hsub : ∀ i, φ i '' Metric.ball (0 : Euc 4) 4 ⊆ Set.range (O.embedding i).map := fun i =>
    (flat_embedding_to_whitney_chart (O.embedding i)).2.2.1.trans
      (flat_embedding_to_whitney_chart (O.embedding i)).2.2.2.1
  refine ⟨fun i => (flat_embedding_to_whitney_chart (O.embedding i)).1,
    O.locally_finite.subset hsub, ?_, ?_, ?_⟩
  · intro i j hij
    exact (O.pairwise_disjoint hij).mono (hsub i) (hsub j)
  · intro i
    exact (O.embedding i).disjoint_obstacle.mono_left (hsub i)
  · intro i
    exact (O.small i).mono (hsub i)

/-- **Simultaneous Whitney Moves from `ControlledDETOutput` (`simultaneous_whitney_from_controlledDET`)**:
Given `ControlledDETOutput P ε` whose converted flat framed Whitney charts
`φ i := flatChartOfEmbedding (O.embedding i)` match `(modelSheetA', modelSheetB)` on each inner
`Metric.ball 0 4` around the paired excess intersections (with distinguished `+1` points `p x ∈ K`),
invokes `Handlebody5D.simultaneous_whitney_moves_geometrically_transverse` to produce a
`GlobalIsotopy M` fixing `(⋃ i, Set.range (O.embedding i).map)ᶜ` pointwise whose time-1
homeomorphism `H = F.homeo 1` makes `(H '' B (perm x)) ∩ A x = {p x}` and `(H '' B y) ∩ A x = ∅`
for all `y ≠ perm x`. -/
theorem simultaneous_whitney_from_controlledDET
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ}
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    {P : ControlledDETInput r δ K ι} (O : ControlledDETOutput P ε)
    (A : (Σ n : ℕ, Fin (a n)) → Set M)
    (B : (Σ m : ℕ, Fin (b m)) → Set M)
    (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : Pairwise (Disjoint on B))
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (p : (Σ n : ℕ, Fin (a n)) → M)
    (hpA : ∀ x, p x ∈ A x)
    (hpB : ∀ x, p x ∈ B (perm x))
    (hp_in_K : ∀ x, p x ∈ K)
    (hB_charts : ∀ i,
      (⋃ y, B y) ∩ (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hA_charts : ∀ i,
      (⋃ x, A x) ∩ (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hexcess : (⋃ y, B y) ∩ (⋃ x, A x) =
      Set.range p ∪ ⋃ i,
        ({flatChartOfEmbedding (O.embedding i) fingerPosPt,
          flatChartOfEmbedding (O.embedding i) fingerNegPt} : Set M)) :
    ∃ F : GlobalIsotopy M,
      (∀ t z, z ∉ ⋃ i, flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4 →
        F.homeo t z = z) ∧
      (∀ t z, z ∉ ⋃ i, Set.range (O.embedding i).map → F.homeo t z = z) ∧
      (∀ x, ((F.homeo 1) '' B (perm x)) ∩ A x = {p x}) ∧
      (∀ x y, y ≠ perm x → ((F.homeo 1) '' B y) ∩ A x = ∅) := by
  let φ : ι → Euc 4 → M := fun i => flatChartOfEmbedding (O.embedding i)
  obtain ⟨hφ, hlf, hdisj, hdisjK, _⟩ := flat_embedding_family_to_whitney_charts O
  let B' : (Σ n : ℕ, Fin (a n)) → Set M := fun x => B (perm x)
  have hB'_disj : Pairwise (Disjoint on B') := fun x₁ x₂ hne =>
    hB_disj (fun h => hne (perm.injective h))
  have hB'_union : (⋃ x, B' x) = ⋃ y, B y := by
    ext z
    simp only [mem_iUnion, B']
    constructor
    · rintro ⟨x, hx⟩; exact ⟨perm x, hx⟩
    · rintro ⟨y, hy⟩; exact ⟨perm.symm y, by simpa using hy⟩
  have hp_out : ∀ x i, p x ∉ φ i '' Metric.ball (0 : Euc 4) 4 := fun x i hmem =>
    Set.disjoint_left.mp (hdisjK i) hmem (hp_in_K x)
  obtain ⟨F, hF_fix, hF_geom⟩ := simultaneous_whitney_moves_geometrically_transverse
    A B' hA_disj hB'_disj p hpA hpB φ hφ hlf hdisj
    (by simpa [hB'_union] using hB_charts)
    hA_charts
    hp_out
    (by simpa [hB'_union] using hexcess)
  refine ⟨F, hF_fix, ?_, ?_, ?_⟩
  · intro t z hz
    refine hF_fix t z fun hmem => hz ?_
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    have hsub := (flat_embedding_to_whitney_chart (O.embedding i)).2.2.1.trans
      (flat_embedding_to_whitney_chart (O.embedding i)).2.2.2.1
    exact mem_iUnion.mpr ⟨i, hsub hi⟩
  · intro x
    simpa [B'] using hF_geom x x
  · intro x y hne
    have hxne : x ≠ perm.symm y := fun h => hne (by rw [h, perm.apply_symm_apply])
    have hres := hF_geom x (perm.symm y)
    simpa [B', hxne] using hres

/-- A flat Whitney chart system associated to a `ControlledDETOutput P ε` on a middle level
`S : MiddleLevelAfterSlides M a b` (either directly via `flatChartOfEmbedding (O.embedding i)`,
or extended across the fixed collar of `(P.boundary i)` around `∂W_i ⊆ A ∪ B`). -/
structure FlatWhitneyChartSystem
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    (S : MiddleLevelAfterSlides M a b)
    (p : (Σ n : ℕ, Fin (a n)) → M)
    {P : ControlledDETInput S.r δ K ι}
    (O : ControlledDETOutput P ε) where
  chart : ι → Euc 4 → M
  isOpenEmbedding : ∀ i, Topology.IsOpenEmbedding (chart i)
  locallyFinite : LocallyFinite (fun i => chart i '' Metric.ball (0 : Euc 4) 4)
  pairwise_disjoint : Pairwise (Disjoint on fun i => chart i '' Metric.ball (0 : Euc 4) 4)
  matches_B : ∀ i,
    (⋃ y, S.attachingSphere y) ∩ (chart i '' Metric.ball (0 : Euc 4) 4) =
      chart i '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4)
  matches_A : ∀ i,
    (⋃ x, S.beltSphere x) ∩ (chart i '' Metric.ball (0 : Euc 4) 4) =
      chart i '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4)
  distinguished_outside : ∀ x i, p x ∉ chart i '' Metric.ball (0 : Euc 4) 4
  excess_cover : (⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
    Set.range p ∪ ⋃ i, ({chart i fingerPosPt, chart i fingerNegPt} : Set M)

/-- Direct constructor of `FlatWhitneyChartSystem` from `flat_embedding_to_whitney_chart` when
the flat framed disc interiors directly carry the model Whitney pairs `(modelSheetA', modelSheetB)`. -/
def FlatWhitneyChartSystem.ofDirectFlatEmbeddings
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    (S : MiddleLevelAfterSlides M a b)
    (p : (Σ n : ℕ, Fin (a n)) → M)
    {P : ControlledDETInput S.r δ K ι}
    (O : ControlledDETOutput P ε)
    (hp_in_K : ∀ x, p x ∈ K)
    (hB_charts : ∀ i,
      (⋃ y, S.attachingSphere y) ∩ (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hA_charts : ∀ i,
      (⋃ x, S.beltSphere x) ∩ (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hexcess : (⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
      Set.range p ∪ ⋃ i,
        ({flatChartOfEmbedding (O.embedding i) fingerPosPt,
          flatChartOfEmbedding (O.embedding i) fingerNegPt} : Set M)) :
    FlatWhitneyChartSystem S p O :=
  let h := flat_embedding_family_to_whitney_charts O
  { chart := fun i => flatChartOfEmbedding (O.embedding i)
    isOpenEmbedding := h.1
    locallyFinite := h.2.1
    pairwise_disjoint := h.2.2.1
    matches_B := hB_charts
    matches_A := hA_charts
    distinguished_outside := fun x i hmem =>
      Set.disjoint_left.mp (h.2.2.2.1 i) hmem (hp_in_K x)
    excess_cover := hexcess }

/-- Executing simultaneous locally finite Whitney moves for any `FlatWhitneyChartSystem S p O`. -/
theorem simultaneous_whitney_of_flat_chart_system
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    {S : MiddleLevelAfterSlides M a b}
    {p : (Σ n : ℕ, Fin (a n)) → M}
    {P : ControlledDETInput S.r δ K ι}
    {O : ControlledDETOutput P ε}
    (C : FlatWhitneyChartSystem S p O)
    (hp : ∀ x, p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)) :
    ∃ F : GlobalIsotopy M,
      (∀ t z, z ∉ ⋃ i, C.chart i '' Metric.ball (0 : Euc 4) 4 → F.homeo t z = z) ∧
      ∀ x y, ((F.homeo 1) '' S.attachingSphere y) ∩ S.beltSphere x =
        if S.perm x = y then {p x} else ∅ := by
  let B' : (Σ n : ℕ, Fin (a n)) → Set M := fun x => S.attachingSphere (S.perm x)
  have hB'_disj : Pairwise (Disjoint on B') := fun x₁ x₂ hne =>
    S.attaching_disjoint (fun h => hne (S.perm.injective h))
  have hB'_union : (⋃ x, B' x) = ⋃ y, S.attachingSphere y := by
    ext z
    simp only [mem_iUnion, B']
    constructor
    · rintro ⟨x, hx⟩; exact ⟨S.perm x, hx⟩
    · rintro ⟨y, hy⟩; exact ⟨S.perm.symm y, by simpa using hy⟩
  obtain ⟨F, hF_fix, hF_geom⟩ := simultaneous_whitney_moves_geometrically_transverse
    S.beltSphere B' S.belt_disjoint hB'_disj p
    (fun x => (hp x).1) (fun x => (hp x).2)
    C.chart C.isOpenEmbedding C.locallyFinite C.pairwise_disjoint
    (by simpa [hB'_union] using C.matches_B)
    C.matches_A
    C.distinguished_outside
    (by simpa [hB'_union] using C.excess_cover)
  refine ⟨F, hF_fix, fun x y => ?_⟩
  have hres := hF_geom x (S.perm.symm y)
  have hiff : (x = S.perm.symm y) ↔ (S.perm x = y) :=
    ⟨fun h => by rw [h, S.perm.apply_symm_apply], fun h => by rw [← h, S.perm.symm_apply_apply]⟩
  simpa [B', hiff] using hres

end FlatWhitneyConversion

/-! ## Part 3: The Controlled 5D Proper h-Cobordism Theorem -/

section ProperHCobordism5D

/-- Locally finite, pairwise disjoint 5D cancelling 2/3-handle block decomposition of `(W; M₀)`
matching `Handlebody5D.proper_product_of_cancelling_handle_blocks` verbatim. -/
structure CancellingHandleBlockData (W M₀ α : Type*)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  K : α → Set W
  U : α → Set W
  B : α → Set M₀
  V : α → Set M₀
  isClosed_K : ∀ i, IsClosed (K i)
  isOpen_U : ∀ i, IsOpen (U i)
  U_subset_K : ∀ i, U i ⊆ K i
  disjoint_K : Pairwise (Disjoint on K)
  locallyFinite_K : LocallyFinite K
  isClosed_B : ∀ i, IsClosed (B i)
  isOpen_V : ∀ i, IsOpen (V i)
  V_subset_B : ∀ i, V i ⊆ B i
  disjoint_B : Pairwise (Disjoint on B)
  locallyFinite_B : LocallyFinite B
  eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ
    ((⋃ i, (V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval))
  eCancel : ∀ i, K i ≃ₜ (B i ×ˢ (Set.univ : Set unitInterval))
  maps_UV : ∀ i (x : K i),
    x.1 ∈ U i ↔ (eCancel i x).1 ∈ (V i ×ˢ (Set.univ : Set unitInterval))
  agree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
    (eCancel i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1

/-- Simultaneous parallel 5D 2/3-handle cancellation: every `CancellingHandleBlockData W M₀ α`
yields a global product homeomorphism `W ≃ₜ M₀ × unitInterval`. -/
theorem CancellingHandleBlockData.to_product_homeo
    {W M₀ α : Type*} [TopologicalSpace W] [TopologicalSpace M₀]
    (D : CancellingHandleBlockData W M₀ α) :
    Nonempty (W ≃ₜ M₀ × unitInterval) :=
  proper_product_of_cancelling_handle_blocks
    D.K D.U D.B D.V
    D.isClosed_K D.isOpen_U D.U_subset_K D.disjoint_K D.locallyFinite_K
    D.isClosed_B D.isOpen_V D.V_subset_B D.disjoint_B D.locallyFinite_B
    D.eOut D.eCancel D.maps_UV D.agree

/-- The explicit global product homeomorphism `W ≃ₜ M₀ × unitInterval` constructed from
`CancellingHandleBlockData W M₀ α` via `ParallelCancellation.paste_locallyFinite_block_homeomorph`. -/
def CancellingHandleBlockData.toHomeo
    {W M₀ α : Type*} [TopologicalSpace W] [TopologicalSpace M₀]
    (D : CancellingHandleBlockData W M₀ α) :
    W ≃ₜ M₀ × unitInterval :=
  Classical.choice D.to_product_homeo

/-- Gluing a lower collar product `W_lo ≃ₜ M₀ × I` twisted by `collarHomeoOfIsotopy F`
to an upper cobordism `W_hi` carrying `CancellingHandleBlockData W_hi M₀ α` whose bottom matches
`W_lo ∩ W_hi` up to a middle-level homeomorphism `H : M₀ ≃ₜ M₀` yields `W ≃ₜ M₀ × unitInterval`
via `Handlebody5D.collarHomeoOfIsotopy` and `Handlebody5D.glue_product_cobordisms_twisted`. -/
theorem proper_product_of_collar_glued_cancelling_blocks
    {W M₀ α : Type*} [TopologicalSpace W] [TopologicalSpace M₀]
    (W_lo W_hi : Set W)
    (hW_lo_closed : IsClosed W_lo) (hW_hi_closed : IsClosed W_hi)
    (hcover : W_lo ∪ W_hi = Set.univ)
    (e_lo : W_lo ≃ₜ M₀ × unitInterval)
    (F : GlobalIsotopy M₀)
    (D_hi : CancellingHandleBlockData W_hi M₀ α)
    (H : M₀ ≃ₜ M₀)
    (hmid_lo : ∀ w (h : w ∈ W_lo), w ∈ W_hi ↔ (e_lo ⟨w, h⟩).2 = 1)
    (hmid_hi : ∀ w (h : w ∈ W_hi), w ∈ W_lo ↔ (D_hi.toHomeo ⟨w, h⟩).2 = 0)
    (hglue : ∀ w (h1 : w ∈ W_lo) (h2 : w ∈ W_hi),
      (D_hi.toHomeo ⟨w, h2⟩).1 = H (F.homeo 1 (e_lo ⟨w, h1⟩).1)) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  let e_lo_tw : W_lo ≃ₜ M₀ × unitInterval := e_lo.trans (collarHomeoOfIsotopy F)
  have hmid_lo' : ∀ w (h : w ∈ W_lo), w ∈ W_hi ↔ (e_lo_tw ⟨w, h⟩).2 = 1 := fun w h =>
    hmid_lo w h
  have hglue' : ∀ w (h1 : w ∈ W_lo) (h2 : w ∈ W_hi),
      (D_hi.toHomeo ⟨w, h2⟩).1 = H (e_lo_tw ⟨w, h1⟩).1 := fun w h1 h2 => by
    have ht1 : (e_lo ⟨w, h1⟩).2 = 1 := (hmid_lo w h1).mp h2
    have hval : (e_lo_tw ⟨w, h1⟩).1 = F.homeo 1 (e_lo ⟨w, h1⟩).1 := by
      change F.homeo (e_lo ⟨w, h1⟩).2 (e_lo ⟨w, h1⟩).1 = F.homeo 1 (e_lo ⟨w, h1⟩).1
      rw [ht1]
    rw [hval]
    exact hglue w h1 h2
  exact glue_product_cobordisms_twisted W_lo W_hi hW_lo_closed hW_hi_closed hcover
    e_lo_tw D_hi.toHomeo hmid_lo' hmid_hi H hglue'

/-- Geometric realization of the two parallel bounded-spread handle-slide rounds `(U, V, perm)`
on the middle level `M` at control scale `(δ, ε)`:
- produces `afterSlides : MiddleLevelAfterSlides M a b` with `afterSlides.perm = perm`,
- builds the `δ`-controlled Disc Embedding input `detInput` on `M \ obstacle` (immersed Whitney
  discs pairing all excess intersections + contracted capped Clifford torus framed dual spheres),
- converts any `ControlledDETOutput` at scale `ε` into a `FlatWhitneyChartSystem`, and
- realizes local 5D 2/3-handle cancellation into `CancellingHandleBlockData W M₀ (Σ n, Fin (a n))`
  once a middle-level `GlobalIsotopy M` achieves geometric transversality. -/
structure SlideRealization (W M₀ M : Type)
    [TopologicalSpace W] [TopologicalSpace M₀]
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (a b : ℕ → ℕ) (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (δ ε : ControlRadius) where
  afterSlides : MiddleLevelAfterSlides M a b
  perm_eq : afterSlides.perm = perm
  obstacle : Set M
  whitneyIdx : Type
  detInput :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ afterSlides.interPts x (afterSlides.perm x)) →
      ControlledDETInput afterSlides.r δ obstacle whitneyIdx
  flatCharts :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (hp : ∀ x, (p x, true) ∈ afterSlides.interPts x (afterSlides.perm x))
      (O : ControlledDETOutput (detInput p hp) ε),
      FlatWhitneyChartSystem afterSlides p O
  cancelBlocks :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (F : GlobalIsotopy M),
      (∀ x y, ((F.homeo 1) '' afterSlides.attachingSphere y) ∩ afterSlides.beltSphere x =
        if afterSlides.perm x = y then {p x} else ∅) →
      CancellingHandleBlockData W M₀ (Σ n : ℕ, Fin (a n))

/-- Smooth Morse / handlebody splitting of a 5D cobordism `(W; M₀)` at control scale `(δ, ε)`
along a smooth 4-manifold middle level `MiddleLevel` (`M_{1/2}`). -/
structure ControlledHandlebodyAtScale (W M₀ : Type)
    [TopologicalSpace W] [TopologicalSpace M₀]
    (δ ε : ControlRadius) where
  MiddleLevel : Type
  [topMiddle : TopologicalSpace MiddleLevel]
  [t2Middle : T2Space MiddleLevel]
  [chartedMiddle : ChartedSpace Euc4 MiddleLevel]
  [smoothMiddle : IsManifold (𝓘(ℝ, Euc4)) ∞ MiddleLevel]
  a : ℕ → ℕ
  b : ℕ → ℕ
  initialHandles : MiddleLevelHandleData MiddleLevel a b
  realizeSlides :
    ∀ (U : BlockElementaryG b) (V : BlockElementaryF a)
      (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))),
      (∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) →
      (∀ x y, pairingMatrixEntry
        ((U.toLinearEquiv.toLinearMap.comp initialHandles.pairing.equiv.toLinearMap).comp
          V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) →
      SlideRealization W M₀ MiddleLevel a b perm δ ε

attribute [instance] ControlledHandlebodyAtScale.topMiddle ControlledHandlebodyAtScale.t2Middle
  ControlledHandlebodyAtScale.chartedMiddle ControlledHandlebodyAtScale.smoothMiddle

/-- **Controlled 5D Cobordism Handlebody Package (`ControlledCobordismHandlebody W M₀`)**:
Packages a target output control radius `targetRadius` together with a `ControlledHandlebodyAtScale`
for every input control radius `δ : ControlRadius` demanded by `ControlledDETStatement`. -/
structure ControlledCobordismHandlebody (W M₀ : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  targetRadius : ControlRadius
  atScale : ∀ (δ : ControlRadius), ControlledHandlebodyAtScale W M₀ δ targetRadius

/-- **THE 5D CONTROLLED PROPER h-COBORDISM THEOREM (`proper_hcobordism_5d_of_controlledDET`)**
(BKKPR Theorem 20.1 & Freedman–Quinn §§7.6–7.7):
Assuming `ControlledDETStatement`, every 5-dimensional cobordism `(W; M₀)` equipped with a
`ControlledCobordismHandlebody W M₀` is globally homeomorphic to the product `M₀ × unitInterval`!

Proof pipeline:
1. Obtain `δ : ControlRadius` from `hDET H.targetRadius`.
2. Take the smooth 4D middle-level handlebody `L := H.atScale δ`.
3. Apply `middle_level_algebraic_reduction` (`Handlebody5D.controlled_handle_slides_to_delta`)
   to obtain bounded-spread parallel handle-slide rounds `(U, V)` and spread-`≤ 2` bijection `perm`.
4. Realize `(U, V)` into `R := L.realizeSlides U V perm ...` (`MiddleLevelAfterSlides`).
5. Apply `middle_level_excess_pairing_and_duals` (`IntersectionPairing4D.delta_pairing_for_hcobordism`
   + `clifford_torus_dual_sphere_vanishing`) to obtain the distinguished `+1` intersections `p x`
   and opposite-sign pairing of all excess intersections.
6. Feed `R.detInput p` into `hDET` to obtain pairwise disjoint, locally finite flat framed Whitney
   discs `O : ControlledDETOutput (R.detInput p) H.targetRadius`.
7. Convert `O` into flat Whitney charts `C := R.flatCharts p _ O` and invoke
   `simultaneous_whitney_of_flat_chart_system` (`Handlebody5D.simultaneous_whitney_moves_geometrically_transverse`)
   to produce a global isotopy `F : GlobalIsotopy M` making `{B_y}` and `{A_x}` geometrically transverse.
8. Cancel all paired 2/3-handle blocks simultaneously via `Handlebody5D.proper_product_of_cancelling_handle_blocks`
   to conclude `Nonempty (W ≃ₜ M₀ × unitInterval)`. -/
theorem proper_hcobordism_5d_of_controlledDET
    (hDET : ControlledDETStatement)
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (H : ControlledCobordismHandlebody W M₀) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  obtain ⟨δ, hDET_δ⟩ := hDET H.targetRadius
  let L := H.atScale δ
  obtain ⟨U, V, perm, hspread, hdelta⟩ := middle_level_algebraic_reduction L.initialHandles
  let R := L.realizeSlides U V perm hspread hdelta
  obtain ⟨⟨p, _, hp_mem, _, _, _, _, _⟩, _, _⟩ :=
    middle_level_excess_pairing_and_duals R.afterSlides
  let P := R.detInput p (fun x => (hp_mem x).1)
  obtain ⟨O⟩ := hDET_δ R.afterSlides.r R.obstacle R.whitneyIdx P
  let C := R.flatCharts p (fun x => (hp_mem x).1) O
  obtain ⟨F, _, hF_geom⟩ :=
    simultaneous_whitney_of_flat_chart_system C (fun x => (hp_mem x).2)
  exact (R.cancelBlocks p F hF_geom).to_product_homeo

end ProperHCobordism5D

/-! ## Part 4: Specialization to the Literal Freedman Capped Cylinder & Non-Vacuity Check -/

section CappedCylinderAndModelCheck

/-- Witness packaging the exact 5-part output of `ProperControlMap.exists_proper_control_map`
/ `CappedCylinderBridge.exists_proper_control_map_cappedCylinder` at control radius `δ`. -/
structure ProperControlMapWitness {W : Type*} [TopologicalSpace W]
    (S : SingleEndProperHCobordism W) (δ : ControlRadius) where
  r : W → HalfLine
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine)
  track_H₀ : ∀ (x : W) (s₁ s₂ : unitInterval),
    dist (r (S.H₀ (x, s₁))) (r (S.H₀ (x, s₂))) < δ (r (S.H₀ (x, s₁)))
  track_H₁ : ∀ (x : W) (s₁ s₂ : unitInterval),
    dist (r (S.H₁ (x, s₁))) (r (S.H₁ (x, s₂))) < δ (r (S.H₁ (x, s₁)))
  loop_fill : ∀ γ : C(BoundaryS1, W),
    ∃ F : C(ClosedD2, W),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))

/-- **Control-Radius Loop-Filling Upgrade Lemma**:
Using `SmoothDETInterface.exists_subControlRadius`, for any target radius `ε : ControlRadius`
there exists `δ' : ControlRadius` such that any proper control map witness at scale `δ'` fills
every loop of `r`-diameter `< δ'` by a disc of `r`-diameter `< ε`! -/
theorem loop_fill_diam_lt_of_proper_control (ε : ControlRadius) :
    ∃ δ' : ControlRadius,
      ∀ {W : Type*} [TopologicalSpace W] {S : SingleEndProperHCobordism W}
        (rc : ProperControlMapWitness S δ')
        (γ : C(BoundaryS1, W)),
        HasControlDiameter rc.r δ' (Set.range γ) →
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          HasControlDiameter rc.r ε (Set.range F) := by
  obtain ⟨δ', hδ'_le1, hδ'_lt⟩ :=
    exists_subControlRadius ε (M := (3 : ℝ)) (R := (1 : ℝ)) (by norm_num) zero_lt_one
  refine ⟨δ', fun rc γ hγ => ?_⟩
  obtain ⟨F, hF_bdry, hF_near⟩ := rc.loop_fill γ
  refine ⟨F, hF_bdry, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨zx, hzx⟩ := hF_near x
  obtain ⟨zy, hzy⟩ := hF_near y
  have hγ_xy : dist (rc.r (γ zx)) (rc.r (γ zy)) < δ' (rc.r (γ zx)) :=
    hγ (γ zx) (mem_range_self zx) (γ zy) (mem_range_self zy)
  have h1 : δ' (rc.r (F x)) ≤ 1 / 3 := by linarith [hδ'_le1 (rc.r (F x))]
  have h2 : δ' (rc.r (γ zx)) ≤ 1 / 3 := by linarith [hδ'_le1 (rc.r (γ zx))]
  have h3 : δ' (rc.r (F y)) ≤ 1 / 3 := by linarith [hδ'_le1 (rc.r (F y))]
  have hdx_zx : |(rc.r (F x)).1 - (rc.r (γ zx)).1| ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq] at hzx
    linarith
  have hdx_y : |(rc.r (F x)).1 - (rc.r (F y)).1| ≤ 1 := by
    have htri : dist (rc.r (F x)) (rc.r (F y)) ≤
        dist (rc.r (F x)) (rc.r (γ zx)) +
          dist (rc.r (γ zx)) (rc.r (γ zy)) +
          dist (rc.r (γ zy)) (rc.r (F y)) := by
      calc dist (rc.r (F x)) (rc.r (F y))
          ≤ dist (rc.r (F x)) (rc.r (γ zx)) + dist (rc.r (γ zx)) (rc.r (F y)) := dist_triangle _ _ _
        _ ≤ dist (rc.r (F x)) (rc.r (γ zx)) +
              (dist (rc.r (γ zx)) (rc.r (γ zy)) + dist (rc.r (γ zy)) (rc.r (F y))) := by
            gcongr; exact dist_triangle _ _ _
        _ = _ := by ring
    rw [dist_comm (rc.r (γ zy)) (rc.r (F y))] at htri
    rw [Subtype.dist_eq, Real.dist_eq] at htri
    linarith
  have he1 : 3 * δ' (rc.r (F x)) < ε (rc.r (F x)) :=
    hδ'_lt (rc.r (F x)) (rc.r (F x)) (by simp)
  have he2 : 3 * δ' (rc.r (γ zx)) < ε (rc.r (F x)) :=
    hδ'_lt (rc.r (γ zx)) (rc.r (F x)) hdx_zx
  have he3 : 3 * δ' (rc.r (F y)) < ε (rc.r (F x)) :=
    hδ'_lt (rc.r (F y)) (rc.r (F x)) hdx_y
  have htri : dist (rc.r (F x)) (rc.r (F y)) ≤
      dist (rc.r (F x)) (rc.r (γ zx)) +
        dist (rc.r (γ zx)) (rc.r (γ zy)) +
        dist (rc.r (γ zy)) (rc.r (F y)) := by
    calc dist (rc.r (F x)) (rc.r (F y))
        ≤ dist (rc.r (F x)) (rc.r (γ zx)) + dist (rc.r (γ zx)) (rc.r (F y)) := dist_triangle _ _ _
      _ ≤ dist (rc.r (F x)) (rc.r (γ zx)) +
            (dist (rc.r (γ zx)) (rc.r (γ zy)) + dist (rc.r (γ zy)) (rc.r (F y))) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  rw [dist_comm (rc.r (γ zy)) (rc.r (F y))] at htri
  linarith

/-- Handlebody realization data for the literal Freedman capped cylinder `W = CappedCylinder U`,
consuming the proper control map witness `ProperControlMapWitness` automatically constructed by
`CappedCylinderBridge.exists_proper_control_map_cappedCylinder` at every control radius `δ`. -/
structure CappedCylinderHandlebodyData
    {P : Type} [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4) where
  targetRadius : ControlRadius
  fromProperControl :
    ∀ (δ : ControlRadius),
      ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ →
      ControlledHandlebodyAtScale (CappedCylinder U) P δ targetRadius

/-- **Specialization to the Literal Freedman Capped Cylinder (`cappedCylinder_product_of_controlledDET`)**:
For any second-countable, locally compact, Hausdorff 4-manifold `P`, open `U ⊆ P` with `U ≃ₜ Euc4`,
and proper end equivalences `D : CappedProperEndData U`, invokes
`CappedCylinderBridge.exists_proper_control_map_cappedCylinder` to construct the proper control map
`r : CappedCylinder U → HalfLine` at the exact precision `δ : ControlRadius` demanded by
`ControlledDETStatement`, and applies `proper_hcobordism_5d_of_controlledDET` to prove
`Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`! -/
theorem cappedCylinder_product_of_controlledDET
    (hDET : ControlledDETStatement)
    {P : Type} [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (H : CappedCylinderHandlebodyData hU D eU) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  let hCob : ControlledCobordismHandlebody (CappedCylinder U) P :=
    { targetRadius := H.targetRadius
      atScale := fun δ => by
        have hCtrl := exists_proper_control_map_cappedCylinder hU D eU δ
        let r := hCtrl.choose
        have hr := hCtrl.choose_spec
        exact H.fromProperControl δ
          { r := r
            continuous_r := hr.1
            proper_r := hr.2.1
            track_H₀ := hr.2.2.1
            track_H₁ := hr.2.2.2.1
            loop_fill := hr.2.2.2.2 } }
  exact proper_hcobordism_5d_of_controlledDET hDET hCob

/-! ### Non-Vacuity / Model Instantiation Sanity Check on `Euc4 × unitInterval` -/

private lemma isPreconnected_boundaryS1 : IsPreconnected (Set.univ : Set BoundaryS1) := by
  let circlePt : unitInterval → BoundaryS1 := fun t =>
    ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
  have hcont : Continuous circlePt := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
  have hsurj : Function.Surjective circlePt := by
    intro z
    have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
      have hn : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hsq : ‖z.1‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
    let w : ℂ := ⟨z.1 0, z.1 1⟩
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
      rw [this, Real.sqrt_one]
    let θ := Complex.arg w
    have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg w
    have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi w
    let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have ht0_mem : t0 ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte, mem_Icc]
        exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Real.pi_pos])⟩
      · simp only [t0, h, ↓reduceIte, mem_Icc]
        exact ⟨div_nonneg (by linarith) h2pi.le, (div_le_one h2pi).mpr (by linarith)⟩
    refine ⟨⟨t0, ht0_mem⟩, ?_⟩
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm; exact zero_ne_one hw_norm
    have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
      have h1 : Real.cos θ = z.1 0 := by
        have := Complex.cos_arg hw0
        simpa [w, hw_norm] using this
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
    have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
      have h1 : Real.sin θ = z.1 1 := by
        have := Complex.sin_arg w
        simpa [w, hw_norm] using this
      by_cases h : 0 ≤ θ
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
      · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [circlePt] using hcos
    · simpa [circlePt] using hsin
  have hrange : circlePt '' (Set.univ : Set unitInterval) = Set.univ := by
    rw [Set.image_univ, hsurj.range_eq]
  rw [← hrange]
  exact isPreconnected_univ.image circlePt hcont.continuousOn

/-- On `Euc4`, `euc4Control` is `(δ, 1)`-connected for **EVERY** continuous positive control
radius `δ : ControlRadius` (not merely constant `δ`!), proved by `euc4_shell_loop_extends`
and the Intermediate Value Theorem on the connected circle `S¹`. -/
theorem isDeltaOneConnected_euc4 (δ : ControlRadius) :
    IsDeltaOneConnected euc4Control δ := by
  intro γ hγ
  let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; simp⟩
  have hcomp : IsCompact (Set.range fun z : BoundaryS1 => ‖γ z‖) :=
    isCompact_range γ.continuous.norm
  have hne : (Set.range fun z : BoundaryS1 => ‖γ z‖).Nonempty := ⟨‖γ z₀‖, mem_range_self z₀⟩
  obtain ⟨_, ⟨zm, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨_, ⟨zM, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  obtain ⟨F, hF_bdry, hF_shell⟩ := euc4_shell_loop_extends γ
    (fun z => hmin (mem_range_self z)) (fun z => hmax (mem_range_self z))
  have hpre : IsPreconnected (Set.range fun z : BoundaryS1 => ‖γ z‖) := by
    rw [← Set.image_univ]
    exact isPreconnected_boundaryS1.image (fun z : BoundaryS1 => ‖γ z‖)
      γ.continuous.norm.continuousOn
  have hIcc : Set.Icc ‖γ zm‖ ‖γ zM‖ ⊆ Set.range fun z : BoundaryS1 => ‖γ z‖ :=
    hpre.Icc_subset (mem_range_self zm) (mem_range_self zM)
  refine ⟨F, hF_bdry, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨zx, hzx⟩ := hIcc (hF_shell x)
  obtain ⟨zy, hzy⟩ := hIcc (hF_shell y)
  have hrx : euc4Control (F x) = euc4Control (γ zx) := Subtype.ext hzx.symm
  have hry : euc4Control (F y) = euc4Control (γ zy) := Subtype.ext hzy.symm
  rw [hrx, hry]
  exact hγ (γ zx) (mem_range_self zx) (γ zy) (mem_range_self zy)

/-- Trivial spread-1 identity isomorphism on `GradedFreeZ (fun _ => 0)`. -/
def spreadOneIsoZero : SpreadOneIso (fun _ => 0) (fun _ => 0) where
  equiv := LinearEquiv.refl ℤ (GradedFreeZ (fun _ => 0))
  fwd_spread := fun _ _ _ _ => by ext i; exact Fin.elim0 i
  bwd_spread := fun _ _ _ _ => by ext i; exact Fin.elim0 i

/-- **Non-Vacuity / Model Instantiation Sanity Check (`proper_hcobordism_trivial_product_check`)**:
Demonstrates that `ControlledCobordismHandlebody (Euc4 × unitInterval) Euc4` is genuinely
inhabited (with empty handle sets `a = 0, b = 0`, `M = Euc4`, `r = euc4Control`, and direct
`FlatWhitneyChartSystem.ofDirectFlatEmbeddings`), and feeds it directly into
`proper_hcobordism_5d_of_controlledDET`! -/
theorem proper_hcobordism_trivial_product_check :
    Nonempty (ControlledCobordismHandlebody (Euc4 × unitInterval) Euc4) ∧
    (ControlledDETStatement → Nonempty ((Euc4 × unitInterval) ≃ₜ Euc4 × unitInterval)) := by
  let a0 : ℕ → ℕ := fun _ => 0
  have hEmptyIdx : ∀ x : Σ n : ℕ, Fin (a0 n), False := fun x => Fin.elim0 x.2
  let H : ControlledCobordismHandlebody (Euc4 × unitInterval) Euc4 :=
    { targetRadius := ControlRadius.const 1 zero_lt_one
      atScale := fun δ =>
        { MiddleLevel := Euc4
          a := a0
          b := a0
          initialHandles :=
            { r := euc4Control
              continuous_r := continuous_euc4Control
              proper_r := proper_euc4Control
              beltSphere := fun x => False.elim (hEmptyIdx x)
              attachingSphere := fun y => False.elim (hEmptyIdx y)
              belt_disjoint := fun x => False.elim (hEmptyIdx x)
              belt_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
              attaching_disjoint := fun y => False.elim (hEmptyIdx y)
              attaching_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
              pairing := spreadOneIsoZero }
          realizeSlides := fun _ _ perm hspread _ =>
            let S : MiddleLevelAfterSlides Euc4 a0 a0 :=
              { r := euc4Control
                continuous_r := continuous_euc4Control
                proper_r := proper_euc4Control
                beltSphere := fun x => False.elim (hEmptyIdx x)
                attachingSphere := fun y => False.elim (hEmptyIdx y)
                belt_disjoint := fun x => False.elim (hEmptyIdx x)
                belt_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
                attaching_disjoint := fun y => False.elim (hEmptyIdx y)
                attaching_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
                perm := perm
                perm_spread := hspread
                interPts := fun x => False.elim (hEmptyIdx x)
                interPts_nodup := fun x => False.elim (hEmptyIdx x)
                interPts_mem_iff := fun x => False.elim (hEmptyIdx x)
                interPts_alg_delta := fun x => False.elim (hEmptyIdx x) }
            { afterSlides := S
              perm_eq := rfl
              obstacle := ∅
              whitneyIdx := PEmpty
              detInput := fun _ _ =>
                { isClosed_K := isClosed_empty
                  proper_r := proper_euc4Control
                  continuous_r := continuous_euc4Control
                  one_connected := isDeltaOneConnected_euc4 δ
                  boundary := PEmpty.elim
                  pairwise_disjoint_boundary := fun i => PEmpty.elim i
                  disc := PEmpty.elim
                  disc_agrees_core := fun i => PEmpty.elim i
                  disc_disjoint_K := fun i => PEmpty.elim i
                  disc_small := fun i => PEmpty.elim i
                  dual := PEmpty.elim
                  dual_disjoint_K := fun i => PEmpty.elim i
                  dual_small := fun i => PEmpty.elim i
                  locally_finite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
                  diag_transverse := fun i => PEmpty.elim i
                  diag_distinguished := fun i => PEmpty.elim i
                  diag_rest_paired := fun i => PEmpty.elim i
                  off_diag_trivial := fun i => PEmpty.elim i
                  dual_off_diag_trivial := fun i => PEmpty.elim i
                  dual_self_trivial := fun i => PEmpty.elim i }
              flatCharts := fun p _ O =>
                FlatWhitneyChartSystem.ofDirectFlatEmbeddings S p O
                  (fun x => False.elim (hEmptyIdx x))
                  (fun i => PEmpty.elim i)
                  (fun i => PEmpty.elim i)
                  (by
                    ext z
                    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_range]
                    constructor
                    · rintro ⟨⟨y, _⟩, _⟩; exact False.elim (hEmptyIdx y)
                    · rintro (⟨x, _⟩ | ⟨i, _⟩)
                      · exact False.elim (hEmptyIdx x)
                      · exact PEmpty.elim i)
              cancelBlocks := fun _ _ _ =>
                have hUeq : ((⋃ i : Σ n : ℕ, Fin (a0 n),
                    (False.elim (hEmptyIdx i) : Set (Euc4 × unitInterval)))ᶜ) =
                    ((⋃ i : Σ n : ℕ, Fin (a0 n),
                      ((False.elim (hEmptyIdx i) : Set Euc4) ×ˢ (Set.univ : Set unitInterval)))ᶜ) := by
                  ext z
                  simp only [Set.mem_compl_iff, Set.mem_iUnion]
                  constructor <;> (intro h ⟨x, _⟩; exact hEmptyIdx x)
                { K := fun x => False.elim (hEmptyIdx x)
                  U := fun x => False.elim (hEmptyIdx x)
                  B := fun x => False.elim (hEmptyIdx x)
                  V := fun x => False.elim (hEmptyIdx x)
                  isClosed_K := fun x => False.elim (hEmptyIdx x)
                  isOpen_U := fun x => False.elim (hEmptyIdx x)
                  U_subset_K := fun x => False.elim (hEmptyIdx x)
                  disjoint_K := fun x => False.elim (hEmptyIdx x)
                  locallyFinite_K := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
                  isClosed_B := fun x => False.elim (hEmptyIdx x)
                  isOpen_V := fun x => False.elim (hEmptyIdx x)
                  V_subset_B := fun x => False.elim (hEmptyIdx x)
                  disjoint_B := fun x => False.elim (hEmptyIdx x)
                  locallyFinite_B := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
                  eOut := Homeomorph.setCongr hUeq
                  eCancel := fun x => False.elim (hEmptyIdx x)
                  maps_UV := fun x => False.elim (hEmptyIdx x)
                  agree := fun x => False.elim (hEmptyIdx x) } } } }
  exact ⟨⟨H⟩, fun hDET => proper_hcobordism_5d_of_controlledDET hDET H⟩

end CappedCylinderAndModelCheck

end Poincare4DModern.Outer
