import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_MiddleLevelLoopFilling5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Slowly coarsening a proper control function for a locally finite compact family.
The proof uses the piecewise-linear grid construction from
BKKPR20_Step3_MiddleLevelLoopFilling5D, generalized to any relation bounded on
sublevels. A second rescaling can then impose the required chain radii. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped BigOperators NNReal

private def slfGridInterpolation (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  a n + (x - n) * (a (n + 1) - a n)

private theorem slfGridInterpolation_eq (a : ℕ → ℝ) {x : ℝ} {n : ℕ}
    (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n : ℝ) + 1) :
    slfGridInterpolation a x = a n + (x - n) * (a (n + 1) - a n) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx
  by_cases h : x < (n : ℝ) + 1
  · have hn : ⌊x⌋₊ = n := Nat.floor_eq_iff (by positivity : 0 ≤ x) |>.2 ⟨hx, h⟩
    simp [slfGridInterpolation, hn]
  · have he : x = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [he, slfGridInterpolation, Nat.floor_natCast]
    push_cast
    ring

private theorem slfGridInterpolation_bounds {a : ℕ → ℝ} (ha : Monotone a)
    {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n : ℝ) + 1) :
    a n ≤ slfGridInterpolation a x ∧ slfGridInterpolation a x ≤ a (n + 1) := by
  rw [slfGridInterpolation_eq a hx hx']
  have hd := sub_nonneg.mpr (ha (Nat.le_succ n))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) hd)
  · have hm := mul_le_mul_of_nonneg_right (show x - n ≤ 1 by linarith) hd
    linarith

private theorem continuous_slfGridInterpolation (a : ℕ → ℝ) :
    Continuous (fun x : HalfLine => slfGridInterpolation a x.1) := by
  let I : ℕ → Set HalfLine := fun n => Subtype.val ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1)
  have hf : LocallyFinite I := by
    intro x
    let U : Set HalfLine := {y | y.1 < x.1 + 1}
    refine ⟨U, (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (show x ∈ U from lt_add_one x.1), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (x.1 + 1)
    apply (finite_lt_nat N).subset
    rintro n ⟨y, hy, hy'⟩
    exact_mod_cast hy.1.trans_lt (hy'.trans hN)
  have hcov : ⋃ n, I n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x.1⌋₊, Nat.floor_le x.2, (Nat.lt_floor_add_one x.1).le⟩
  apply hf.continuous hcov (fun _ => isClosed_Icc.preimage continuous_subtype_val)
  intro n
  have hc : Continuous (fun x : HalfLine => a n + (x.1 - n) * (a (n + 1) - a n)) := by
    fun_prop
  refine hc.continuousOn.congr ?_
  intro x hx
  exact slfGridInterpolation_eq a hx.1 hx.2

private theorem strictMono_slfGridInterpolation {a : ℕ → ℝ} (ha : StrictMono a) :
    StrictMono (fun x : HalfLine => slfGridInterpolation a x.1) := by
  intro x y hxy
  let n := ⌊x.1⌋₊
  let m := ⌊y.1⌋₊
  have hx := Nat.floor_le x.2
  have hy := Nat.floor_le y.2
  have hx' := Nat.lt_floor_add_one x.1
  have hy' := Nat.lt_floor_add_one y.1
  have hxy' : x.1 < y.1 := hxy
  have hnm : n ≤ m := Nat.floor_mono hxy'.le
  change slfGridInterpolation a x.1 < slfGridInterpolation a y.1
  rcases hnm.eq_or_lt with he | hl
  · change n = m at he
    rw [slfGridInterpolation_eq a hx hx'.le, slfGridInterpolation_eq a hy hy'.le]
    change a n + (x.1 - n) * (a (n + 1) - a n) <
      a m + (y.1 - m) * (a (m + 1) - a m)
    rw [← he]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hxy' _)
      (sub_pos.mpr (ha (Nat.lt_succ_self n)))) _
  · calc
      slfGridInterpolation a x.1 < a (n + 1) := by
        rw [slfGridInterpolation_eq a hx hx'.le]
        have h := mul_lt_mul_of_pos_right (show x.1 - n < 1 by
          change x.1 < (n : ℝ) + 1 at hx'
          linarith) (sub_pos.mpr (ha (Nat.lt_succ_self n)))
        change a n + (x.1 - n) * (a (n + 1) - a n) < a (n + 1)
        linarith
      _ ≤ a m := ha.monotone hl
      _ ≤ slfGridInterpolation a y.1 :=
        (slfGridInterpolation_bounds ha.monotone hy hy'.le).1

/-- Coarsen a half-line control function nonexpansively so that every pair in a
relation bounded on sublevels has coarsened control difference at most two.
The coarsening itself is proper, continuous and monotone. -/
theorem exists_slow_coarsening_of_bounded_relation
    {M : Type*} (b : M → HalfLine) (Rel : M → M → Prop)
    (hex : ∀ t : ℝ, ∃ B : ℝ, ∀ x y, (b y).1 ≤ t → Rel x y → (b x).1 ≤ B) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ x y, Rel x y → (τ (b x)).1 ≤ (τ (b y)).1 + 2 := by
  classical
  choose B hB using hex
  let a : ℕ → ℝ := Nat.rec 0 (fun n u => max (u + 1) (B (n + u)))
  have ha0 : a 0 = 0 := rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  let F (x : HalfLine) : HalfLine := ⟨x.1 + slfGridInterpolation a x.1, by
    have ha0' : 0 ≤ a ⌊x.1⌋₊ := ha0.ge.trans (ha.monotone (Nat.zero_le _))
    have h := slfGridInterpolation_bounds ha.monotone (Nat.floor_le x.2) (Nat.lt_floor_add_one x.1).le
    exact add_nonneg x.2 (ha0'.trans h.1)⟩
  have hF : Continuous F := (continuous_subtype_val.add (continuous_slfGridInterpolation a)).subtype_mk _
  have hFm := strictMono_slfGridInterpolation ha
  have hFs : StrictMono F := fun x y h =>
    (show (F x).1 < (F y).1 from add_lt_add (show x.1 < y.1 from h) (hFm h))
  let natPoint (n : ℕ) : HalfLine := ⟨n, Nat.cast_nonneg _⟩
  have hnode (n : ℕ) : (F (natPoint n)).1 = n + a n := by
    change (n : ℝ) + slfGridInterpolation a n = _
    rw [slfGridInterpolation_eq a le_rfl (le_add_of_nonneg_right zero_le_one)]
    ring
  have hsurj : Surjective F := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x.1
    have hpre : IsPreconnected (range fun s : HalfLine => (F s).1) := by
      let : PreconnectedSpace HalfLine := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
      rw [← image_univ]
      exact isPreconnected_univ.image _ (continuous_subtype_val.comp hF).continuousOn
    have hlo : (F (natPoint 0)).1 ≤ x.1 := by rw [hnode, ha0, Nat.cast_zero, add_zero]; exact x.2
    have hhi : x.1 ≤ (F (natPoint n)).1 := by
      rw [hnode]
      exact hn.le.trans (le_add_of_nonneg_right (ha0.ge.trans (ha.monotone (Nat.zero_le _))))
    obtain ⟨y, hy⟩ := hpre.Icc_subset (mem_range_self (natPoint 0)) (mem_range_self (natPoint n)) ⟨hlo, hhi⟩
    exact ⟨y, Subtype.ext hy⟩
  let o : HalfLine ≃o HalfLine := StrictMono.orderIsoOfSurjective F hFs hsurj
  let τ : HalfLine → HalfLine := o.symm
  have hl (x y : HalfLine) (hxy : x ≤ y) : (τ y).1 - (τ x).1 ≤ y.1 - x.1 := by
    have h := hFm.monotone (o.symm.monotone hxy)
    have hx : (τ x).1 + slfGridInterpolation a (τ x).1 = x.1 :=
      congrArg Subtype.val (o.apply_symm_apply x)
    have hy : (τ y).1 + slfGridInterpolation a (τ y).1 = y.1 :=
      congrArg Subtype.val (o.apply_symm_apply y)
    change slfGridInterpolation a (τ x).1 ≤ slfGridInterpolation a (τ y).1 at h
    linarith
  have hτ : LipschitzWith 1 τ := LipschitzWith.mk_one fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · have h' : (τ x).1 ≤ (τ y).1 := o.symm.monotone h
      rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (show x.1 ≤ y.1 from h))]
      linarith [hl x y h]
    · have h' : (τ y).1 ≤ (τ x).1 := o.symm.monotone h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (show y.1 ≤ x.1 from h))]
      exact hl y x h
  have hτp : IsProperMap τ := isProperMap_iff_isCompact_preimage.2 ⟨hτ.continuous, fun K hK => by
    have he : τ ⁻¹' K = F '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨τ x, hx, o.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change o.symm (o y) ∈ K
        rwa [o.symm_apply_apply]
    rw [he]
    exact hK.image hF⟩
  refine ⟨τ, hτ, hτp, fun x y hxy => ?_⟩
  let n := ⌊(τ (b y)).1⌋₊
  have hn : (n : ℝ) ≤ (τ (b y)).1 := Nat.floor_le (τ (b y)).2
  have hn' : (τ (b y)).1 ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hy : (b y).1 ≤ ((n + 1 : ℕ) : ℝ) + a (n + 1) := by
    rw [← hnode]
    exact show b y ≤ o (natPoint (n + 1)) from
      (o.symm_apply_le.mp (show τ (b y) ≤ natPoint (n + 1) from hn'))
  have hx := hB _ x y hy hxy
  have hax : B (((n + 1 : ℕ) : ℝ) + a (n + 1)) ≤ a (n + 2) := le_max_right _ _
  have hxn : (τ (b x)).1 ≤ ((n + 2 : ℕ) : ℝ) := by
    change o.symm (b x) ≤ natPoint (n + 2)
    apply o.symm_apply_le.mpr
    change (b x).1 ≤ (F (natPoint (n + 2))).1
    rw [hnode]
    exact (hx.trans hax).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  push_cast at hxn
  linarith

/-- For a locally finite compact family, a proper control function can be slowed
so that every member has control diameter at most two. The coarsening preserves
any pre-existing bound on the distance of two base radii by being 1-Lipschitz.
In particular it preserves a bounded loop-filling estimate before the second
rescaling to a DET control radius. -/
theorem exists_slow_coarsening_for_locallyFinite_compact_family
    {M ι : Type*} [TopologicalSpace M]
    (b : M → HalfLine) (hb : IsProperMap b)
    (K : ι → Set M) (hc : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ i x, x ∈ K i → ∀ y, y ∈ K i →
        |(τ (b x)).1 - (τ (b y)).1| ≤ 2 := by
  classical
  let Rel : M → M → Prop := fun x y => ∃ i, x ∈ K i ∧ y ∈ K i
  have hex (t : ℝ) : ∃ B : ℝ, ∀ x y, (b y).1 ≤ t → Rel x y → (b x).1 ≤ B := by
    let I : Set HalfLine := {x | x.1 ≤ t}
    have hI : IsCompact I := by
      have he : (Subtype.val : HalfLine → ℝ) '' I = Icc 0 t := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.2, hx⟩
        · intro hz
          exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (he.symm ▸ isCompact_Icc)
    let J : Set ι := {i | (K i ∩ b ⁻¹' I).Nonempty}
    have hJ : J.Finite := hlf.finite_nonempty_inter_compact (hb.isCompact_preimage hI)
    have hU : IsCompact (⋃ i ∈ J, K i) := hJ.isCompact_biUnion fun i _ => hc i
    obtain ⟨B, hB⟩ := (hU.image (continuous_subtype_val.comp hb.continuous)).bddAbove
    refine ⟨B, fun x y hy hxy => ?_⟩
    obtain ⟨i, hx, hyK⟩ := hxy
    exact hB (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨i, ⟨y, hyK, hy⟩, hx⟩))
  obtain ⟨τ, hτ, hτp, h⟩ := exists_slow_coarsening_of_bounded_relation b Rel hex
  refine ⟨τ, hτ, hτp, fun i x hx y hy => ?_⟩
  have hxy := h x y ⟨i, hx, hy⟩
  have hyx := h y x ⟨i, hy, hx⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A compact locally finite family can be made small at any DET scale while
simultaneously retaining the two-radius filling budget for all pairs at bounded
distance in the original radius. This does not require an original uniform
diameter bound on the family. -/
theorem exists_step3_control_for_locallyFinite_compact_family
    {M ι : Type*} [TopologicalSpace M]
    (b : M → HalfLine) (hb : IsProperMap b)
    (K : ι → Set M) (hc : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K)
    (C : ℝ) (δ_det : ControlRadius) :
    ∃ r : M → HalfLine, Continuous r ∧ Tendsto r (cocompact M) (cocompact HalfLine) ∧
      (∀ i x, x ∈ K i → ∀ y, y ∈ K i →
        dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) ∧
      (∀ x y, |(b x).1 - (b y).1| ≤ C →
        dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) := by
  obtain ⟨τ, hτ, hτp, hK⟩ := exists_slow_coarsening_for_locallyFinite_compact_family b hb K hc hlf
  let b' := τ ∘ b
  have hp := isProperMap_iff_tendsto_cocompact.1 (hτp.comp hb)
  have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  obtain ⟨r, _, hr, hrp, hpair⟩ :=
    exists_proper_controlRescaling_for_step3 b' hp.1 hp.2 (max C 2) hC δ_det
  refine ⟨r, hr, hrp, fun i x hx y hy => (hpair x y ((hK i x hx y hy).trans (le_max_right _ _))).1, ?_⟩
  intro x y hxy
  have h := hτ.dist_le_mul (b x) (b y)
  simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact (hpair x y (h.trans (hxy.trans (le_max_left _ _)))).1

#print axioms exists_slow_coarsening_of_bounded_relation
#print axioms exists_slow_coarsening_for_locallyFinite_compact_family
#print axioms exists_step3_control_for_locallyFinite_compact_family

end Poincare4DModern.Outer
