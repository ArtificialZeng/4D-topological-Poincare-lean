import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SphereAndHandleHomology
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Brouwer Fixed Point Theorem & Invariance of Domain (All Finite Dimensions, Including 4D)

Self-contained, 100% unconditional proofs built on `Poincare4DModern.DiffTop.SphereAndHandleHomology`
(Mathlib 4.35.0 singular homology + barycentric subdivision + excision) and Mathlib's Tietze
extension, Stone–Weierstrass approximation, and Haar measure zero theorems (Terry Tao, 2011):

1. **`no_retraction_stdDisk`**: No continuous retraction `D^n → S^{n-1}` exists for any `n ≥ 1`.
2. **`brouwer_fixed_point_stdDisk`** & **`brouwer_fixed_point_closedBall`**: Every continuous
   self-map of the closed unit ball in any finite-dimensional real inner product space has a fixed
   point.
3. **`invariance_of_domain_open_map`**: Every continuous injective map from an open subset of a
   finite-dimensional real inner product space `E` into `E` has open image.
4. **`isOpenEmbedding_of_continuous_injective_manifold`**: Every continuous injective map `f : U → M`
   from an open subset `U ⊆ E` into any `ChartedSpace E M` is a topological `IsOpenEmbedding`
   (in particular, `IsOpen (Set.range f)` and `U ≃ₜ Set.range f`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open CategoryTheory Metric Set Topology Function MeasureTheory ContinuousLinearMap

/-! ## Part 1 — No-Retraction Theorem & Brouwer Fixed Point Theorem -/

section BrouwerFixedPoint

/-- No continuous retraction exists from `D^1 = [-1, 1]` to `S^0 = {-1, 1}`. -/
theorem no_retraction_stdDisk_one :
    ¬ ∃ r : C(stdDisk 1, stdSphere 0),
      ∀ x : stdSphere 0, r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨r, hr⟩
  let pPos : EucN 1 := WithLp.toLp 2 ![1]
  let pNeg : EucN 1 := WithLp.toLp 2 ![-1]
  have hpPos : pPos ∈ stdSphere 0 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [pPos]
  have hpNeg : pNeg ∈ stdSphere 0 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [pNeg]
  let U : Set (stdSphere 0) := {x : stdSphere 0 | (0 : ℝ) < (x.1 : EucN 1) 0}
  let V : Set (stdSphere 0) := {x : stdSphere 0 | (x.1 : EucN 1) 0 < (0 : ℝ)}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
  have hV_open : IsOpen V :=
    isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
  have hcover : (Set.univ : Set (stdSphere 0)) ⊆ U ∪ V := by
    intro x _
    have hxnorm : ‖(x.1 : EucN 1)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ((x.1 : EucN 1) 0) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (x.1 : EucN 1)
      rw [hxnorm] at h
      simpa using h.symm
    have hne : (x.1 : EucN 1) 0 ≠ 0 := by
      intro h0; rw [h0] at hsq; norm_num at hsq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    change (0 : ℝ) < (x.1 : EucN 1) 0 at hxU
    change (x.1 : EucN 1) 0 < (0 : ℝ) at hxV
    linarith
  have hconn : _root_.IsConnected (Set.range r) :=
    Set.image_univ ▸ (isConnected_univ (α := stdDisk 1)).image r r.continuous.continuousOn
  have hpre : _root_.IsPreconnected (Set.range r) := hconn.isPreconnected
  have hpos_mem : ⟨pPos, hpPos⟩ ∈ Set.range r ∩ U := by
    refine ⟨⟨⟨pPos, Metric.sphere_subset_closedBall hpPos⟩, hr ⟨pPos, hpPos⟩⟩, ?_⟩
    simp [U, pPos]
  have hneg_mem : ⟨pNeg, hpNeg⟩ ∈ Set.range r ∩ V := by
    refine ⟨⟨⟨pNeg, Metric.sphere_subset_closedBall hpNeg⟩, hr ⟨pNeg, hpNeg⟩⟩, ?_⟩
    simp [V, pNeg]
  have hsub : Set.range r ⊆ U ∪ V := fun x _ => hcover (Set.mem_univ x)
  obtain ⟨y, _, hyU, hyV⟩ := hpre U V hU_open hV_open hsub ⟨_, hpos_mem⟩ ⟨_, hneg_mem⟩
  exact Set.disjoint_left.mp hdisj hyU hyV

/-- **No-Retraction Theorem (`D^{k+1} → S^k`, all `k : ℕ`)**:
For `k = 0` by connectedness of `D^1`; for `k ≥ 1` by `H_k(S^k; ℤ) ≅ ℤ` vs `H_k(D^{k+1}; ℤ) = 0`. -/
theorem no_retraction_stdDisk (k : ℕ) :
    ¬ ∃ r : C(stdDisk (k + 1), stdSphere k),
      ∀ x : stdSphere k, r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
  by_cases hk : k = 0
  · subst hk; exact no_retraction_stdDisk_one
  · rintro ⟨r, hr⟩
    let incl : C(stdSphere k, stdDisk (k + 1)) :=
      ⟨fun x => ⟨x.1, Metric.sphere_subset_closedBall x.2⟩,
       continuous_inclusion Metric.sphere_subset_closedBall⟩
    have hcomp : r.comp incl = ContinuousMap.id (stdSphere k) := by
      apply ContinuousMap.ext; intro x; exact hr x
    have hH_id : singHMap incl k ≫ singHMap r k = 𝟙 (singH (stdSphere k) k) := by
      rw [← singHMap_comp, hcomp, singHMap_id]
    have hZero : Limits.IsZero (singH (stdDisk (k + 1)) k) :=
      singH_isZero_of_contractible hk
    have hH_zero : singHMap incl k ≫ singHMap r k = 0 := by
      rw [hZero.eq_of_tgt (singHMap incl k) 0, Limits.zero_comp]
    have hId_zero : (𝟙 (singH (stdSphere k) k) : singH (stdSphere k) k ⟶ _) = 0 :=
      hH_id.symm.trans hH_zero
    let e : singH (stdSphere k) k ≅ ZAb₀ := sphereHomologyTopIsoZ k hk
    have hZ_id_zero : (𝟙 ZAb₀ : ZAb₀ ⟶ ZAb₀) = 0 := by
      calc (𝟙 ZAb₀ : ZAb₀ ⟶ ZAb₀)
          = e.inv ≫ 𝟙 (singH (stdSphere k) k) ≫ e.hom := by simp
        _ = e.inv ≫ 0 ≫ e.hom := by rw [hId_zero]
        _ = 0 := by simp
    have h10 : (1 : ℤ) = 0 := by
      have h := ConcreteCategory.congr_hom hZ_id_zero (1 : ZAb₀)
      simp [ZAb₀] at h
    exact one_ne_zero h10

/-- **Brouwer Fixed Point Theorem on the standard unit `n`-disk `stdDisk n ⊂ EucN n`** (all `n : ℕ`). -/
theorem brouwer_fixed_point_stdDisk (n : ℕ) (f : C(stdDisk n, stdDisk n)) :
    ∃ x : stdDisk n, f x = x := by
  cases n with
  | zero =>
    refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  | succ k =>
    by_contra hno
    push Not at hno
    let v : stdDisk (k + 1) → EucN (k + 1) := fun x => (x : EucN (k + 1)) - (f x : EucN (k + 1))
    have hv_ne : ∀ x : stdDisk (k + 1), v x ≠ 0 := fun x hx =>
      hno x (Subtype.ext (sub_eq_zero.mp hx).symm)
    have hv_norm_pos : ∀ x : stdDisk (k + 1), 0 < ‖v x‖ ^ 2 := fun x =>
      sq_pos_of_pos (norm_pos_iff.mpr (hv_ne x))
    let b : stdDisk (k + 1) → ℝ := fun x => @inner ℝ (EucN (k + 1)) _ (x : EucN (k + 1)) (v x)
    let disc : stdDisk (k + 1) → ℝ := fun x =>
      (b x) ^ 2 + ‖v x‖ ^ 2 * (1 - ‖(x : EucN (k + 1))‖ ^ 2)
    have hdisc_nonneg : ∀ x : stdDisk (k + 1), 0 ≤ disc x := fun x => by
      have hx : ‖(x : EucN (k + 1))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have h1 : 0 ≤ 1 - ‖(x : EucN (k + 1))‖ ^ 2 := by nlinarith [norm_nonneg (x : EucN (k + 1))]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h1)
    let t : stdDisk (k + 1) → ℝ := fun x => (-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2
    let rFun : stdDisk (k + 1) → EucN (k + 1) := fun x => (x : EucN (k + 1)) + t x • v x
    have hr_sphere : ∀ x : stdDisk (k + 1), rFun x ∈ stdSphere k := by
      intro x
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖rFun x‖ ^ 2 = 1 := by
        have hnorm_add : ‖(x : EucN (k + 1)) + t x • v x‖ ^ 2 =
            ‖(x : EucN (k + 1))‖ ^ 2 + 2 * t x * b x + (t x) ^ 2 * ‖v x‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
          have : (|t x| * ‖v x‖) ^ 2 = (t x) ^ 2 * ‖v x‖ ^ 2 := by
            rw [mul_pow, sq_abs]
          rw [this]
          simp only [b]
          ring
        have hvn : ‖v x‖ ^ 2 ≠ 0 := ne_of_gt (hv_norm_pos x)
        have hsqrt : (Real.sqrt (disc x)) ^ 2 = disc x := Real.sq_sqrt (hdisc_nonneg x)
        change ‖(x : EucN (k + 1)) + t x • v x‖ ^ 2 = 1
        rw [hnorm_add]
        dsimp only [t]
        have hnum : ‖(x : EucN (k + 1))‖ ^ 2 * ‖v x‖ ^ 2 +
            2 * (-b x + Real.sqrt (disc x)) * b x +
            (-b x + Real.sqrt (disc x)) ^ 2 = ‖v x‖ ^ 2 := by
          dsimp only [disc] at hsqrt
          nlinarith [hsqrt]
        have hmul : (‖(x : EucN (k + 1))‖ ^ 2 +
            2 * ((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) * b x +
            ((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) ^ 2 * ‖v x‖ ^ 2) * ‖v x‖ ^ 2 =
            1 * ‖v x‖ ^ 2 := by
          have hv0 : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne x)
          have h1 : (2 * ((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) * b x) * ‖v x‖ ^ 2 =
              2 * (-b x + Real.sqrt (disc x)) * b x := by
            field_simp [hv0]
          have h2 : (((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) ^ 2 * ‖v x‖ ^ 2) * ‖v x‖ ^ 2 =
              (-b x + Real.sqrt (disc x)) ^ 2 := by
            field_simp [hv0]
          linarith [add_mul (‖(x : EucN (k + 1))‖ ^ 2 + 2 * ((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) * b x)
            (((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) ^ 2 * ‖v x‖ ^ 2) (‖v x‖ ^ 2),
            add_mul (‖(x : EucN (k + 1))‖ ^ 2) (2 * ((-b x + Real.sqrt (disc x)) / ‖v x‖ ^ 2) * b x) (‖v x‖ ^ 2),
            h1, h2, hnum]
        exact mul_right_cancel₀ hvn hmul
      nlinarith [norm_nonneg (rFun x)]
    have hv_cont : Continuous v := continuous_subtype_val.sub (continuous_subtype_val.comp f.continuous)
    have hb_cont : Continuous b := continuous_subtype_val.inner hv_cont
    have hdisc_cont : Continuous disc :=
      (hb_cont.pow 2).add ((hv_cont.norm.pow 2).mul (continuous_const.sub (continuous_subtype_val.norm.pow 2)))
    have ht_cont : Continuous t :=
      (hb_cont.neg.add (Real.continuous_sqrt.comp hdisc_cont)).div (hv_cont.norm.pow 2)
        (fun x => ne_of_gt (hv_norm_pos x))
    have hrFun_cont : Continuous rFun := continuous_subtype_val.add (ht_cont.smul hv_cont)
    let r : C(stdDisk (k + 1), stdSphere k) :=
      ⟨fun x => ⟨rFun x, hr_sphere x⟩, hrFun_cont.subtype_mk hr_sphere⟩
    refine no_retraction_stdDisk k ⟨r, fun x => ?_⟩
    apply Subtype.ext
    change rFun ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x.1
    have hxnorm : ‖(x.1 : EucN (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hfxnorm : ‖(f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ : EucN (k + 1))‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).2
    have hb_nonneg : 0 ≤ b ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ := by
      dsimp only [b, v]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hxnorm]
      have hcs := real_inner_le_norm (x.1 : EucN (k + 1))
        (f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ : EucN (k + 1))
      rw [hxnorm, one_mul] at hcs
      linarith
    have ht0 : t ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = 0 := by
      dsimp only [t, disc]
      rw [hxnorm]
      have h0 : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
      rw [h0, mul_zero, add_zero, Real.sqrt_sq hb_nonneg]
      simp
    simp only [rFun, ht0, zero_smul, add_zero]

/-- **Brouwer Fixed Point Theorem** on the closed unit ball of ANY finite-dimensional real inner
product space `E`. -/
theorem brouwer_fixed_point_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : closedBall (0 : E) 1 → closedBall (0 : E) 1) (hf : Continuous f) :
    ∃ x : closedBall (0 : E) 1, f x = x := by
  let n := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EucN n := (stdOrthonormalBasis ℝ E).repr
  have hmaps_to : ∀ x : closedBall (0 : E) 1, e x.1 ∈ stdDisk n := fun x => by
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.mp x.2
  have hmaps_symm : ∀ y : stdDisk n, e.symm y.1 ∈ closedBall (0 : E) 1 := fun y => by
    rw [mem_closedBall_zero_iff, e.symm.norm_map]
    exact mem_closedBall_zero_iff.mp y.2
  let g : C(stdDisk n, stdDisk n) :=
    ⟨fun y => ⟨e (f ⟨e.symm y.1, hmaps_symm y⟩).1, hmaps_to _⟩,
     Continuous.subtype_mk
       (e.continuous.comp (continuous_subtype_val.comp
         (hf.comp (Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) hmaps_symm))))
       _⟩
  obtain ⟨y, hy⟩ := brouwer_fixed_point_stdDisk n g
  refine ⟨⟨e.symm y.1, hmaps_symm y⟩, ?_⟩
  apply Subtype.ext
  have hval : e (f ⟨e.symm y.1, hmaps_symm y⟩).1 = y.1 := congrArg Subtype.val hy
  calc (f ⟨e.symm y.1, hmaps_symm y⟩).1
      = e.symm (e (f ⟨e.symm y.1, hmaps_symm y⟩).1) := (e.symm_apply_apply _).symm
    _ = e.symm y.1 := congrArg e.symm hval

end BrouwerFixedPoint

/-! ## Part 2 — Invariance of Domain (Terry Tao, 2011) & Manifold Open-Embedding Lift -/

section InvarianceOfDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a compact set in a nontrivial finite-dimensional real inner product space, any continuous map
can be uniformly approximated by a differentiable (polynomial) map. -/
theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop }
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
      (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  let generator : Set C(E, ℝ) := Set.range coord
  have hgen_diff : ∀ f ∈ generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact hcoord_diff i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have hA_diff : ∀ f ∈ A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have hA_sub : A ≤ D := Algebra.adjoin_le hgen_diff
    exact fun f hf => hA_sub hf
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hequiv : basis.toBasis.equivFunL x ≠ basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : Fin n, basis.toBasis.equivFunL x i ≠ basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact hequiv i
    have hf_mem : coord i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coord i, Set.mem_image_of_mem (fun f => f.1) hf_mem, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    { toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop }
  let coordEquiv := basis.toBasis.equivFunL
  have hpos_symm : 0 < ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n → ℝ := fun _ => 1
    have hw : w ≠ 0 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i = 0 := congr_fun h i
      linarith
    have hw0 : (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) w = 0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have hfalse : coordEquiv (coordEquiv.symm w) = coordEquiv 0 := congrArg coordEquiv hw0
    rw [coordEquiv.apply_symm_apply w, map_zero] at hfalse
    exact hw hfalse
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos hδ (mul_pos zero_lt_two hpos_symm)
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop }
  have hP_bound : ∀ y ∈ U, ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n → ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv (i : Fin n) : |v i| < ε' := by
      have h := (hp_i i).2 y hy
      simpa [v, G_i, Real.norm_eq_abs, dist_eq_norm] using h
    have hnorm_v : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have hP_eq : P y - G y = coordEquiv.symm v := by
      apply coordEquiv.injective
      rw [map_sub, coordEquiv.apply_symm_apply]
      ext i
      change
        (coordEquiv (coordEquiv.symm (fun j => (p_i j : C(E, ℝ)) y)) - coordEquiv (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - coordEquiv (G y) j) i
      rw [coordEquiv.apply_symm_apply]
      rfl
    rw [hP_eq]
    calc ‖coordEquiv.symm v‖
        ≤ C * ‖v‖ := le_opNorm (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) v
      _ < C * ε' := mul_lt_mul_of_pos_left hnorm_v hpos_symm
      _ = δ / 2 := by
          unfold ε'
          field_simp [ne_of_gt hpos_symm]
          exact div_self (ne_of_gt hpos_symm)
      _ < δ := half_lt_self hδ
  have hp_i_diff (i : Fin n) : Differentiable ℝ (p_i i) := hA_diff (p_i i) (hp_i i).1
  have hP_diff : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E).differentiable.comp
      (differentiable_pi.mpr hp_i_diff)
  exact ⟨P, hP_diff, hP_bound⟩

/-- Stability of zero under a bounded perturbation (from Brouwer Fixed Point Theorem). -/
lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hfx : f x ∈ f '' closedBall 0 1 := ⟨x, hx, rfl⟩
    have h := hbound (f x) hfx
    rw [hG_left_inv x hx] at h
    exact h
  have diff_fun_cont_on : ContinuousOn diff_fun (closedBall 0 1) :=
    (continuousOn_id' _).sub (hGtilde_cont.comp hf_cont (mapsTo_image f _))
  obtain ⟨x, hx⟩ := brouwer_fixed_point_closedBall
    (Set.MapsTo.restrict diff_fun (closedBall 0 1) (closedBall 0 1) hMapsTo)
    (ContinuousOn.mapsToRestrict diff_fun_cont_on hMapsTo)
  have hx_eq : (x : E) - Gtilde (f x) = (x : E) := congrArg Subtype.val hx
  exact ⟨f x, ⟨x, x.2, rfl⟩, sub_eq_self.mp hx_eq⟩

omit [FiniteDimensional ℝ E] in
private lemma radialProjection_mem_sep_union_sphere (c : E) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {s : Set E} (hc : c ∉ s) {y : E} (hy : y ∈ s) :
    c + max (epsilon / ‖y - c‖) (1 : ℝ) • (y - c) ∈
      {z ∈ s | ‖z - c‖ ≥ epsilon} ∪ sphere c epsilon := by
  by_cases h : epsilon < ‖y - c‖
  · left
    have hyc : 0 < ‖y - c‖ := hepsilon.trans h
    have hlt : epsilon / ‖y - c‖ < 1 := (div_lt_one hyc).mpr h
    rw [max_eq_right_of_lt hlt, one_smul, add_sub_cancel]
    exact ⟨hy, h.le⟩
  · right
    simp only [not_lt] at h
    have hy_neq_c : c ≠ y := fun hcy => hc (hcy ▸ hy)
    have hleft : 1 ≤ epsilon / ‖y - c‖ :=
      (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr h
    rw [max_eq_left hleft]
    simp [mem_sphere_iff_norm, norm_smul, sub_ne_zero_of_ne hy_neq_c.symm, hepsilon.le]

/-- **Closed-Ball Invariance of Domain**: If `f : closedBall 0 1 → E` is continuous and injective,
then `f 0 ∈ interior (f '' closedBall 0 1)`. -/
theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1)) :
    f 0 ∈ interior (f '' closedBall 0 1) := by
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
    ⟨FEquiv.symm, Continuous.continuous_symm_of_equiv_compact_to_t2
      (continuous_induced_rng.mpr <| ContinuousOn.domRestrict hf_cont)⟩
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : E) 1).image_of_continuousOn hf_cont).isClosed
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := fun y hy => by
    have h := congrFun (congrArg DFunLike.coe hG) ⟨y, hy⟩
    simpa [ContinuousMap.restrict_apply] using h
  have hG0 : (G (f 0) : E) = 0 := by
    have hf0 : f 0 ∈ f '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    have h := hG_eq (f 0) hf0
    have hEq : (⟨f 0, hf0⟩ : f '' closedBall 0 1) = FEquiv ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext rfl
    rw [hEq] at h
    have hval := congrArg Subtype.val h
    simpa [FInvCmap] using hval
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp G.continuous⟩
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congrArg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
      (congrArg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ f '' closedBall 0 1, ‖(G y : E) - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  by_contra hnotinterior
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) :=
    (continuous_subtype_val.comp G.continuous).continuousAt
  rw [Metric.continuousAt_iff] at hG_cont_at_f0
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε / 2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, hc.2⟩⟩
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : dist y (f 0) < twoε := by
      rw [dist_eq_norm, h2εeq]
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq
      linarith
    have hlt := h2ε1 hdist
    rw [hG0, dist_zero_right] at hlt
    exact hlt.le
  let sigma1 : Set E := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  let sigma2 : Set E := sphere c ε
  let sigma := sigma1 ∪ sigma2
  have hsigma1compact : IsCompact sigma1 := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    have hcompl : {y : E | ‖y - c‖ ≥ ε}ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y : E | ‖y - c‖ ≥ ε}ᶜ := hcompl ▸ isOpen_ball
    have himgcompact := (isCompact_closedBall (0 : E) 1).image_of_continuousOn hf_cont
    exact ⟨hballimageclosed.inter ⟨hopen⟩,
      himgcompact.isBounded.subset (Set.sep_subset (f '' closedBall 0 1) _)⟩
  have hsigmacompact : IsCompact sigma := hsigma1compact.union (isCompact_sphere c ε)
  let Phi : E → E := fun y => c + max (ε / ‖y - c‖) (1 : ℝ) • (y - c)
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  have hPhicont : ContinuousOn Phi (f '' closedBall 0 1) := by
    refine continuousOn_const.add (ContinuousOn.smul ?_
      ((continuousOn_id' (f '' closedBall 0 1)).sub continuousOn_const))
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.max
      ((continuous_const.div (continuous_subtype_val.sub continuous_const).norm) fun y => by
        change ‖(y : E) - c‖ ≠ 0
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro hyc
        exact hc2 (hyc ▸ y.property))
      continuous_const
  have hGavoids : ∀ y ∈ sigma1, (G y : E) ≠ 0 := by
    intro y hy hGeq
    have hG_inj_on_image : Set.InjOn G (f '' closedBall 0 1) := by
      intro x hx y' hy' h
      rw [hG_eq x hx, hG_eq y' hy'] at h
      exact congrArg Subtype.val (FEquiv.symm.injective h)
    have hyeq : y = f 0 := by
      have hf0_image : f 0 ∈ f '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have heq : G y = G (f 0) := Subtype.ext (hGeq.trans hG0.symm)
      exact hG_inj_on_image hy.1 hf0_image heq
    rw [Set.mem_sep_iff, hyeq] at hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hc1
    linarith
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := G.continuous.continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    (continuous_subtype_val.comp_continuousOn
      (hGconton.mono (Set.sep_subset (f '' closedBall 0 1) _))).norm
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 0.1 ∧ ∀ y ∈ sigma1, δ ≤ ‖(G y : E)‖ := by
    by_cases hP : sigma1.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hsigma1compact.exists_isMinOn hP hgnormconton1
      let δ := min (normG z) 0.05
      have hδ_pos : 0 < δ := lt_min_iff.mpr ⟨norm_pos_iff.mpr (hGavoids z hz), by norm_num⟩
      have hδ_lt_0_1 : δ < 0.1 := (min_le_right _ 0.05).trans_lt (by norm_num)
      have hδ_lower : ∀ y ∈ sigma1, normG y ≥ δ := fun y hy => (min_le_left _ _).trans (hmin hy)
      exact ⟨δ, hδ_pos, hδ_lt_0_1, hδ_lower⟩
    · exact ⟨0.05, by norm_num, by norm_num, fun y hy => False.elim (hP ⟨y, hy⟩)⟩
  obtain ⟨P, hP_diff, hP_bound⟩ :=
    differentiable_approx_of_continuous hδ1 hsigmacompact (fun y : E => (G y : E)) (by fun_prop)
  have h0_notin_image : (0 : E) ∉ P '' sigma1 := by
    rintro ⟨y, hy, h⟩
    have hG' : ‖(G y : E)‖ ≥ δ := hδ3 y hy
    have hP : ‖P y - (G y : E)‖ < δ := hP_bound y (Set.subset_union_left hy)
    simp only [h, zero_sub, norm_neg] at hP
    linarith
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hP_image_null : volume (P '' sphere c ε) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hP_diff.differentiableOn
      (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  obtain ⟨v, hvnorm, hv1, hv2⟩ : ∃ v : E, ‖v‖ < δ ∧ v ∉ P '' sigma1 ∧ v ∉ P '' sigma2 := by
    rcases sigma1.eq_empty_or_nonempty with hsigma1empty | hsigma1nonempty
    · have hnot_subset2 : ¬ (ball (0 : E) δ ⊆ P '' sigma2) := by
        intro hsub
        have : volume (ball (0 : E) δ) ≤ volume (P '' sigma2) := measure_mono hsub
        rw [show volume (P '' sigma2) = 0 by simpa [sigma2] using hP_image_null] at this
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hδ1)
      rcases Set.not_subset.1 hnot_subset2 with ⟨v, hv_in_ball, hv_notin_sigma2⟩
      exact ⟨v, mem_ball_zero_iff.mp hv_in_ball, by simp [hsigma1empty], hv_notin_sigma2⟩
    · have hP_cont : ContinuousOn (fun u => ‖P u‖) sigma1 := by fun_prop
      obtain ⟨d, hd_mem, hd⟩ := hsigma1compact.exists_isMinOn hsigma1nonempty hP_cont
      have hPd_pos : 0 < ‖P d‖ := norm_pos_iff.mpr fun h0 => h0_notin_image ⟨d, hd_mem, h0⟩
      let k := min ‖P d‖ δ
      have hk_pos : 0 < k := lt_min_iff.mpr ⟨hPd_pos, hδ1⟩
      obtain ⟨v, hvnorm, hv2'⟩ : ∃ a ∈ ball (0 : E) k, a ∉ P '' sphere c ε := by
        rw [← Set.not_subset]
        intro hsub
        have : volume (ball (0 : E) k) ≤ 0 := by rw [← hP_image_null]; exact measure_mono hsub
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hk_pos)
      refine ⟨v, lt_of_lt_of_le (mem_ball_zero_iff.mp hvnorm) (min_le_right _ _), ?_, hv2'⟩
      rintro ⟨x, hx, rfl⟩
      have hle : ‖P d‖ ≤ ‖P x‖ := isMinOn_iff.mp hd x hx
      have hlt : ‖P x‖ < k := mem_ball_zero_iff.mp hvnorm
      linarith [min_le_left ‖P d‖ δ]
  let P' : C(E, E) := { toFun := fun y => P y - v, continuous_toFun := by fun_prop }
  have hv_notin_sigma : v ∉ P '' sigma := by
    rintro ⟨y, hy | hy, h⟩
    · exact hv1 ⟨y, hy, h⟩
    · exact hv2 ⟨y, hy, h⟩
  let Gtilde : E → E := fun y => P' (Phi y)
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    P'.continuous.comp_continuousOn hPhicont
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, Gtilde y ≠ 0 :=
    fun y hy h_eq => hv_notin_sigma ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  have hperturb_bound : ∀ y ∈ f '' closedBall (0 : E) 1, ‖(G y : E) - Gtilde y‖ ≤ 1 := by
    intro y hy
    by_cases hP : ε < ‖y - c‖
    · have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := (div_lt_one (hε1.trans hP)).mpr hP
        simp [Phi, max_eq_right_of_lt hright]
      simp only [Gtilde, hPhi, P', ContinuousMap.coe_mk]
      have h1 : ‖(G y : E) - P y‖ < δ := by
        rw [norm_sub_rev]; exact hP_bound y (Or.inl ⟨hy, hP.le⟩)
      have htri : ‖(G y : E) - (P y - v)‖ ≤ ‖(G y : E) - P y‖ + ‖v‖ := by
        have heq : (G y : E) - (P y - v) = ((G y : E) - P y) + v := by abel
        rw [heq]
        exact norm_add_le _ _
      linarith
    · simp only [not_lt] at hP
      have hy_neq_c : c ≠ y := fun hcy => hc2 (hcy ▸ hy)
      have hleft : 1 ≤ ε / ‖y - c‖ :=
        (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr hP
      have hPhi : Phi y = c + (ε / ‖y - c‖) • (y - c) := by
        simp [Phi, max_eq_left hleft]
      have hyimg : Phi y ∈ sphere c ε := by
        simp [hPhi, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          sub_ne_zero_of_ne hy_neq_c.symm, hε1.le]
      have hP_approx_le : ‖P (Phi y)‖ ≤ ‖(G (Phi y) : E)‖ + δ := by
        have h1 := hP_bound (Phi y) (Or.inr hyimg)
        have h2 := norm_le_norm_add_norm_sub' (P (Phi y)) (G (Phi y) : E)
        linarith
      have hG_phi_small : ‖(G (Phi y) : E)‖ ≤ 0.1 := by
        rw [dist_eq_norm] at hc1
        have hdist : dist (Phi y) (f 0) < twoε := by
          rw [dist_eq_norm, h2εeq]
          calc ‖Phi y - f 0‖
              ≤ ‖Phi y - c‖ + ‖c - f 0‖ := by
                have heq : Phi y - f 0 = (Phi y - c) + (c - f 0) := by abel
                rw [heq]; exact norm_add_le _ _
            _ = ε + ‖c - f 0‖ := by rw [mem_sphere_iff_norm.mp hyimg]
            _ < ε + ε := add_lt_add_right hc1 ε
            _ = 2 * ε := by ring
        have hlt := h2ε1 hdist
        rw [hG0, dist_zero_right] at hlt
        exact hlt.le
      have hGy_small := hG_small y hP
      have htri : ‖(G y : E) - (P (Phi y) - v)‖ ≤ ‖(G y : E)‖ + ‖P (Phi y)‖ + ‖v‖ := by
        have heq : (G y : E) - (P (Phi y) - v) = ((G y : E) - P (Phi y)) + v := by abel
        rw [heq]
        have h1 := norm_add_le ((G y : E) - P (Phi y)) v
        have h2 := norm_sub_le (G y : E) (P (Phi y))
        linarith
      change ‖(G y : E) - (P (Phi y) - v)‖ ≤ 1
      linarith
  obtain ⟨y, hy1, hy2⟩ := hStability_of_zero Gtilde hGtilde_cont hperturb_bound
  exact hGtilde_nonzero y hy1 hy2

/-- **Invariance of Domain Theorem (`E → E`)**: If `U ⊆ E` is open and `f : E → E` is continuous
and injective on `U`, then `f '' U` is open in `E`. -/
theorem invariance_of_domain_open_map (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let ε' := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hclosedball : closedBall x ε' ⊆ U :=
    (closedBall_subset_ball (div_two_lt_of_pos hε)).trans hball
  let g : E → E := fun v => ε' • v + x
  have hg_inj : Function.Injective g := fun u₁ u₂ h => by
    have h1 : ε' • u₁ = ε' • u₂ := add_right_cancel h
    exact smul_right_injective E hε'.ne' h1
  have h_g_eq : g '' closedBall 0 1 = closedBall x ε' := by
    ext z
    simp only [Set.mem_image, mem_closedBall_iff_norm, sub_zero, g]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε']
      nlinarith
    · intro hz
      refine ⟨ε'⁻¹ • (z - x), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε')]
        exact (inv_mul_le_iff₀ hε').mpr (by simpa using hz)
      · rw [smul_smul, mul_inv_cancel₀ hε'.ne', one_smul, sub_add_cancel]
  let e : E → E := f ∘ g
  have hg_cont : Continuous g := by fun_prop
  have he_cont : ContinuousOn e (closedBall 0 1) :=
    (hf_cont.mono hclosedball).comp hg_cont.continuousOn (fun v hv => h_g_eq ▸ ⟨v, hv, rfl⟩)
  have he_inj : Set.InjOn e (closedBall 0 1) := by
    rw [Set.InjOn.comp_iff hg_inj.injOn, h_g_eq]
    exact hf_inj.mono hclosedball
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), interior_subset, isOpen_interior, ?_⟩
  have hsub : e '' closedBall 0 1 ⊆ f '' U := by
    rw [Set.image_comp, h_g_eq]
    exact Set.image_mono hclosedball
  have he0 : e 0 = f x := by simp [e, g]
  exact interior_mono hsub (he0 ▸ h_interior)

/-- **Manifold Invariance of Domain (`U ⊆ E` into ANY `ChartedSpace E M`)**:
Every continuous injective map `f : U → M` from an open subset `U ⊆ E` into a topological manifold
modeled on `E` has open image `Set.range f`! -/
theorem isOpen_image_of_continuousOn_injOn_manifold
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {U : Set E} (hU : IsOpen U) {f : E → M}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, rfl⟩
  let e := chartAt E (f x)
  have hfx_src : f x ∈ e.source := mem_chart_source E (f x)
  let V : Set E := U ∩ f ⁻¹' e.source
  have hV_open : IsOpen V := hf_cont.isOpen_inter_preimage hU e.open_source
  have hxV : x ∈ V := ⟨hxU, hfx_src⟩
  let g : E → E := e ∘ f
  have hg_cont : ContinuousOn g V :=
    e.continuousOn.comp (hf_cont.mono inter_subset_left) (fun z hz => hz.2)
  have hg_inj : Set.InjOn g V := fun z₁ hz₁ z₂ hz₂ hEq =>
    hf_inj hz₁.1 hz₂.1 (e.injOn hz₁.2 hz₂.2 hEq)
  have hgV_open : IsOpen (g '' V) :=
    invariance_of_domain_open_map g V hV_open hg_cont hg_inj
  have hgV_sub_tgt : g '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have himg_eq : e.symm '' (g '' V) = f '' V := by
    ext m
    simp only [Set.mem_image, g, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (e.left_inv hz.2).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e (f z), ⟨z, hz, rfl⟩, e.left_inv hz.2⟩
  have hfV_open : IsOpen (f '' V) := by
    rw [← himg_eq]
    have hpre : e.symm '' (g '' V) = e.source ∩ e ⁻¹' (g '' V) := by
      ext m
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwt : w ∈ e.target := hgV_sub_tgt hw
        exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hw⟩
      · rintro ⟨hm_src, hm_pre⟩
        exact ⟨e m, hm_pre, e.left_inv hm_src⟩
    rw [hpre]
    exact e.continuousOn.isOpen_inter_preimage e.open_source hgV_open
  exact ⟨f '' V, Set.image_mono inter_subset_left, hfV_open, ⟨x, hxV, rfl⟩⟩

/-- **Manifold Open-Embedding Theorem (Invariance of Domain)**:
Every continuous injective map `f : U → M` from an open subset `U ⊆ E` into a topological manifold
modeled on `E` is an `IsOpenEmbedding` (in particular, a homeomorphism onto an open subset of `M`)! -/
theorem isOpenEmbedding_of_continuous_injective_manifold
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {U : Set E} (hU : IsOpen U) {f : U → M}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    Topology.IsOpenEmbedding f := by
  classical
  have hOpenMap : IsOpenMap f := by
    intro W hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, _⟩
    · simp
    · obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp hW
      let V : Set E := U ∩ W₀
      have hV_open : IsOpen V := hU.inter hW₀_open
      let fExt : E → M := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else f w₀
      have hfExt_val : ∀ (x : E) (hx : x ∈ U), fExt x = f ⟨x, hx⟩ := fun x hx => by
        dsimp only [fExt]; exact dite_eq_left hx
      have hfExt_cont : ContinuousOn fExt V := by
        have hcontU : ContinuousOn fExt U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : U.domRestrict fExt = f := by
            ext x; exact hfExt_val x.1 x.2
          rw [heq]
          exact hf_cont
        exact hcontU.mono inter_subset_left
      have hfExt_inj : Set.InjOn fExt V := by
        intro x hx y hy hEq
        rw [hfExt_val x hx.1, hfExt_val y hy.1] at hEq
        exact congrArg Subtype.val (hf_inj hEq)
      have himg_eq : f '' W = fExt '' V := by
        ext m
        simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hxW, rfl⟩
          have hxW₀ : x.1 ∈ W₀ := by
            have : x ∈ Subtype.val ⁻¹' W₀ := hW₀_eq.symm ▸ hxW
            exact this
          exact ⟨x.1, ⟨x.2, hxW₀⟩, hfExt_val x.1 x.2⟩
        · rintro ⟨x, ⟨hxU, hxW₀⟩, rfl⟩
          have hxW : (⟨x, hxU⟩ : U) ∈ W := by
            rw [← hW₀_eq]
            exact hxW₀
          exact ⟨⟨x, hxU⟩, hxW, (hfExt_val x hxU).symm⟩
      rw [himg_eq]
      exact isOpen_image_of_continuousOn_injOn_manifold hV_open hfExt_cont hfExt_inj
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hOpenMap

/-- **Direct `IsOpen` Image Form on Subtypes**: for open `U ⊆ E` and continuous injective `f : U → M`,
`IsOpen (Set.range f)`. -/
theorem isOpen_range_of_continuous_injective_manifold
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {U : Set E} (hU : IsOpen U) {f : U → M}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (Set.range f) :=
  (isOpenEmbedding_of_continuous_injective_manifold hU hf_cont hf_inj).isOpen_range

end InvarianceOfDomain

end Poincare4DModern.DiffTop
