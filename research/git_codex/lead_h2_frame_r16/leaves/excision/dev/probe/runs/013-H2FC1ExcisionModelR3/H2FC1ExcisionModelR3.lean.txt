import H2FC1CompactExcisionR3

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton ProperCobordism H1.Handle H1.Handle.I4X
open DifferentialGeometry.Topology

private abbrev cap : Opens Euclidean4 := ⊤
private abbrev T := W cap

private def product : T ≃ₜ Euclidean4 × unitInterval where
  toFun := Subtype.val
  invFun := fun p => ⟨p,Or.inr (by simp [cap])⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private def radius (x : T) : ℝ := ‖x.val.1‖
private def exterior : Set T := {x | 1 ≤ radius x}
private def ringBand : Set T := {x | radius x ∈ Icc (1 : ℝ) 2}

private theorem radius_continuous : Continuous radius :=
  (continuous_fst.comp continuous_subtype_val).norm

private theorem exterior_closed : IsClosed exterior :=
  isClosed_le continuous_const radius_continuous

private theorem exterior_frontier : frontier exterior = {x | radius x = 1} := by
  let f := Prod.fst ∘ product
  have hopen : IsOpenMap f := isOpenMap_fst.comp product.isOpenMap
  have hcont : Continuous f := continuous_fst.comp product.continuous
  have he : exterior = f ⁻¹' (ball (0 : Euclidean4) 1)ᶜ := by
    ext x
    change (1 ≤ ‖x.val.1‖) ↔ x.val.1 ∉ ball (0 : Euclidean4) 1
    simp [dist_zero_right,not_lt]
  have hpre (A : Set Euclidean4) : frontier (f ⁻¹' A) = f ⁻¹' frontier A := by
    simp only [frontier,preimage_sdiff,hopen.preimage_closure_eq_closure_preimage hcont,
      hopen.preimage_interior_eq_interior_preimage hcont]
  rw [he,hpre,frontier_compl,frontier_ball _ (by norm_num)]
  ext x
  exact mem_sphere_zero_iff_norm

private def dropBy (r : ℝ) : ℝ := min (max (r-1) 0) (max (3-r) 0)

private theorem dropBy_nonneg (r : ℝ) : 0 ≤ dropBy r :=
  le_min (le_max_right _ _) (le_max_right _ _)

private theorem dropBy_low {r : ℝ} (hr : r ≤ 1) : dropBy r = 0 := by
  unfold dropBy
  rw [max_eq_right (sub_nonpos.mpr hr),min_eq_left (le_max_right _ _)]

private theorem dropBy_band {r : ℝ} (hr : 1 ≤ r) (hs : r ≤ 2) : dropBy r = r-1 := by
  unfold dropBy
  rw [max_eq_left (sub_nonneg.mpr hr),max_eq_left (by linarith : 0 ≤ 3-r)]
  exact min_eq_left (by linarith)

private def radialFactor (s : unitInterval) (x : T) : ℝ :=
  1 - s.val * dropBy (radius x) / max (radius x) 1

private def radialPush : C(unitInterval × T,T) :=
  ⟨fun p => product.symm (radialFactor p.1 p.2 • p.2.val.1,p.2.val.2),by
    have hd : Continuous dropBy := by unfold dropBy; fun_prop
    have hr : Continuous (fun p : unitInterval × T => radius p.2) :=
      radius_continuous.comp continuous_snd
    have hf : Continuous (fun p : unitInterval × T => radialFactor p.1 p.2) := by
      unfold radialFactor
      have hval : Continuous (fun p : unitInterval × T => p.1.val) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_const.sub ((hval.mul (hd.comp hr)).div (hr.max continuous_const)
        (fun p => (lt_of_lt_of_le zero_lt_one (le_max_right (radius p.2) 1)).ne'))
    exact product.symm.continuous.comp
      ((hf.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

private theorem radial_fixed (s : unitInterval) {x : T} (hx : radius x ≤ 1) :
    radialPush (s,x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · change radialFactor s x • x.val.1 = x.val.1
    simp [radialFactor,dropBy_low hx]
  · rfl

private theorem radius_push_ge (s : unitInterval) {x : T} (hx : 1 ≤ radius x) :
    radius (radialPush (s,x)) = radius x - s.val * dropBy (radius x) := by
  let r := radius x
  have hrd : dropBy r ≤ r-1 :=
    (min_le_left _ _).trans (le_of_eq (max_eq_left (sub_nonneg.mpr hx)))
  have h0 := dropBy_nonneg r
  have hrs : 0 < r := zero_lt_one.trans_le hx
  have hmul : s.val * dropBy r ≤ dropBy r :=
    mul_le_of_le_one_left h0 s.property.2
  have hfactor : 0 ≤ radialFactor s x := by
    change 0 ≤ 1 - s.val * dropBy r / max r 1
    rw [max_eq_left hx]
    exact sub_nonneg.mpr ((div_le_iff₀ hrs).2 (by linarith))
  change ‖radialFactor s x • x.val.1‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hfactor]
  change (1 - s.val * dropBy r / max r 1) * r = r - s.val * dropBy r
  rw [max_eq_left hx,sub_mul,div_mul_cancel₀ _ hrs.ne',one_mul]

private theorem ringBand_compact : IsCompact ringBand := by
  have hclosed : IsClosed ringBand := isClosed_Icc.preimage radius_continuous
  have hcomp : IsCompact (product.symm '' (closedBall (0 : Euclidean4) 2 ×ˢ
    (univ : Set unitInterval))) :=
    ((isCompact_closedBall _ _).prod isCompact_univ).image product.symm.continuous
  apply hcomp.of_isClosed_subset hclosed
  intro x hx
  refine ⟨product x,⟨?_,mem_univ _⟩,product.symm_apply_apply _⟩
  exact mem_closedBall_zero_iff.mpr hx.2

private theorem exterior_push : FrontierPush exterior := by
  refine ⟨ringBand,radialPush,ringBand_compact,fun _ hx => hx.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hh : x ∈ {y | radius y = 1} := exterior_frontier ▸ hx
    have hi : {y : T | radius y < 2} ⊆ compactSide exterior ∪ ringBand := by
      intro y hy
      by_cases h : 1 ≤ radius y
      · exact Or.inr ⟨h,le_of_lt hy⟩
      · exact Or.inl (fun hi => h (show y ∈ exterior from interior_subset hi))
    apply interior_maximal hi (isOpen_lt radius_continuous continuous_const)
    change radius x < 2
    change radius x = 1 at hh
    rw [hh]
    norm_num
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · change radialFactor 0 x • x.val.1 = x.val.1
      simp [radialFactor]
    · rfl
  · intro s x hx
    change 1 ≤ radius (radialPush (s,x))
    rw [radius_push_ge s hx]
    have hd : dropBy (radius x) ≤ radius x-1 := by
      unfold dropBy
      rw [max_eq_left (sub_nonneg.mpr hx)]
      exact min_le_left _ _
    linarith [mul_le_of_le_one_left (dropBy_nonneg (radius x)) s.property.2]
  · intro s x hx
    apply radial_fixed
    by_contra! h
    apply hx
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((isOpen_lt continuous_const radius_continuous).mem_nhds h)
      (fun y hh => show y ∈ exterior from le_of_lt (show 1 < radius y from hh))
  · intro s wall x hx
    rcases wall with _ | _ <;>
      simp only [sideSet,ha_range_bottom,ha_range_top,mem_ofPred_eq] at hx ⊢ <;> exact hx
  · intro s x hx
    change radius (radialPush (s,x)) ∈ Icc (1 : ℝ) 2
    rw [radius_push_ge s hx.1,dropBy_band hx.1 hx.2]
    exact ⟨by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hx.1) s.property.2],
      by linarith [hx.2,mul_nonneg s.property.1 (sub_nonneg.mpr hx.1)]⟩
  · intro x hx
    rw [exterior_frontier]
    change radius (radialPush (1,x)) = 1
    rw [radius_push_ge 1 hx.1,dropBy_band hx.1 hx.2]
    norm_num

/-- NON-VACUOUS actual radial closed pair. Both comparisons apply, and
the active frontier meets the bottom wall. -/
theorem c1_radial_model_excision_R3 :
    (frontier exterior ∩ sideSet cap .bottom).Nonempty ∧
    (∀ k, Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion exterior)
      (minusBoundary_maps 0 exterior))) ∧
    (∀ k, Bijective (integralRelativeHomologyMap k
      (inc (compactSide exterior) (ambientBase 0 exterior) subset_union_right)
      (compactSide_maps 0 exterior))) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single,PiLp.norm_single]
  refine ⟨⟨bottom (cap : Set Euclidean4) (EuclideanSpace.single 0 1),?_,
    mem_range_self _⟩,?_ ,?_⟩
  · rw [exterior_frontier]
    exact hnorm
  · intro k
    exact c1_tail_excision_of_buffer_R3 k 0 exterior_closed
      (collarBuffer_of_frontierPush 0 exterior_closed exterior_push)
  · intro k
    exact c1_compact_excision_of_frontier_push_R3 k 0 exterior_closed exterior_push

end Poincare4D.H2F
