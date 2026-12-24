import Submission.P4D.Port436
import Submission.P4D.TwoHandleModelWindow
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compression of the two precompact sample windows, preserving the whole
expanded source and collar. Only the original flat sample identities are used. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric Function LashofTwoHandleGeometry LashofTwoHandleInitialPatch
open LashofTwoHandleModelWindow DifferentialGeometry.Topology

namespace LashofTwoHandleModelSelfCompression
private abbrev E := Space

private theorem compact_box : IsCompact {x : E | ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 2} := by
  convert (isCompact_closedBall (0 : Plane) 2).prod
    (isCompact_closedBall (0 : Plane) 2) using 1
  ext x
  simp only [mem_prod,mem_closedBall,dist_zero_right,mem_ofPred_eq]

private theorem positive_margin (O : TopologicalSpace.Opens E) (φ : E → ℝ)
    (hφ : Continuous φ)
    (hzero : ∀ x, ‖x.1‖ ≤ 2 → ‖x.2‖ ≤ 2 → φ x ≤ 0 → x ∈ O) :
    ∃ ε > 0, ε < 1/16 ∧ ∀ x, ‖x.1‖ ≤ 2 → ‖x.2‖ ≤ 2 → φ x ≤ ε → x ∈ O := by
  let K : Set E := {x | ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 2} \ (O : Set E)
  have hK : IsCompact K := compact_box.diff O.isOpen
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hφ.continuousOn
    have hp : 0 < φ x := lt_of_not_ge (fun h => hx.2 (hzero x hx.1.1 hx.1.2 h))
    let ε := min (φ x / 2) (1/32)
    have he : 0 < ε := lt_min (by linarith) (by norm_num)
    refine ⟨ε,he,(min_le_right _ _).trans_lt (by norm_num),?_⟩
    intro y hy hy' hle
    by_contra hout
    have hxy : φ x ≤ φ y := hmin ⟨⟨hy,hy'⟩,hout⟩
    have heφ : ε ≤ φ x / 2 := min_le_left _ _
    linarith
  · refine ⟨1/32,by norm_num,by norm_num,?_⟩
    intro x hx hx' _
    by_contra hout
    exact hn ⟨x,⟨⟨hx,hx'⟩,hout⟩⟩

private theorem neighborhood_boxes (D B : TopologicalSpace.Opens E)
    (hD : core ⊆ D) (hB : attaching ⊆ B) :
    ∃ ε > 0, ε < 1/16 ∧
      (∀ x : E, ‖x.1‖ ≤ 1+ε → ‖x.2‖ ≤ 1+ε → x ∈ D) ∧
      (∀ x : E, 1-ε ≤ ‖x.1‖ → ‖x.1‖ ≤ 1+ε → ‖x.2‖ ≤ 1+ε → x ∈ B) := by
  have ha : Continuous (fun x : E => ‖x.1‖) := continuous_fst.norm
  have ht : Continuous (fun x : E => ‖x.2‖) := continuous_snd.norm
  obtain ⟨ε,hε,hεs,hεD⟩ := positive_margin D
    (fun x => max (‖x.1‖-1) (‖x.2‖-1))
    ((ha.sub continuous_const).max (ht.sub continuous_const)) (by
      intro x _ _ h
      exact hD ⟨by linarith [le_max_left (‖x.1‖-1) (‖x.2‖-1)],
        by linarith [le_max_right (‖x.1‖-1) (‖x.2‖-1)]⟩)
  obtain ⟨δ,hδ,hδs,hδB⟩ := positive_margin B
    (fun x => max (|(‖x.1‖)-1|) (‖x.2‖-1))
    ((ha.sub continuous_const).abs.max (ht.sub continuous_const)) (by
      intro x _ _ h
      have hz : |(‖x.1‖)-1| = 0 := le_antisymm
        ((le_max_left _ _).trans h) (abs_nonneg _)
      exact hB ⟨by linarith [abs_eq_zero.mp hz],
        by linarith [le_max_right (|(‖x.1‖)-1|) (‖x.2‖-1)]⟩)
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hηε : η ≤ ε := min_le_left _ _
  have hηδ : η ≤ δ := min_le_right _ _
  have hηs : η < 1/16 := hηε.trans_lt hεs
  refine ⟨η,hη,hηs,?_,?_⟩
  · intro x hx hy
    apply hεD x (by linarith) (by linarith)
    exact max_le (by linarith) (by linarith)
  · intro x hx hx' hy
    apply hδB x (by linarith) (by linarith)
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)

/-- A fixed asymmetric coordinate on the positive collar interval. -/
private def axisCoordinate : ℝ ≃ₜ ℝ where
  toFun s := if s ≤ 1 then 2*(s-1) else s-1
  invFun u := if u ≤ 0 then 1+u/2 else 1+u
  left_inv s := by
    by_cases hs : s ≤ 1
    · simp only [ite_eq_left hs,ite_eq_left (show 2*(s-1) ≤ 0 by linarith)]
      ring
    · simp only [ite_eq_right hs,ite_eq_right (show ¬s-1 ≤ 0 by linarith)]
      ring
  right_inv u := by
    by_cases hu : u ≤ 0
    · simp only [ite_eq_left hu,ite_eq_left (show 1+u/2 ≤ 1 by linarith)]
      ring
    · simp only [ite_eq_right hu,ite_eq_right (show ¬1+u ≤ 1 by linarith)]
      ring
  continuous_toFun := Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const (by intro x hx; simp [hx])
  continuous_invFun := Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const (by intro x hx; simp [hx])

private theorem exists_radius (ε : ℝ) (hε : 0 < ε) (hεs : ε < 1/16) :
    ∃ a : ℝ ≃ₜ ℝ, StrictMono a ∧
      (∀ s : ℝ, s ≤ 1/2 ∨ 2 ≤ s → a s = s) ∧ a 1 = 1 ∧
      (∀ s : ℝ, s ≤ 15/8 → a s < 1+ε) ∧
      (∀ s : ℝ, 9/16 ≤ s → s ≤ 15/8 → 1-ε < a s) := by
  obtain ⟨h,hfix,hsmall,hout⟩ :=
    exists_radial_compression_supported (E := ℝ)
      (δ := ε/2) (ε := ε) (R := 7/8) (S := 1)
      (by linarith) (by linarith) (by linarith) (by norm_num)
  let p : ℝ ≃ₜ ℝ := (axisCoordinate.trans h).trans axisCoordinate.symm
  have hpfix (s : ℝ) (hs : s ≤ 1/2 ∨ 2 ≤ s) : p s = s := by
    have hb : 1 ≤ ‖axisCoordinate s‖ := by
      change 1 ≤ |if s ≤ 1 then 2*(s-1) else s-1|
      rcases hs with hs | hs
      · rw [ite_eq_left (by linarith : s ≤ 1),abs_of_nonpos (by linarith)]
        linarith
      · rw [ite_eq_right (by linarith : ¬s ≤ 1),abs_of_nonneg (by linarith)]
        linarith
    change axisCoordinate.symm (h (axisCoordinate s)) = s
    rw [hout _ hb,axisCoordinate.symm_apply_apply]
  have hpone : p 1 = 1 := by
    have hz : axisCoordinate 1 = 0 := by norm_num [axisCoordinate]
    change axisCoordinate.symm (h (axisCoordinate 1)) = 1
    rw [hz,hfix 0 (by simpa using (half_pos hε).le)]
    norm_num [axisCoordinate]
  have hpc (s : ℝ) (hs : 9/16 ≤ s) (hs' : s ≤ 15/8) : |p s - 1| < ε := by
    have hb : axisCoordinate s ∈ closedBall (0 : ℝ) (7/8) := by
      rw [mem_closedBall_zero_iff]
      change |if s ≤ 1 then 2*(s-1) else s-1| ≤ 7/8
      by_cases hh : s ≤ 1
      · rw [ite_eq_left hh,abs_of_nonpos (by linarith)]
        linarith
      · rw [ite_eq_right hh,abs_of_nonneg (by linarith)]
        linarith
    have hc : |h (axisCoordinate s)| < ε := by simpa only [mem_ball_zero_iff,Real.norm_eq_abs] using hsmall hb
    change |axisCoordinate.symm (h (axisCoordinate s)) - 1| < ε
    change |(if h (axisCoordinate s) ≤ 0 then 1+h (axisCoordinate s)/2
      else 1+h (axisCoordinate s))-1| < ε
    split_ifs with hh
    · rw [show 1+h (axisCoordinate s)/2-1 = h (axisCoordinate s)/2 by ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    · simpa only [add_sub_cancel_left] using hc
  have hm : StrictMono p := by
    rcases p.continuous.strictMono_of_inj p.injective with hm | hm
    · exact hm
    · have hb := hm (by norm_num : (0:ℝ)<2)
      rw [hpfix 0 (by norm_num),hpfix 2 (by norm_num)] at hb
      linarith
  refine ⟨p,hm,hpfix,hpone,?_,?_⟩
  · intro s hs
    have hu := (abs_lt.mp (hpc (15/8) (by norm_num) (by norm_num))).2
    have hup := hm.monotone hs
    linarith
  · intro s hs hs'
    exact (by linarith [(abs_lt.mp (hpc s hs hs')).1])

/-- Lift a supported scalar radius map without division at the zero vector. -/
private def radiusLift (a : ℝ ≃ₜ ℝ) (u : Plane) : Plane :=
  (a (max (1/2) ‖u‖) / max (1/2) ‖u‖) • u

private theorem continuous_radiusLift (a : ℝ ≃ₜ ℝ) : Continuous (radiusLift a) :=
  ((a.continuous.comp (continuous_const.max continuous_norm)).div
    (continuous_const.max continuous_norm)
    (fun u => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne')).smul
      continuous_id

private theorem radiusLift_small (a : ℝ ≃ₜ ℝ)
    (hfix : ∀ s : ℝ, s ≤ 1/2 → a s = s)
    (u : Plane) (hu : ‖u‖ ≤ (1/2:ℝ)) : radiusLift a u = u := by
  rw [radiusLift,max_eq_left hu,hfix (1/2) le_rfl]
  norm_num

private theorem norm_radiusLift (a : ℝ ≃ₜ ℝ) (hm : StrictMono a)
    (hfix : ∀ s : ℝ, s ≤ 1/2 → a s = s) (u : Plane) :
    ‖radiusLift a u‖ = a ‖u‖ := by
  by_cases hu : ‖u‖ ≤ (1/2:ℝ)
  · rw [radiusLift_small a hfix u hu,hfix _ hu]
  · have hn : 0 < ‖u‖ := lt_trans (by norm_num) (lt_of_not_ge hu)
    have ha : 0 < a ‖u‖ := by
      have h := hm hn
      rw [hfix 0 (by norm_num)] at h
      exact h
    rw [radiusLift,max_eq_right (le_of_not_ge hu),norm_smul,
      Real.norm_of_nonneg (div_nonneg ha.le hn.le)]
    exact div_mul_cancel₀ _ hn.ne'

private theorem radiusLift_inverse (a : ℝ ≃ₜ ℝ) (hm : StrictMono a)
    (hfix : ∀ s : ℝ, s ≤ 1/2 → a s = s) (u : Plane) :
    radiusLift a.symm (radiusLift a u) = u := by
  have hbfix (s : ℝ) (hs : s ≤ 1/2) : a.symm s = s := by
    apply a.injective
    rw [a.apply_symm_apply,hfix s hs]
  by_cases hu : ‖u‖ ≤ (1/2:ℝ)
  · rw [radiusLift_small a hfix u hu,radiusLift_small a.symm hbfix u hu]
  · have hr : (1/2:ℝ) < ‖u‖ := lt_of_not_ge hu
    have ha : (1/2:ℝ) < a ‖u‖ := by
      have h := hm hr
      rw [hfix (1/2) le_rfl] at h
      exact h
    change (a.symm (max (1/2) ‖radiusLift a u‖) /
      max (1/2) ‖radiusLift a u‖) • radiusLift a u = u
    rw [norm_radiusLift a hm hfix u,max_eq_right ha.le,a.symm_apply_apply,
      radiusLift,max_eq_right hr.le,smul_smul]
    have hc : ‖u‖ / a ‖u‖ * (a ‖u‖ / ‖u‖) = (1:ℝ) := by
      have hn : ‖u‖ ≠ 0 := (lt_trans (by norm_num) hr).ne'
      have hn' : a ‖u‖ ≠ 0 := (lt_trans (by norm_num) ha).ne'
      field_simp
    rw [hc,one_smul]

private def radiusHomeomorph (a : ℝ ≃ₜ ℝ) (hm : StrictMono a)
    (hfix : ∀ s : ℝ, s ≤ 1/2 → a s = s) : Plane ≃ₜ Plane where
  toFun := radiusLift a
  invFun := radiusLift a.symm
  left_inv := radiusLift_inverse a hm hfix
  right_inv u := by
    have hbm : StrictMono a.symm := by
      intro x y hxy
      exact hm.lt_iff_lt.mp (by simpa only [a.apply_symm_apply] using hxy)
    have hbfix (s : ℝ) (hs : s ≤ 1/2) : a.symm s = s := by
      apply a.injective
      rw [a.apply_symm_apply,hfix s hs]
    exact radiusLift_inverse a.symm hbm hbfix u
  continuous_toFun := continuous_radiusLift a
  continuous_invFun := continuous_radiusLift a.symm

private theorem homeomorph_image_eq {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) (S : Set X) (h : ∀ x, e x ∈ S ↔ x ∈ S) : e '' S = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h y).mpr hy
  · intro hx
    exact ⟨e.symm x,(h _).mp (by simpa only [e.apply_symm_apply] using hx),e.apply_symm_apply x⟩

private theorem closure_M₁_bounds {x : Space} (hx : x ∈ closure (M₁ : Set Space)) :
    ‖x.1‖ ≤ 3/2 ∧ ‖x.2‖ ≤ 5/4 := by
  have hc : IsClosed {y : Space | ‖y.1‖ ≤ 3/2 ∧ ‖y.2‖ ≤ 5/4} :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
  have hs : (M₁ : Set Space) ⊆ {y : Space | ‖y.1‖ ≤ 3/2 ∧ ‖y.2‖ ≤ 5/4} :=
    fun _ hy => ⟨hy.1.le,hy.2.le⟩
  exact closure_minimal hs hc hx

/-- Both actual compact model windows can be shrunk while the original
expanded source and whole collar are preserved ONTO. The attaching pair is
fixed pointwise in all four physical coordinates. -/
theorem exists_model_window_self_compression
    (D B : TopologicalSpace.Opens Space)
    (hMD : core ⊆ D) (hXB : attaching ⊆ B) :
    ∃ d : Space ≃ₜ Space,
      d '' core = core ∧
      (∀ x ∈ attaching, d x = x) ∧
      d '' (expanded : Set Space) = expanded ∧
      d '' (collar : Set Space) = collar ∧
      MapsTo d (closure (M₁ : Set Space)) D ∧
      MapsTo d (closure (W₀ : Set Space)) B := by
  obtain ⟨ε,hε,hεs,hD,hB⟩ := neighborhood_boxes D B hMD hXB
  obtain ⟨a,hm,hafix,haone,haup,halo⟩ := exists_radius ε hε hεs
  have hasmall (s : ℝ) (hs : s ≤ 1/2) : a s = s := hafix s (Or.inl hs)
  let A : Plane ≃ₜ Plane := radiusHomeomorph a hm hasmall
  have hAn (u : Plane) : ‖A u‖ = a ‖u‖ := norm_radiusLift a hm hasmall u
  have ha1 (u : Plane) : ‖A u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
    rw [hAn]
    simpa only [haone] using (show a ‖u‖ ≤ a 1 ↔ ‖u‖ ≤ 1 from hm.le_iff_le)
  have ha2 (u : Plane) : ‖A u‖ < 2 ↔ ‖u‖ < 2 := by
    rw [hAn]
    simpa only [hafix 2 (Or.inr le_rfl)] using
      (show a ‖u‖ < a 2 ↔ ‖u‖ < 2 from hm.lt_iff_lt)
  have hah (u : Plane) : 1/2 < ‖A u‖ ↔ 1/2 < ‖u‖ := by
    rw [hAn]
    simpa only [hasmall (1/2) le_rfl] using
      (show a (1/2) < a ‖u‖ ↔ 1/2 < ‖u‖ from hm.lt_iff_lt)
  obtain ⟨b,hbfix,hbsmall,hbout⟩ :=
    exists_radial_compression_supported (E := Plane)
      (δ := 1) (ε := 1+ε) (R := 7/4) (S := 2)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
  have hb1 (y : Plane) : ‖b y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
    constructor
    · intro hy
      have he : b y = y := b.injective (hbfix (b y) hy)
      simpa only [he] using hy
    · intro hy
      simpa only [hbfix y hy] using hy
  have hb2 (y : Plane) : ‖b y‖ < 2 ↔ ‖y‖ < 2 := by
    constructor
    · intro hy
      by_contra hout
      rw [hbout y (le_of_not_gt hout)] at hy
      exact (not_lt.mpr (le_of_not_gt hout)) hy
    · intro hy
      by_contra hout
      have hb : b (b y) = b y := hbout (b y) (le_of_not_gt hout)
      have he : b y = y := b.injective hb
      rw [he] at hout
      exact hout hy
  let d : Space ≃ₜ Space := A.prodCongr b
  have hcore (x : Space) : d x ∈ core ↔ x ∈ core := by
    change (‖A x.1‖ ≤ 1 ∧ ‖b x.2‖ ≤ 1) ↔ _
    rw [ha1,hb1]
    rfl
  have hexp (x : Space) : d x ∈ expanded ↔ x ∈ expanded := by
    change (‖A x.1‖ < 2 ∧ ‖b x.2‖ < 2) ↔ _
    rw [ha2,hb2]
    rfl
  have hcol (x : Space) : d x ∈ collar ↔ x ∈ collar := by
    change (1/2 < ‖A x.1‖ ∧ d x ∈ expanded) ↔ _
    rw [hah,hexp]
    rfl
  refine ⟨d,homeomorph_image_eq d _ hcore,?_,homeomorph_image_eq d _ hexp,
    homeomorph_image_eq d _ hcol,?_,?_⟩
  · intro x hx
    apply Prod.ext
    · change radiusLift a x.1 = x.1
      rw [radiusLift,hx.1,max_eq_right (by norm_num : (1/2:ℝ)≤1),haone]
      simp
    · exact hbfix x.2 hx.2
  · intro x hx
    have h := closure_M₁_bounds hx
    apply hD (d x)
    · change ‖A x.1‖ ≤ 1+ε
      rw [hAn]
      exact (haup _ (by linarith [h.1])).le
    · change ‖b x.2‖ ≤ 1+ε
      exact (mem_ball_zero_iff.mp (hbsmall (by
        rw [mem_closedBall_zero_iff]
        linarith [h.2]))).le
  · intro x hx
    have h := closure_W₀_bounds hx
    apply hB (d x)
    · change 1-ε ≤ ‖A x.1‖
      rw [hAn]
      exact (halo _ h.1 h.2.1).le
    · change ‖A x.1‖ ≤ 1+ε
      rw [hAn]
      exact (haup _ h.2.1).le
    · change ‖b x.2‖ ≤ 1+ε
      exact (mem_ball_zero_iff.mp (hbsmall (by
        rw [mem_closedBall_zero_iff]
        exact h.2.2))).le

end LashofTwoHandleModelSelfCompression
