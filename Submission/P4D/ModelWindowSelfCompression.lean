import Submission.P4D.Port436
import Submission.P4D.CompactModelWindow
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compression of the two precompact sample windows, preserving the whole
expanded source and collar. Only the original flat sample identities are used. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric Function Poincare4D LashofHandleContract LashofInitialPatch
open LashofParameterLocalGerm DifferentialGeometry.Topology

namespace LashofModelWindowSelfCompression
private abbrev E := Euclidean4
private abbrev T := EuclideanSpace ℝ (Fin 3)

private def split : E ≃ₜ ℝ × T where
  toFun x := (x 0, transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; rfl; ext i; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private theorem compact_box : IsCompact {x : E | |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2} := by
  have h := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).prod
    (isCompact_closedBall (0 : T) 2)
  have he : split.symm '' (Icc (-2 : ℝ) 2 ×ˢ closedBall (0 : T) 2) =
      {x : E | |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2} := by
    ext x
    constructor
    · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
      refine ⟨abs_le.mpr hs,?_⟩
      have ht : transverse (split.symm (s,y)) = y := by ext i; rfl
      rw [ht]
      simpa only [mem_closedBall_zero_iff] using hy
    · intro hx
      exact ⟨split x,⟨abs_le.mp hx.1,by change transverse x ∈ closedBall (0:T) 2; simpa only [mem_closedBall_zero_iff] using hx.2⟩,
        split.symm_apply_apply x⟩
  rw [←he]
  exact h.image split.symm.continuous

private theorem positive_margin (O : TopologicalSpace.Opens E) (φ : E → ℝ)
    (hφ : Continuous φ)
    (hzero : ∀ x, |x 0| ≤ 2 → ‖transverse x‖ ≤ 2 → φ x ≤ 0 → x ∈ O) :
    ∃ ε > 0, ε < 1/16 ∧ ∀ x, |x 0| ≤ 2 → ‖transverse x‖ ≤ 2 → φ x ≤ ε → x ∈ O := by
  let K : Set E := {x | |x 0| ≤ 2 ∧ ‖transverse x‖ ≤ 2} \ (O : Set E)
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
    (hD : handleCore ⊆ D) (hB : attaching ⊆ B) :
    ∃ ε > 0, ε < 1/16 ∧
      (∀ x : E, |x 0| ≤ 1+ε → ‖transverse x‖ ≤ 1+ε → x ∈ D) ∧
      (∀ x : E, 1-ε ≤ |x 0| → |x 0| ≤ 1+ε → ‖transverse x‖ ≤ 1+ε → x ∈ B) := by
  have ha : Continuous (fun x : E => |x 0|) := (PiLp.continuous_apply 2 _ 0).abs
  have ht : Continuous (fun x : E => ‖transverse x‖) := continuous_transverse.norm
  obtain ⟨ε,hε,hεs,hεD⟩ := positive_margin D
    (fun x => max (|x 0|-1) (‖transverse x‖-1))
    ((ha.sub continuous_const).max (ht.sub continuous_const)) (by
      intro x _ _ h
      exact hD ⟨by linarith [le_max_left (|x 0|-1) (‖transverse x‖-1)],
        by linarith [le_max_right (|x 0|-1) (‖transverse x‖-1)]⟩)
  obtain ⟨δ,hδ,hδs,hδB⟩ := positive_margin B
    (fun x => max (|(|x 0|)-1|) (‖transverse x‖-1))
    ((ha.sub continuous_const).abs.max (ht.sub continuous_const)) (by
      intro x _ _ h
      have hz : |(|x 0|)-1| = 0 := le_antisymm
        ((le_max_left _ _).trans h) (abs_nonneg _)
      exact hB ⟨by linarith [abs_eq_zero.mp hz],
        by linarith [le_max_right (|(|x 0|)-1|) (‖transverse x‖-1)]⟩)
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

private theorem exists_axis (ε : ℝ) (hε : 0 < ε) (hεs : ε < 1/16) :
    ∃ a : ℝ ≃ₜ ℝ, StrictMono a ∧
      (∀ s : ℝ, |s| = 1/2 ∨ |s| = 1 ∨ |s| = 2 → a s = s) ∧
      (∀ s : ℝ, |s| ≤ 15/8 → |a s| < 1+ε) ∧
      (∀ s : ℝ, 9/16 ≤ |s| → |s| ≤ 15/8 → 1-ε < |a s|) := by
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
  let n : ℝ ≃ₜ ℝ := ((Homeomorph.neg ℝ).trans p).trans (Homeomorph.neg ℝ)
  let a : ℝ ≃ₜ ℝ := p.trans n
  have hnfix (s : ℝ) (hs : -1/2 ≤ s ∨ s ≤ -2) : n s = s := by
    change -(p (-s)) = s
    rw [hpfix (-s) (by rcases hs with hs | hs; exact Or.inl (by linarith); exact Or.inr (by linarith))]
    ring
  have hanegone : a (-1) = -1 := by
    change -(p (-(p (-1)))) = -1
    rw [hpfix (-1) (by norm_num)]
    norm_num only [neg_neg]
    rw [hpone]
  have hafix (s : ℝ) (hs : |s| = 1/2 ∨ |s| = 1 ∨ |s| = 2) : a s = s := by
    by_cases hsone : s = -1
    · simpa only [hsone] using hanegone
    by_cases hsone' : s = 1
    · subst s
      change n (p 1) = 1
      rw [hpone,hnfix 1 (by norm_num)]
    have hsout : s ≤ 1/2 ∨ 2 ≤ s := by
      rcases hs with hs | hs | hs
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp hs with hs | hs <;> exact Or.inl (by linarith)
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with hs | hs
        · exact False.elim (hsone' hs)
        · exact False.elim (hsone hs)
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hs with hs | hs <;> (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
    have hsn : -1/2 ≤ s ∨ s ≤ -2 := by
      rcases hs with hs | hs | hs
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp hs with hs | hs <;> exact Or.inl (by linarith)
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with hs | hs
        · exact False.elim (hsone' hs)
        · exact False.elim (hsone hs)
      · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hs with hs | hs <;> (first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
    change n (p s) = s
    rw [hpfix s hsout,hnfix s hsn]
  have hm : StrictMono a := by
    rcases a.continuous.strictMono_of_inj a.injective with hm | hm
    · exact hm
    · have hb := hm (by norm_num : (-2:ℝ)<2)
      rw [hafix (-2) (by norm_num),hafix 2 (by norm_num)] at hb
      linarith
  have hpos (s : ℝ) (hs : 9/16 ≤ s) (hs' : s ≤ 15/8) : |a s-1| < ε := by
    have hc := hpc s hs hs'
    have hp : -1/2 ≤ p s := by linarith [(abs_lt.mp hc).1]
    change |n (p s)-1| < ε
    rw [hnfix _ (Or.inl hp)]
    exact hc
  have hneg (s : ℝ) (hs : -(15/8) ≤ s) (hs' : s ≤ -(9/16)) : |a s+1| < ε := by
    change |n (p s)+1| < ε
    rw [hpfix s (Or.inl (by linarith))]
    have hc := hpc (-s) (by linarith) (by linarith)
    change |-p (-s)+1| < ε
    simpa only [show -p (-s)+1 = -(p (-s)-1) by ring,abs_neg] using hc
  refine ⟨a,hm,hafix,?_,?_⟩
  · intro s hs
    have hl := (abs_lt.mp (hneg (-(15/8)) (by norm_num) (by norm_num))).1
    have hu := (abs_lt.mp (hpos (15/8) (by norm_num) (by norm_num))).2
    have hlo : a (-(15/8)) ≤ a s := hm.monotone (by linarith [(abs_le.mp hs).1])
    have hup : a s ≤ a (15/8) := hm.monotone (abs_le.mp hs).2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro s hs hs'
    by_cases hh : 0 ≤ s
    · have hc := (abs_lt.mp (hpos s (by simpa [abs_of_nonneg hh] using hs)
        (by simpa [abs_of_nonneg hh] using hs'))).1
      have hab := le_abs_self (a s)
      linarith
    · have hc := (abs_lt.mp (hneg s
        (by have := (abs_le.mp hs').1; linarith)
        (by rw [abs_of_neg (lt_of_not_ge hh)] at hs; linarith))).2
      have hab := neg_le_abs (a s)
      linarith


private theorem axis_abs_le_iff (a : ℝ ≃ₜ ℝ) (hm : StrictMono a)
    (r : ℝ) (_hr : 0 ≤ r) (hp : a r = r) (hn : a (-r) = -r) (s : ℝ) :
    |a s| ≤ r ↔ |s| ≤ r := by
  rw [abs_le,abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨hm.le_iff_le.mp (by simpa only [hn] using hl),
      hm.le_iff_le.mp (by simpa only [hp] using hu)⟩
  · rintro ⟨hl,hu⟩
    exact ⟨by simpa only [hn] using hm.monotone hl,
      by simpa only [hp] using hm.monotone hu⟩

private theorem axis_abs_lt_iff (a : ℝ ≃ₜ ℝ) (hm : StrictMono a)
    (r : ℝ) (hp : a r = r) (hn : a (-r) = -r) (s : ℝ) :
    |a s| < r ↔ |s| < r := by
  rw [abs_lt,abs_lt]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨hm.lt_iff_lt.mp (by simpa only [hn] using hl),
      hm.lt_iff_lt.mp (by simpa only [hp] using hu)⟩
  · rintro ⟨hl,hu⟩
    exact ⟨by simpa only [hn] using hm hl,by simpa only [hp] using hm hu⟩

private theorem homeomorph_image_eq {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) (S : Set X) (h : ∀ x, e x ∈ S ↔ x ∈ S) : e '' S = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h y).mpr hy
  · intro hx
    exact ⟨e.symm x,(h _).mp (by simpa only [e.apply_symm_apply] using hx),e.apply_symm_apply x⟩

private theorem closure_M₁_bounds {x : E} (hx : x ∈ closure (M₁ : Set E)) :
    |x 0| ≤ 3/2 ∧ ‖transverse x‖ ≤ 5/4 := by
  have hc : IsClosed {y : E | |y 0| ≤ 3/2 ∧ ‖transverse y‖ ≤ 5/4} :=
    (isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isClosed_le continuous_transverse.norm continuous_const)
  have hs : (M₁ : Set E) ⊆ {y : E | |y 0| ≤ 3/2 ∧ ‖transverse y‖ ≤ 5/4} :=
    fun _ hy => ⟨hy.1.le,hy.2.le⟩
  exact closure_minimal hs hc hx

/-- Compress both genuine precompact sample windows into arbitrary current
neighborhoods, while keeping the entire model collar and expanded source
invariant. This permits conjugating a fixed whole-collar factorization chart. -/
theorem exists_model_window_self_compression
    (D B : TopologicalSpace.Opens Euclidean4)
    (hMD : handleCore ⊆ D) (hXB : attaching ⊆ B) :
    ∃ d : Euclidean4 ≃ₜ Euclidean4,
      d '' handleCore = handleCore ∧
      (∀ x ∈ attaching, d x = x) ∧
      d '' (expanded : Set Euclidean4) = expanded ∧
      d '' (collar : Set Euclidean4) = collar ∧
      MapsTo d (closure (M₁ : Set Euclidean4)) D ∧
      MapsTo d (closure (W₀ : Set Euclidean4)) B := by
  obtain ⟨ε,hε,hεs,hD,hB⟩ := neighborhood_boxes D B hMD hXB
  obtain ⟨a,hm,hafix,haup,halo⟩ := exists_axis ε hε hεs
  obtain ⟨b,hbfix,hbsmall,hbout⟩ :=
    exists_radial_compression_supported (E := T)
      (δ := 1) (ε := 1+ε) (R := 7/4) (S := 2)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
  let d : E ≃ₜ E := (split.trans (a.prodCongr b)).trans split.symm
  have hda (x : E) : (d x) 0 = a (x 0) := rfl
  have hdt (x : E) : transverse (d x) = b (transverse x) := by ext i; rfl
  have hb1 (y : T) : ‖b y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
    constructor
    · intro hy
      have he : b y = y := b.injective (hbfix (b y) hy)
      simpa only [he] using hy
    · intro hy
      simpa only [hbfix y hy] using hy
  have hb2 (y : T) : ‖b y‖ < 2 ↔ ‖y‖ < 2 := by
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
  have ha1 (s : ℝ) : |a s| ≤ 1 ↔ |s| ≤ 1 :=
    axis_abs_le_iff a hm 1 (by norm_num)
      (hafix 1 (by norm_num)) (hafix (-1) (by norm_num)) s
  have ha2 (s : ℝ) : |a s| < 2 ↔ |s| < 2 :=
    axis_abs_lt_iff a hm 2 (hafix 2 (by norm_num)) (hafix (-2) (by norm_num)) s
  have hah (s : ℝ) : 1/2 < |a s| ↔ 1/2 < |s| := by
    have h := axis_abs_le_iff a hm (1/2) (by norm_num)
      (hafix (1/2) (by norm_num)) (hafix (-(1/2)) (by norm_num)) s
    simpa only [not_le] using not_congr h
  have hcore (x : E) : d x ∈ handleCore ↔ x ∈ handleCore := by
    change (|(d x) 0| ≤ 1 ∧ ‖transverse (d x)‖ ≤ 1) ↔ _
    rw [hda,hdt,ha1,hb1]
    rfl
  have hexp (x : E) : d x ∈ expanded ↔ x ∈ expanded := by
    change (|(d x) 0| < 2 ∧ ‖transverse (d x)‖ < 2) ↔ _
    rw [hda,hdt,ha2,hb2]
    rfl
  have hcol (x : E) : d x ∈ collar ↔ x ∈ collar := by
    change (1/2 < |(d x) 0| ∧ d x ∈ expanded) ↔ _
    rw [hda,hah,hexp]
    rfl
  refine ⟨d,homeomorph_image_eq d _ hcore,?_,homeomorph_image_eq d _ hexp,
    homeomorph_image_eq d _ hcol,?_,?_⟩
  · intro x hx
    apply split.injective
    change (a (x 0),b (transverse x)) = (x 0,transverse x)
    exact Prod.ext (hafix _ (Or.inr (Or.inl hx.1))) (hbfix _ hx.2)
  · intro x hx
    have hb := closure_M₁_bounds hx
    apply hD (d x)
    · rw [hda]
      exact (haup _ (by linarith [hb.1])).le
    · rw [hdt]
      exact (mem_ball_zero_iff.mp (hbsmall (by
        rw [mem_closedBall_zero_iff]
        linarith [hb.2]))).le
  · intro x hx
    have hb := closure_W₀_bounds hx
    apply hB (d x)
    · rw [hda]
      exact (halo _ hb.1 hb.2.1).le
    · rw [hda]
      exact (haup _ hb.2.1).le
    · rw [hdt]
      exact (mem_ball_zero_iff.mp (hbsmall (by
        rw [mem_closedBall_zero_iff]
        exact hb.2.2))).le

end LashofModelWindowSelfCompression
