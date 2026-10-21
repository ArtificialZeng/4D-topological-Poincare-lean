import ActualBoundaryPsiLamOnto
import ActualTargetWindowEndpoints

/-!
# CP2.5: the target cover of the parent boundary sphere

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md`, target cover. Every point of `BoundarySphere 1` is
* on the parent outer solid torus (`‖q‖ = 8`), or
* a corrected coface point `target s true s a` (gauge `rL = true`, `rN = s`), or
* a flat slab point `(q, nr e^{iθ})`, `θ ∈ levelRange = [1/4, 2π - 1/4]`, `q ∈ levelPants θ`, or
* a point of the literal target window `targetWindowActual s` (Codex, `CX-CLAUDE-TARGET-WINDOW-PRODUCT`).

The one non-routine input is that the open hole disks of a flat slab level are filled by the coface:
`exists_target_arcI`, `exists_target_arcIII` invert the exact E1 base formulas `target_base_arcI/III`.
The window case uses Codex's gauge independence `targetInterior_gauge`.

The slab domain is compact (`isCompact_slabDomain`), and its realization `slabRealize` in `BoundarySphere 1` is
continuous and injective.

Not claimed: the gluing map, the seams, injectivity, ψ, the window product `Φ`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

variable (s : Bool)

section TargetCover

open Poincare4D.BingShrinking.Whitehead

/-! ### The hole disks of a flat slab level are coface disks -/

/-- A transverse parameter with prescribed gauge normal `w`. -/
def zIn (rN : Bool) (w : ℂ) (hw : ‖w‖ ≤ 2) : closedBall (0 : ℂ) 2 :=
  ⟨if rN then (starRingEnd ℂ) w else w, by
    rw [mem_closedBall_zero_iff]; split_ifs <;> simp [hw]⟩

theorem gaugeNormal_zIn (rN : Bool) (w : ℂ) (hw : ‖w‖ ≤ 2) : gaugeNormal rN (zIn rN w hw) = w := by
  unfold gaugeNormal zIn; cases rN <;> simp

theorem wtr_ofReal_ne_zero : (wtr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr wtr_pos.ne'

theorem wtr_inv : (wtr : ℝ)⁻¹ = 256 := by unfold wtr; norm_num

/-- The chart offset of a base point from a hole centre `4·C(W)`. -/
theorem norm_chart_sub (W x : ℂ) :
    ‖baseConj s ((1 / 4 : ℝ) • x) - W‖ = 1 / 4 * ‖x - (4 : ℝ) • baseConj s W‖ := by
  have h : baseConj s ((1 / 4 : ℝ) • x) - W = baseConj s ((1 / 4 : ℝ) • (x - (4 : ℝ) • baseConj s W)) := by
    rw [smul_sub, smul_smul, baseConj_sub, baseConj_smul, baseConj_smul, baseConj_baseConj]
    norm_num
  rw [h, norm_baseConj, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- The rescaled chart offset `wtr⁻¹ (C(x/4) - W)` has norm at most `2` on the closed hole disk. -/
theorem norm_offset_le {W x : ℂ} (hx : ‖x - (4 : ℝ) • baseConj s W‖ ≤ 1 / 32) :
    ‖(wtr : ℂ)⁻¹ * (baseConj s ((1 / 4 : ℝ) • x) - W)‖ ≤ 2 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg wtr_pos.le, wtr_inv, norm_chart_sub]
  linarith

/-- **The arc I hole disk is filled by the coface.** Every base point of the closed disk of radius `1/32` about
`holeI θ` is the base of the corrected coface at longitude `π - vL θ`. -/
theorem exists_target_arcI (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℂ} (hx : ‖x - holeI s θ‖ ≤ 1 / 32) :
    ∃ z : closedBall (0 : ℂ) 2, ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) = x := by
  have hv := norm_offset_le s (W := WI θ) hx
  set v : ℂ := (wtr : ℂ)⁻¹ * (baseConj s ((1 / 4 : ℝ) • x) - WI θ) with hvdef
  have hVn : ‖frameInv (AI θ) false v‖ ≤ 2 := by
    rw [← norm_frameMap (AI θ) false, frameMap_frameInv]; exact hv
  set u : Real.Angle := ((sigI θ : ℝ) : Real.Angle) with hu
  have hwn : ‖((TargetWindowProduct.untwistDisk u _ hVn : closedBall (0 : ℂ) 2) : ℂ)‖ ≤ 2 :=
    mem_closedBall_zero_iff.mp (TargetWindowProduct.untwistDisk u _ hVn).2
  refine ⟨zIn rN _ hwn, ?_⟩
  rw [target_base_arcI s rN hθ, gaugeNormal_zIn, ← hu, TargetWindowProduct.twist_untwistDisk, frameMap_frameInv,
    hvdef, mul_inv_cancel_left₀ wtr_ofReal_ne_zero, add_sub_cancel, baseConj_baseConj, smul_smul]
  norm_num

/-- **The arc III hole disk is filled by the coface.** -/
theorem exists_target_arcIII (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℂ}
    (hx : ‖x - holeIII s θ‖ ≤ 1 / 32) :
    ∃ z : closedBall (0 : ℂ) 2, ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) = x := by
  have hv := norm_offset_le s (W := WIII θ) hx
  set v : ℂ := (wtr : ℂ)⁻¹ * (baseConj s ((1 / 4 : ℝ) • x) - WIII θ) with hvdef
  have hVn : ‖frameInv (AIII θ) true v‖ ≤ 2 := by
    rw [← norm_frameMap (AIII θ) true, frameMap_frameInv]; exact hv
  set u : Real.Angle := ((sigIII θ : ℝ) : Real.Angle) with hu
  have hwn : ‖((TargetWindowProduct.untwistDisk u _ hVn : closedBall (0 : ℂ) 2) : ℂ)‖ ≤ 2 :=
    mem_closedBall_zero_iff.mp (TargetWindowProduct.untwistDisk u _ hVn).2
  refine ⟨zIn rN _ hwn, ?_⟩
  rw [target_base_arcIII s rN hθ, gaugeNormal_zIn, ← hu, TargetWindowProduct.twist_untwistDisk, frameMap_frameInv,
    hvdef, mul_inv_cancel_left₀ wtr_ofReal_ne_zero, add_sub_cancel, baseConj_baseConj, smul_smul]
  norm_num

/-! ### Levels -/

/-- Every normal-circle value is at a level angle in `[1/4, 2π + 1/4)`. -/
theorem exists_level_angle {v : ℂ} (hv : ‖v‖ = GlobalSelfPlumbing.normalRadius) :
    ∃ θ : ℝ, 1 / 4 ≤ θ ∧ θ < 2 * Real.pi + 1 / 4 ∧
      v = GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ) := by
  have hnr : (0 : ℝ) < GlobalSelfPlumbing.normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
  have hc : ‖((GlobalSelfPlumbing.normalRadius : ℝ) : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnr.le]
  obtain ⟨φ, hφ⟩ := exists_exp_mul hnr hv hc
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set α := toIcoMod hp (1 / 4) φ with hα
  have hmem := toIcoMod_mem_Ico hp (1 / 4) φ
  have hexp : Circle.exp φ = Circle.exp α := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, φ = α + n • (2 * Real.pi) := by
      refine ⟨toIcoDiv hp (1 / 4) φ, ?_⟩
      rw [hα, toIcoMod]; abel
    rw [hn, zsmul_eq_mul, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  refine ⟨α, hmem.1, by linarith [hmem.2], ?_⟩
  rw [← hφ, hexp, Complex.real_smul, mul_comm]

theorem norm_base_le (y : BoundarySphere 1) : ‖(y.val.1 : ℂ)‖ ≤ 8 := by
  have h := mem_closedBall_zero_iff.mp y.val.1.2
  norm_num [FiniteKinkPorts.outerRadius] at h
  linarith

/-! ### The target cover -/

/-- **The target cover of `BoundarySphere 1`.** Every point is on the parent outer solid torus, on the corrected
coface (gauge `true, s`), on a flat slab level over its level pants, or in the literal target window. -/
theorem target_cover (y : BoundarySphere 1) :
    ‖(y.val.1 : ℂ)‖ = 8 ∨
    (∃ a : Parameters, target s true s a = y.val) ∨
    (∃ θ ∈ levelRange, (y.val.1 : ℂ) ∈ levelPants s θ ∧
      (y.val.2 : ℂ) = GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ)) ∨
    y ∈ TargetWindowProduct.targetWindowActual s := by
  rcases y.property with h8 | hn
  · left
    have h : ‖(y.val.1 : ℂ)‖ = FiniteKinkPorts.outerRadius 1 := h8
    rw [h]; norm_num [FiniteKinkPorts.outerRadius]
  right
  obtain ⟨θ, h1, h2, hv⟩ := exists_level_angle hn
  by_cases hθ : θ ≤ 2 * Real.pi - 1 / 4
  · have hθr : θ ∈ levelRange := ⟨h1, hθ⟩
    by_cases hq : (y.val.1 : ℂ) ∈ levelPants s θ
    · right; left; exact ⟨θ, hθr, hq, hv⟩
    · left
      have hq8 : (y.val.1 : ℂ) ∈ closedBall (0 : ℂ) 8 := mem_closedBall_zero_iff.mpr (norm_base_le y)
      have hh : (y.val.1 : ℂ) ∈ ball (holeI s θ) (1 / 32) ∪ ball (holeIII s θ) (1 / 32) := by
        by_contra hc; exact hq ⟨hq8, hc⟩
      rcases hh with hI | hIII
      · obtain ⟨z, hz⟩ := exists_target_arcI s s hθr (le_of_lt (mem_ball_iff_norm.mp hI))
        refine ⟨(((Real.pi - vL θ : ℝ) : Real.Angle), z), Prod.ext (Subtype.ext hz) (Subtype.ext ?_)⟩
        rw [target_normal_arcI s s hθr z, hv]
      · obtain ⟨z, hz⟩ := exists_target_arcIII s s hθr (le_of_lt (mem_ball_iff_norm.mp hIII))
        refine ⟨(((vR θ : ℝ) : Real.Angle), z), Prod.ext (Subtype.ext hz) (Subtype.ext ?_)⟩
        rw [target_normal_arcIII s s hθr z, hv]
  · rw [not_le] at hθ
    have hw : y ∈ TargetWindowProduct.actualBox :=
      ⟨θ, ⟨by unfold TorusCore.thF'; linarith, h2.le⟩, hv⟩
    by_cases hi : y.val ∈ TargetWindowProduct.targetInterior s true false
    · left
      rw [TargetWindowProduct.targetInterior_gauge s true false true s] at hi
      obtain ⟨a, _, ha⟩ := hi
      exact ⟨a, ha⟩
    · right; right; exact ⟨hw, hi⟩

/-! ### The slab domain and its realization -/

theorem continuous_holeI : Continuous (holeI s) := by
  unfold holeI baseConj
  split_ifs
  · exact (continuous_const : Continuous (fun _ : ℝ => (4 : ℝ))).smul (Complex.continuous_conj.comp continuous_WI)
  · exact (continuous_const : Continuous (fun _ : ℝ => (4 : ℝ))).smul continuous_WI

theorem continuous_holeIII : Continuous (holeIII s) := by
  have h : holeIII s = fun θ => -holeI s θ := funext (holeIII_eq s)
  rw [h]; exact (continuous_holeI s).neg

theorem isClosed_slabDomain : IsClosed (slabDomain s) := by
  have hR : IsClosed {p : ℝ × ℂ | p.1 ∈ levelRange} := isClosed_Icc.preimage continuous_fst
  have hB : IsClosed {p : ℝ × ℂ | ‖p.2‖ ≤ 8} := isClosed_le (continuous_norm.comp continuous_snd) continuous_const
  have hI : IsClosed {p : ℝ × ℂ | 1 / 32 ≤ ‖p.2 - holeI s p.1‖} :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_snd.sub ((continuous_holeI s).comp continuous_fst)))
  have hIII : IsClosed {p : ℝ × ℂ | 1 / 32 ≤ ‖p.2 - holeIII s p.1‖} :=
    isClosed_le continuous_const
      (continuous_norm.comp (continuous_snd.sub ((continuous_holeIII s).comp continuous_fst)))
  have he : slabDomain s = {p : ℝ × ℂ | p.1 ∈ levelRange} ∩ {p : ℝ × ℂ | ‖p.2‖ ≤ 8} ∩
      {p : ℝ × ℂ | 1 / 32 ≤ ‖p.2 - holeI s p.1‖} ∩ {p : ℝ × ℂ | 1 / 32 ≤ ‖p.2 - holeIII s p.1‖} := by
    ext p
    simp only [slabDomain, levelPants, mem_ofPred_eq, mem_inter_iff, mem_sdiff, mem_union, mem_closedBall_zero_iff,
      mem_ball_iff_norm, not_or, not_lt]
    tauto
  rw [he]
  exact ((hR.inter hB).inter hI).inter hIII

theorem isCompact_slabDomain : IsCompact (slabDomain s) := by
  have hK : IsCompact (levelRange ×ˢ closedBall (0 : ℂ) 8) := isCompact_Icc.prod (isCompact_closedBall _ _)
  refine hK.of_isClosed_subset (isClosed_slabDomain s) ?_
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

instance : CompactSpace (slabDomain s) := isCompact_iff_compactSpace.mp (isCompact_slabDomain s)

theorem slabDomain_base_mem (p : slabDomain s) :
    (p : ℝ × ℂ).2 ∈ closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1) := by
  have h := p.2.2.1
  rw [mem_closedBall_zero_iff] at h ⊢
  norm_num [FiniteKinkPorts.outerRadius]
  exact h

/-- **The realization of the slab domain**: the flat target point `(q, nr e^{iθ})` of `BoundarySphere 1`. -/
def slabRealize (p : slabDomain s) : BoundarySphere 1 :=
  ⟨(⟨(p : ℝ × ℂ).2, slabDomain_base_mem s p⟩,
    ⟨GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ), rim_mem _⟩),
    Or.inr (TargetWindowProduct.norm_normalCircle _)⟩

@[simp] theorem slabRealize_base (p : slabDomain s) : ((slabRealize s p).val.1 : ℂ) = (p : ℝ × ℂ).2 := rfl

@[simp] theorem slabRealize_normal (p : slabDomain s) :
    ((slabRealize s p).val.2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ) := rfl

theorem continuous_slabRealize : Continuous (slabRealize s) := by
  have h1 : Continuous (fun p : slabDomain s => (p : ℝ × ℂ).2) := continuous_snd.comp continuous_subtype_val
  have h2 : Continuous (fun p : slabDomain s => (p : ℝ × ℂ).1) := continuous_fst.comp continuous_subtype_val
  have h4 : Continuous (fun p : slabDomain s => ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp h2)
  have h3 : Continuous (fun p : slabDomain s =>
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ)) :=
    (continuous_const : Continuous (fun _ : slabDomain s => (GlobalSelfPlumbing.normalRadius : ℝ))).smul h4
  apply Continuous.subtype_mk
  exact (h1.subtype_mk _).prodMk (h3.subtype_mk _)

theorem levelRange_exp_injOn : InjOn Circle.exp levelRange := by
  intro a ha b hb h
  have hπ := Real.pi_pos
  rw [Circle.exp_eq_exp] at h
  obtain ⟨n, hn⟩ := h
  have h1 : |a - b| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have h2 : |a - b| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hn0] at hn
  simp at hn
  linarith

theorem slabRealize_injective : Function.Injective (slabRealize s) := by
  intro p p' h
  have hb := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn := congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h
  simp only [slabRealize_base, slabRealize_normal] at hb hn
  have hnr : (GlobalSelfPlumbing.normalRadius : ℂ) ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
  have he : ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ) = ((Circle.exp (p' : ℝ × ℂ).1 : Circle) : ℂ) := by
    simp only [Complex.real_smul] at hn
    exact mul_left_cancel₀ hnr hn
  have hθ := levelRange_exp_injOn p.2.1 p'.2.1 (Circle.ext he)
  exact Subtype.ext (Prod.ext hθ hb)

/-- The slab case of the target cover, as a slab-domain point. -/
theorem slab_case {y : BoundarySphere 1} {θ : ℝ} (hθ : θ ∈ levelRange) (hq : (y.val.1 : ℂ) ∈ levelPants s θ)
    (hv : (y.val.2 : ℂ) = GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ)) :
    slabRealize s ⟨(θ, (y.val.1 : ℂ)), hθ, hq⟩ = y :=
  Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext hv.symm))

end TargetCover

end Poincare4D.ActualBoundaryPsi
