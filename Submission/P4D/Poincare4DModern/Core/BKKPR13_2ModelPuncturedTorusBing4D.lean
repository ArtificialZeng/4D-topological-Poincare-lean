import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28KirbyStageHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Coordinates and attaching data for the punctured-torus carving

The product coordinates below keep the original normal disc coordinate of
`torusThickMap`. The puncture seam is parametrized by signed chord coordinates.
The cap calculation checks the two polynomial cores proposed for the carving
and gives a disjoint pair in the ambient Euclidean space.

The boundary lemmas compute the trace of a given carving and extend a
boundary-fixing trace comparison across the handle. The construction of
the marked tunnel complement and its comparison with the explicit Bing
embeddings remain open in this module.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.Decomposition
open scoped ContDiff

private lemma coordinate_abs_le_norm (u : Euc2) (i : Fin 2) : |u i| ≤ ‖u‖ :=
  Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u i

private lemma isClosed_torusPunctured2D : IsClosed torusPunctured2D := by
  apply isClosed_le continuous_const
  exact ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)

private def puncturedTorusThick
    (p : torusPunctured2D × ClosedD2) : modelPuncturedTorus4D :=
  ⟨torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1, ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩⟩

/-- The exact Euclidean carrier in product coordinates. -/
def modelPuncturedTorusProductHomeo :
    (torusPunctured2D × ClosedD2) ≃ₜ modelPuncturedTorus4D := by
  letI : CompactSpace torusPunctured2D :=
    isCompact_iff_compactSpace.mp isClosed_torusPunctured2D.isCompact
  have hcont : Continuous puncturedTorusThick := by
    apply Continuous.subtype_mk
    unfold torusThickMap
    have hv (i : Fin 2) : Continuous (fun p : torusPunctured2D × ClosedD2 => p.2.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hθ : Continuous (fun p : torusPunctured2D × ClosedD2 => p.1.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst))
    have hφ : Continuous (fun p : torusPunctured2D × ClosedD2 => p.1.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((hv 0).const_mul (1 / 4 : ℝ)).const_add 1 |>.smul hθ |>.prodMk
        (((hv 1).const_mul (1 / 4 : ℝ)).const_add 1 |>.smul hφ))
  have hinj : Injective puncturedTorusThick := by
    intro x y hxy
    have h := torusThickMap_injOn
      (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) (congrArg Subtype.val hxy)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.2) h)
  have hsurj : Surjective puncturedTorusThick := by
    rintro ⟨_, ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩⟩
    exact ⟨(⟨q, hq⟩, v), rfl⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective puncturedTorusThick ⟨hinj, hsurj⟩)

@[simp] theorem modelPuncturedTorusProductHomeo_apply
    (p : torusPunctured2D × ClosedD2) :
    (modelPuncturedTorusProductHomeo p).1 =
      torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1 := rfl

/-- The designated interior is the strict punctured surface times the open normal disc. -/
theorem modelPuncturedTorusProductHomeo_mem_int (p : torusPunctured2D × ClosedD2) :
    (modelPuncturedTorusProductHomeo p).1 ∈ modelPuncturedTorus4DInt ↔
      p.1.1 ∈ torusPuncturedInt2D ∧ (p.2 : Euc2) ∈ OpenD2 := by
  rw [modelPuncturedTorusProductHomeo_apply]
  constructor
  · rintro ⟨q, hq, heq⟩
    have h := torusThickMap_injOn (a₁ := q) (a₂ := (p.1.1, p.2)) heq
    subst q
    exact hq
  · intro hp
    exact ⟨(p.1.1, p.2), hp, rfl⟩

private lemma smallChord (s : BoundaryS1) (i : Fin 2) :
    |(1 / 4 : ℝ) * s.1 i| ≤ 1 / 4 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := coordinate_abs_le_norm s.1 i
  rw [mem_sphere_zero_iff_norm.mp s.2] at h
  linarith

private def punctureChord (s : BoundaryS1) (i : Fin 2) : BoundaryS1 :=
  ⟨chordS1 ((1 / 4 : ℝ) * s.1 i), mem_sphere_zero_iff_norm.mpr
    (norm_chordS1 ((smallChord s i).trans (by norm_num)))⟩

private def punctureSeamByChords (s : BoundaryS1) : torusPuncturedBdry :=
  ⟨(punctureChord s 0, punctureChord s 1), by
    change ‖chordS1 ((1 / 4 : ℝ) * s.1 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 ((1 / 4 : ℝ) * s.1 1) - torusBaseE0‖ ^ 2 = 1 / 16
    rw [norm_sq_chordS1_sub_e0 ((smallChord s 0).trans (by norm_num)),
      norm_sq_chordS1_sub_e0 ((smallChord s 1).trans (by norm_num))]
    have hs : s.1 0 ^ 2 + s.1 1 ^ 2 = 1 := by
      rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp s.2, one_pow]
    nlinarith only [hs]⟩

private lemma chordInv_sq_of_small_dist (θ : BoundaryS1)
    (h : ‖θ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16) :
    -1 < θ.1 0 ∧ chordInv θ.1 ^ 2 = ‖θ.1 - torusBaseE0‖ ^ 2 := by
  have hunit : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  have hd : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 * (1 - θ.1 0) := by
    rw [norm_sq_euc2]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    nlinarith only [hunit]
  have hθ : -1 < θ.1 0 := by linarith only [hd, h]
  refine ⟨hθ, ?_⟩
  rw [chordInv, div_pow, Real.sq_sqrt (by linarith only [hθ] : 0 ≤ (1 + θ.1 0) / 2), hd]
  have hden : (1 + θ.1 0) / 2 ≠ 0 := by linarith only [hθ]
  apply (div_eq_iff hden).2
  nlinarith only [hunit]

/-- Signed chord coordinates parametrize the literal round puncture seam. -/
def modelPuncturedTorusSeamHomeo : BoundaryS1 ≃ₜ torusPuncturedBdry := by
  have hcont : Continuous punctureSeamByChords := by
    have hc : Continuous chordS1 := by
      unfold chordS1
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop
    have hi (i : Fin 2) : Continuous (punctureChord · i) := by
      apply Continuous.subtype_mk
      exact hc.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val))
    exact (hi 0 |>.prodMk (hi 1)).subtype_mk _
  have hinj : Injective punctureSeamByChords := by
    intro s t hst
    have h (i : Fin 2)
        (he : chordS1 ((1 / 4 : ℝ) * s.1 i) = chordS1 ((1 / 4 : ℝ) * t.1 i)) :
        s.1 i = t.1 i := by
      have hh := congrArg chordInv he
      rw [chordInv_chordS1 ((smallChord s i).trans_lt (by norm_num)),
        chordInv_chordS1 ((smallChord t i).trans_lt (by norm_num))] at hh
      linarith only [hh]
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h 0 (congrArg (fun q : torusPuncturedBdry => q.1.1.1) hst)
    · exact h 1 (congrArg (fun q : torusPuncturedBdry => q.1.2.1) hst)
  have hsurj : Surjective punctureSeamByChords := by
    intro q
    have hq : ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖q.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    obtain ⟨hθ, hθsq⟩ := chordInv_sq_of_small_dist q.1.1
      (by nlinarith only [hq, sq_nonneg ‖q.1.2.1 - torusBaseE0‖])
    obtain ⟨hφ, hφsq⟩ := chordInv_sq_of_small_dist q.1.2
      (by nlinarith only [hq, sq_nonneg ‖q.1.1.1 - torusBaseE0‖])
    let s : Euc2 := WithLp.toLp 2 ![4 * chordInv q.1.1.1, 4 * chordInv q.1.2.1]
    have hs : ‖s‖ = 1 := by
      have hs_sq : ‖s‖ ^ 2 = 1 := by
        rw [norm_sq_euc2]
        change (4 * chordInv q.1.1.1) ^ 2 + (4 * chordInv q.1.2.1) ^ 2 = 1
        rw [mul_pow, mul_pow, hθsq, hφsq]
        nlinarith only [hq]
      nlinarith only [hs_sq, norm_nonneg s]
    refine ⟨⟨s, mem_sphere_zero_iff_norm.mpr hs⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv q.1.1.1)) = q.1.1.1
      rw [show ∀ x : ℝ, 1 / 4 * (4 * x) = x by intro x; ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.1.2) hθ
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv q.1.2.1)) = q.1.2.1
      rw [show ∀ x : ℝ, 1 / 4 * (4 * x) = x by intro x; ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.2.2) hφ
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective punctureSeamByChords ⟨hinj, hsurj⟩)

@[simp] theorem modelPuncturedTorusSeamHomeo_apply (s : BoundaryS1) :
    ((modelPuncturedTorusSeamHomeo s).1.1.1, (modelPuncturedTorusSeamHomeo s).1.2.1) =
      (chordS1 ((1 / 4 : ℝ) * s.1 0), chordS1 ((1 / 4 : ℝ) * s.1 1)) := rfl

private def puncturedTorusBCore (u : Euc2) : Euc4 :=
  euc2ProdToEuc4 ((1 / 2 + ‖u‖ ^ 2 / 4) • torusAntiE0, u)

/-- The two polynomial caps with second A-radius `1/4 + 3r²/4` intersect in their
interiors even though their boundary circles lie at antipodal normal directions. -/
theorem proposed_puncturedTorus_coreDiscs_intersect :
    ∃ u ∈ OpenD2, ∃ v ∈ OpenD2,
      euc2ProdToEuc4 ((9 / 4 - ‖u‖ ^ 2) • u,
        (1 / 4 + 3 / 4 * ‖u‖ ^ 2) • torusAntiE0) =
      euc2ProdToEuc4 ((1 / 2 + ‖v‖ ^ 2 / 4) • torusAntiE0, v) := by
  let s (r : ℝ) := 1 / 4 + 3 / 4 * r ^ 2
  let f (r : ℝ) := (9 / 4 - r ^ 2) * r - (1 / 2 + s r ^ 2 / 4)
  have hf : Continuous f := by unfold f s; fun_prop
  have hz : (0 : ℝ) ∈ Icc (f 0) (f (1 / 2)) := by norm_num [f, s]
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hf.continuousOn hz
  have hsq := pow_le_pow_left₀ hr.1 hr.2 2
  have hs0 : 0 ≤ s r := by positivity
  have hs1 : s r < 1 := by dsimp [s]; nlinarith only [hsq]
  refine ⟨r • torusAntiE0, ?_, s r • torusAntiE0, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
      norm_torusAntiE0, mul_one]
    exact hr.2.trans_lt (by norm_num)
  · rwa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
      norm_torusAntiE0, mul_one]
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg hs0,
      norm_torusAntiE0, mul_one, smul_smul]
    change euc2ProdToEuc4 (((9 / 4 - r ^ 2) * r) • torusAntiE0, s r • torusAntiE0) =
      euc2ProdToEuc4 ((1 / 2 + s r ^ 2 / 4) • torusAntiE0, s r • torusAntiE0)
    rw [sub_eq_zero.mp hroot]

/-- The proposed A cap leaves the radius-`5/4` bidisc. -/
theorem proposed_puncturedTorus_ACore_leaves_bidisc :
    ∃ u ∈ OpenD2, (5 / 4 : ℝ) < ‖(9 / 4 - ‖u‖ ^ 2 : ℝ) • u‖ := by
  have hu : ‖(9 / 10 : ℝ) • torusAntiE0‖ = 9 / 10 := by
    rw [norm_smul, Real.norm_eq_abs, norm_torusAntiE0, mul_one]
    norm_num
  refine ⟨(9 / 10 : ℝ) • torusAntiE0, ?_, ?_⟩
  · rw [mem_ball_zero_iff, hu]
    norm_num
  · rw [norm_smul, hu, Real.norm_eq_abs]
    norm_num

private def puncturedTorusACore (u : Euc2) : Euc4 :=
  euc2ProdToEuc4 ((9 / 4 - ‖u‖ ^ 2) • u, (7 / 4 - 3 / 4 * ‖u‖ ^ 2) • torusAntiE0)

private lemma model_factor_norm_le (z : Euc4) (hz : z ∈ modelPuncturedTorus4D) :
    ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4 ∧
    3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  have hv (i : Fin 2) : |v.1 i| ≤ 1 :=
    (coordinate_abs_le_norm v.1 i).trans (mem_closedBall_zero_iff.mp v.2)
  have hrad (i : Fin 2) : (3 / 4 : ℝ) ≤ 1 + 1 / 4 * v.1 i ∧
      1 + 1 / 4 * v.1 i ≤ 5 / 4 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hv i)
    constructor <;> linarith only [hl, hu]
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2, mul_one]
  rw [abs_of_nonneg (by linarith only [(hrad 0).1]), abs_of_nonneg (by linarith only [(hrad 1).1])]
  exact ⟨(hrad 0).2, (hrad 1).2, (hrad 0).1⟩

private lemma aCore_norms (u : Euc2) (hu : ‖u‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (puncturedTorusACore u)).1‖ = (9 / 4 - ‖u‖ ^ 2) * ‖u‖ ∧
    ‖(euc4ToEuc2Prod (puncturedTorusACore u)).2‖ = 7 / 4 - 3 / 4 * ‖u‖ ^ 2 := by
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg u, hu, sq_nonneg (1 - ‖u‖)]
  simp only [puncturedTorusACore, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    norm_torusAntiE0, mul_one]
  rw [abs_of_nonneg (by linarith only [hsq]), abs_of_nonneg (by linarith only [hsq])]
  exact ⟨rfl, rfl⟩

private lemma bCore_norms (u : Euc2) :
    ‖(euc4ToEuc2Prod (puncturedTorusBCore u)).1‖ = 1 / 2 + ‖u‖ ^ 2 / 4 ∧
    ‖(euc4ToEuc2Prod (puncturedTorusBCore u)).2‖ = ‖u‖ := by
  simp only [puncturedTorusBCore, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    norm_torusAntiE0, mul_one, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) + ‖u‖ ^ 2 / 4),
    and_self]

/-- Disjoint embedded core discs spanning the two prescribed basis circles in
Euclidean four-space, with their interiors in the complement of the torus thickening. -/
theorem exists_disjoint_puncturedTorus_basis_coreDiscs :
    ∃ A B : Euc2 → Euc4,
      Continuous A ∧ Continuous B ∧ Set.InjOn A ClosedD2 ∧ Set.InjOn B ClosedD2 ∧
      (∀ θ : BoundaryS1, A θ.1 = torusThickMap θ.1 torusAntiE0 torusBaseE0) ∧
      (∀ φ : BoundaryS1, B φ.1 = torusThickMap torusAntiE0 φ.1 torusAntiE0) ∧
      Disjoint (A '' ClosedD2) (B '' ClosedD2) ∧
      Disjoint (A '' OpenD2) modelPuncturedTorus4D ∧
      Disjoint (B '' OpenD2) modelPuncturedTorus4D := by
  refine ⟨puncturedTorusACore, puncturedTorusBCore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold puncturedTorusACore
    exact contDiff_euc2ProdToEuc4.continuous.comp (by fun_prop)
  · unfold puncturedTorusBCore
    exact contDiff_euc2ProdToEuc4.continuous.comp (by fun_prop)
  · intro u hu v hv he
    obtain ⟨-, hsu⟩ := aCore_norms u (mem_closedBall_zero_iff.mp hu)
    obtain ⟨-, hsv⟩ := aCore_norms v (mem_closedBall_zero_iff.mp hv)
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [he, hsv] at hsu
      linarith only [hsu]
    have hc : (9 / 4 : ℝ) - ‖u‖ ^ 2 ≠ 0 := by
      have h : ‖u‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.mp hu) 2
      exact sub_ne_zero.mpr (ne_of_gt (h.trans_lt (by norm_num)))
    apply smul_right_injective Euc2 hc
    simpa only [puncturedTorusACore, euc4ToEuc2Prod_euc2ProdToEuc4, ← hsq] using
      congrArg (fun z => (euc4ToEuc2Prod z).1) he
  · intro u _ v _ he
    simpa only [puncturedTorusBCore, euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z => (euc4ToEuc2Prod z).2) he
  · intro θ
    norm_num [puncturedTorusACore, torusThickMap, torusBaseE0, mem_sphere_zero_iff_norm.mp θ.2]
  · intro φ
    norm_num [puncturedTorusBCore, torusThickMap, torusAntiE0, mem_sphere_zero_iff_norm.mp φ.2]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have hu' := mem_closedBall_zero_iff.mp hu
    have hv' := mem_closedBall_zero_iff.mp hv
    obtain ⟨ha₁, ha₂⟩ := aCore_norms u hu'
    obtain ⟨hb₁, hb₂⟩ := bCore_norms v
    rw [he, ha₂] at hb₂
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg u) hu' 2
    have hvEq : ‖v‖ = 1 := by linarith only [hb₂, hu2, hv']
    have huEq : ‖u‖ = 1 := by
      by_contra hne
      have h := pow_lt_pow_left₀ (lt_of_le_of_ne hu' hne) (norm_nonneg u) (by decide : 2 ≠ 0)
      rw [hvEq] at hb₂
      nlinarith only [hb₂, h]
    rw [he, ha₁, huEq, hvEq] at hb₁
    norm_num at hb₁
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ htu
    have hr := mem_ball_zero_iff.mp hu
    obtain ⟨ha₁, ha₂⟩ := aCore_norms u hr.le
    obtain ⟨h₁, h₂, -⟩ := model_factor_norm_le _ htu
    rw [ha₁] at h₁
    rw [ha₂] at h₂
    by_cases h : ‖u‖ ≤ 4 / 5
    · have hsq := pow_le_pow_left₀ (norm_nonneg u) h 2
      norm_num at hsq
      linarith only [hsq, h₂]
    · have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (le_of_not_ge h) 2
      have hp : 0 < ‖u‖ ^ 2 + ‖u‖ - 5 / 4 := by
        norm_num at hsq
        linarith only [hsq, le_of_not_ge h]
      nlinarith only [mul_pos (sub_pos.mpr hr) hp, h₁]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ htu
    have hr := mem_ball_zero_iff.mp hu
    have hsq := pow_lt_pow_left₀ hr (norm_nonneg u) (by decide : 2 ≠ 0)
    have h := (model_factor_norm_le _ htu).2.2
    rw [(bCore_norms u).1] at h
    nlinarith only [h, hsq]

/-- The parametrized trace has exactly the range obtained by restricting
the carved handle to the ambient vertical solid torus. -/
theorem SliceDiscCarvedHandle4D.range_verticalTrace_eq_preimage
    {ι : Type} [Fintype ι] (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    Set.range (C.ballEmb_verticalTrace_emb i).toFun =
      solidTorusToHandle ⁻¹' Set.range (C.ballEmb i) := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨solidTorusToHandle u, C.ballEmb_verticalTrace_eq i u⟩
  · rintro ⟨p, hp⟩
    have hq : solidTorusToHandle q ∈ verticalBoundaryH :=
      mem_sphere_zero_iff_norm.mp q.2.2
    have hpB : C.ballEmb i p ∈ HandleBoundary := by
      rw [hp, handleBoundary_eq_union]
      exact Or.inr hq
    have hpV := (C.ballEmb_mem_handleBoundary_iff i p).mp hpB
    let u : SolidTorus := (p.1, ⟨p.2.1, mem_sphere_zero_iff_norm.mpr hpV⟩)
    have hu : solidTorusToHandle u = p := rfl
    have he := C.ballEmb_verticalTrace_eq i u
    rw [hu, hp] at he
    exact ⟨u, injective_solidTorusToHandle he.symm⟩

/-- A homeomorphism of the vertical solid torus fixed along its boundary
extends over the four-dimensional handle, fixing the attaching face. -/
theorem exists_standardHandleHomeo_extending_vertical
    (e : verticalBoundaryH ≃ₜ verticalBoundaryH)
    (hfix : ∀ x : verticalBoundaryH, x.1 ∈ attachingBoundaryH → e x = x) :
    ∃ F : StandardHandleH ≃ₜ StandardHandleH,
      (∀ x ∈ attachingBoundaryH, F x = x) ∧
      (∀ x : verticalBoundaryH, F x.1 = (e x).1) := by
  classical
  let v : Set HandleBoundary := Subtype.val ⁻¹' verticalBoundaryH
  let a : Set HandleBoundary := Subtype.val ⁻¹' attachingBoundaryH
  have hv : IsClosed v := isClosed_verticalBoundaryH.preimage continuous_subtype_val
  have ha : IsClosed a := isClosed_attachingBoundaryH.preimage continuous_subtype_val
  have hv_sub : verticalBoundaryH ⊆ HandleBoundary := by
    rw [handleBoundary_eq_union]
    exact subset_union_right
  have ha_sub : attachingBoundaryH ⊆ HandleBoundary := by
    rw [handleBoundary_eq_union]
    exact subset_union_left
  have hcover : a ∪ v = univ := by
    apply eq_univ_of_forall
    intro x
    show x.1 ∈ attachingBoundaryH ∪ verticalBoundaryH
    rw [← handleBoundary_eq_union]
    exact x.2
  let extend (g : verticalBoundaryH ≃ₜ verticalBoundaryH) (x : HandleBoundary) : HandleBoundary :=
    if hx : x.1 ∈ verticalBoundaryH then
      ⟨(g ⟨x.1, hx⟩).1, hv_sub (g ⟨x.1, hx⟩).2⟩
    else x
  have heV (g : verticalBoundaryH ≃ₜ verticalBoundaryH) (x : HandleBoundary) (hx : x ∈ v) :
      (extend g x).1 = (g ⟨x.1, hx⟩).1 := by
    unfold extend
    rw [dite_eq_left (show x.1 ∈ verticalBoundaryH from hx)]
  have heA (g : verticalBoundaryH ≃ₜ verticalBoundaryH)
      (hg : ∀ x : verticalBoundaryH, x.1 ∈ attachingBoundaryH → g x = x)
      (x : HandleBoundary) (hx : x ∈ a) : extend g x = x := by
    by_cases h : x ∈ v
    · exact Subtype.ext ((heV g x h).trans (congrArg Subtype.val (hg ⟨x.1, h⟩ hx)))
    · exact dite_eq_right h
  have hinv (g : verticalBoundaryH ≃ₜ verticalBoundaryH) (x : HandleBoundary) :
      extend g.symm (extend g x) = x := by
    by_cases hx : x ∈ v
    · have hgv : extend g x ∈ v := by
        change (extend g x).1 ∈ verticalBoundaryH
        rw [heV g x hx]
        exact (g ⟨x.1, hx⟩).2
      have hxg : (⟨(extend g x).1, hgv⟩ : verticalBoundaryH) = g ⟨x.1, hx⟩ :=
        Subtype.ext (heV g x hx)
      apply Subtype.ext
      rw [heV g.symm _ hgv, hxg, g.symm_apply_apply]
    · have h (k : verticalBoundaryH ≃ₜ verticalBoundaryH) : extend k x = x := dite_eq_right hx
      rw [h, h]
  have hcont : Continuous (extend e) := by
    apply Continuous.subtype_mk
    rw [← continuousOn_univ, ← hcover]
    apply ContinuousOn.union_of_isClosed _ _ ha hv
    · exact continuous_subtype_val.continuousOn.congr (fun x hx =>
        congrArg Subtype.val (heA e hfix x hx))
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun x : v => (extend e x.1).1)
      have heq : (fun x : v => (extend e x.1).1) =
          fun x : v => (e ⟨x.1.1, x.2⟩).1 :=
        funext (fun x => heV e x.1 x.2)
      rw [heq]
      exact continuous_subtype_val.comp (e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  let : CompactSpace HandleBoundary :=
    isCompact_iff_compactSpace.mp isClosed_handleBoundary.isCompact
  let eBoundary : HandleBoundary ≃ₜ HandleBoundary :=
    hcont.homeoOfEquivCompactToT2
      (f := ⟨extend e, extend e.symm, hinv e, hinv e.symm⟩)
  let bdryBall : HandleBoundary ≃ₜ BallBdry 4 :=
    handleToBall4.subtype (fun x => (handleToBall4_mem_ballBdry_iff x).symm)
  let sphereMap := (bdryBall.symm.trans eBoundary).trans bdryBall
  let F := (handleToBall4.trans (alexanderHomeo sphereMap)).trans handleToBall4.symm
  have hF (x : HandleBoundary) : F x.1 = (extend e x).1 := by
    change handleToBall4.symm (alexanderHomeo sphereMap (bdryBall x).1) = _
    rw [alexanderHomeo_apply_ballBdry]
    change handleToBall4.symm
      (handleToBall4 (extend e (bdryBall.symm (bdryBall x))).1) = _
    rw [bdryBall.symm_apply_apply, handleToBall4.symm_apply_apply]
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    let q : HandleBoundary := ⟨x, ha_sub hx⟩
    exact (hF q).trans (congrArg Subtype.val (heA e hfix q hx))
  · intro x
    let q : HandleBoundary := ⟨x.1, hv_sub x.2⟩
    exact (hF q).trans (heV e q x.2)

#print axioms modelPuncturedTorusProductHomeo
#print axioms modelPuncturedTorusProductHomeo_apply
#print axioms modelPuncturedTorusProductHomeo_mem_int
#print axioms modelPuncturedTorusSeamHomeo
#print axioms modelPuncturedTorusSeamHomeo_apply

#print axioms proposed_puncturedTorus_coreDiscs_intersect
#print axioms proposed_puncturedTorus_ACore_leaves_bidisc
#print axioms exists_disjoint_puncturedTorus_basis_coreDiscs
#print axioms SliceDiscCarvedHandle4D.range_verticalTrace_eq_preimage
#print axioms exists_standardHandleHomeo_extending_vertical

end Poincare4DModern.Core
