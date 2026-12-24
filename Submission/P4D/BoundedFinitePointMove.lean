import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.Approximation.Perturbation.SmallPerturbation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual bounded point moves. The open-orbit argument is adapted from the
reference AmbientPointMove, with a new explicit Lipschitz bump replacing its PL
simplex construction. No global manifold PL structure is used. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace BoundedFinitePointMove

abbrev E4 := EuclideanSpace ℝ (Fin 4)

private theorem small_move {p q : E4} {r : ℝ} (hr : 0 < r) (hq : dist q p < r) :
    ∃ h : E4 ≃ₜ E4, EqOn h id (ball p r)ᶜ ∧ h p = q := by
  let φ : E4 → ℝ := fun x => max 0 (r - dist x p)
  let v : E4 := r⁻¹ • (q - p)
  have hbase : LipschitzWith 1 (fun x : E4 => r - dist x p) := by
    apply LipschitzWith.of_le_add
    intro x y
    linarith [dist_triangle y x p, dist_comm y x]
  have hφ : LipschitzWith 1 φ := hbase.const_max 0
  have hu : LipschitzWith ‖v‖₊ (fun x => φ x • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul, coe_nnnorm, mul_comm] using
      mul_le_mul_of_nonneg_right (hφ.dist_le_mul x y) (norm_nonneg v)
  have hv : ‖v‖₊ < 1 := by
    change ‖v‖ < 1
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_lt_one₀ hr]
    exact (dist_eq_norm q p) ▸ hq
  let h := DifferentialGeometry.Topology.Engulfing.smallPerturbationHomeomorph
    (fun x => φ x • v) hu hv
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    apply DifferentialGeometry.Topology.Engulfing.smallPerturbationHomeomorph_fixed
    have hxr : r ≤ dist x p := not_lt.mp hx
    simp [φ, max_eq_left (sub_nonpos.mpr hxr)]
  · change p + φ p • v = q
    simp [φ, v, max_eq_right hr.le, smul_smul, hr.ne']

/-- An actual point move in an original open connected set, from explicit local bumps. -/
theorem exists_move_in_open {U : Set E4} (hU : IsOpen U) (hc : IsPreconnected U)
    {p q : E4} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ h : E4 ≃ₜ E4, EqOn h id Uᶜ ∧ h p = q := by
  classical
  let A : Set E4 := {x | x ∈ U ∧ ∃ h : E4 ≃ₜ E4, EqOn h id Uᶜ ∧ h p = x}
  have hlocal (x : E4) (hx : x ∈ U) :
      ∃ V : Set E4, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, ∃ h : E4 ≃ₜ E4, EqOn h id Uᶜ ∧ h x = y := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, hsub, ?_⟩
    intro y hy
    obtain ⟨h, hf, hm⟩ := small_move hr hy
    exact ⟨h, hf.mono (compl_subset_compl.mpr hsub), hm⟩
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU, h, hfix, hpx⟩
    obtain ⟨V, hV, hxV, hVU, hmove⟩ := hlocal x hxU
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    obtain ⟨g, gfix, hxy⟩ := hmove y hy
    refine ⟨hVU hy, h.trans g, ?_, ?_⟩
    · intro z hz
      exact (congrArg g (hfix hz)).trans (gfix hz)
    · change g (h p) = y
      rw [hpx, hxy]
  have hB : IsOpen (U \ A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU, hxA⟩
    obtain ⟨V, hV, hxV, hVU, hmove⟩ := hlocal x hxU
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    refine ⟨hVU hy, ?_⟩
    rintro ⟨_, h, hfix, hpy⟩
    obtain ⟨g, gfix, hxy⟩ := hmove y hy
    apply hxA
    refine ⟨hxU, h.trans g.symm, ?_, ?_⟩
    · intro z hz
      have hg : g.symm z = z := g.symm_apply_eq.mpr (gfix hz).symm
      exact (congrArg g.symm (hfix hz)).trans hg
    · change g.symm (h p) = x
      rw [hpy, ← hxy, g.symm_apply_apply]
  have hpA : p ∈ A := ⟨hp, Homeomorph.refl E4, fun _ _ => rfl, rfl⟩
  have hUA : U ⊆ A := hc.subset_left_of_subset_union hA hB disjoint_sdiff_right
    (fun x hx => by
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩) ⟨p, hp, hpA⟩
  exact (hUA hq).2

private theorem ball_sdiff_finite_preconnected (o : E4) {r : ℝ} (hr : 0 < r)
    {F : Set E4} (hF : F.Finite) : IsPreconnected (ball o r \ F) := by
  let j := OpenPartialHomeomorph.univBall o r
  have hj : IsOpenEmbedding j := j.isOpenEmbedding (OpenPartialHomeomorph.univBall_source o r)
  have hrange : range j = ball o r := by
    simpa only [j, OpenPartialHomeomorph.univBall_source, image_univ,
      OpenPartialHomeomorph.univBall_target o hr] using j.image_source_eq_target
  have hfinite : (j ⁻¹' F).Finite := hF.preimage hj.injective.injOn
  have hrank : 1 < Module.rank ℝ E4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [E4, finrank_euclideanSpace_fin]
  have hc := hfinite.countable.isPathConnected_compl_of_one_lt_rank hrank
  have heq : j '' (j ⁻¹' F)ᶜ = ball o r \ F := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hrange ▸ mem_range_self x, hx⟩
    · rintro ⟨hy, hyF⟩
      obtain ⟨x, rfl⟩ := hrange.symm ▸ hy
      exact ⟨x, hyF, rfl⟩
  rw [← heq]
  exact hc.isConnected.isPreconnected.image j hj.continuous.continuousOn

/-- Support is compact and lies strictly inside the ORIGINAL ball. -/
theorem exists_point_move (o : E4) {R : ℝ} {F : Set E4} (hF : F.Finite)
    {p q : E4} (hp : p ∈ ball o R \ F) (hq : q ∈ ball o R \ F) :
    ∃ h : E4 ≃ₜ E4, h p = q ∧ EqOn h id F ∧
      IsCompact (closure {x | h x ≠ x}) ∧ closure {x | h x ≠ x} ⊆ ball o R := by
  obtain ⟨r, hrmin, hrR⟩ := exists_between
    (show max (dist p o) (dist q o) < R from max_lt hp.1 hq.1)
  have hr : 0 < r := (dist_nonneg.trans (le_max_left _ _)).trans_lt hrmin
  have hp' : p ∈ ball o r \ F := ⟨(le_max_left _ _).trans_lt hrmin, hp.2⟩
  have hq' : q ∈ ball o r \ F := ⟨(le_max_right _ _).trans_lt hrmin, hq.2⟩
  obtain ⟨h, hfix, hmap⟩ := exists_move_in_open (isOpen_ball.sdiff hF.isClosed)
    (ball_sdiff_finite_preconnected o hr hF) hp' hq'
  have hsupport : closure {x | h x ≠ x} ⊆ closedBall o r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply ball_subset_closedBall
    by_contra hn
    exact hx (hfix (fun hxin => hn hxin.1))
  refine ⟨h, hmap, ?_, (isCompact_closedBall o r).of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans (closedBall_subset_ball hrR)⟩
  intro x hx
  exact hfix (fun hxin => hxin.2 hx)

/-- Prescribed fresh finite configurations in the same original ball, retaining F. -/
theorem exists_finite_point_move (n : ℕ) (o : E4) {R : ℝ} {F : Set E4}
    (hF : F.Finite) (a b : Fin n → E4) (ha : Function.Injective a)
    (hb : Function.Injective b) (hfresh : ∀ i j, a i ≠ b j)
    (haBall : ∀ i, a i ∈ ball o R \ F) (hbBall : ∀ i, b i ∈ ball o R \ F) :
    ∃ h : E4 ≃ₜ E4, (∀ i, h (a i) = b i) ∧ EqOn h id F ∧
      IsCompact (closure {x | h x ≠ x}) ∧ closure {x | h x ≠ x} ⊆ ball o R := by
  classical
  induction n generalizing F with
  | zero =>
    refine ⟨Homeomorph.refl E4, fun i => Fin.elim0 i, fun _ _ => rfl, ?_, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨h, hmap, hfix, hcompact, hsub⟩ :=
      ih (hF.insert (a 0)) (fun i => a i.succ) (fun i => b i.succ)
        (ha.comp (Fin.succ_injective n)) (hb.comp (Fin.succ_injective n))
        (fun i j => hfresh i.succ j.succ)
        (fun i => ⟨(haBall i.succ).1, by
          simp only [mem_insert_iff, not_or]
          exact ⟨fun he => Fin.succ_ne_zero i (ha he), (haBall i.succ).2⟩⟩)
        (fun i => ⟨(hbBall i.succ).1, by
          simp only [mem_insert_iff, not_or]
          exact ⟨fun he => hfresh 0 i.succ he.symm, (hbBall i.succ).2⟩⟩)
    let B : Set E4 := range (fun i : Fin n => b i.succ)
    have hB : B.Finite := finite_range _
    have hp : a 0 ∈ ball o R \ (F ∪ B) := by
      refine ⟨(haBall 0).1, ?_⟩
      rintro (hf | ⟨i, he⟩)
      · exact (haBall 0).2 hf
      · exact hfresh 0 i.succ he.symm
    have hq : b 0 ∈ ball o R \ (F ∪ B) := by
      refine ⟨(hbBall 0).1, ?_⟩
      rintro (hf | ⟨i, he⟩)
      · exact (hbBall 0).2 hf
      · exact Fin.succ_ne_zero i (hb he)
    obtain ⟨g, gmap, gfix, gcompact, gsub⟩ := exists_point_move o (hF.union hB) hp hq
    have hs : closure {x | (h.trans g) x ≠ x} ⊆
        closure {x | h x ≠ x} ∪ closure {x | g x ≠ x} := by
      rw [← closure_union]
      apply closure_mono
      intro x hx
      by_cases hh : h x = x
      · exact Or.inr (by simpa [Homeomorph.trans_apply, hh] using hx)
      · exact Or.inl hh
    refine ⟨h.trans g, ?_, ?_,
      (hcompact.union gcompact).of_isClosed_subset isClosed_closure hs,
      hs.trans (union_subset hsub gsub)⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · change g (h (a 0)) = b 0
        exact (congrArg g (hfix (Or.inl rfl))).trans gmap
      · change g (h (a i.succ)) = b i.succ
        exact (congrArg g (hmap i)).trans (gfix (Or.inr ⟨i, rfl⟩))
    · intro x hx
      exact (congrArg g (hfix (mem_insert_of_mem _ hx))).trans (gfix (Or.inl hx))

/-- The finite theorem actually moves 0 to a unit vector, fixing its negative. -/
theorem nonidentity_calibration :
    let e : E4 := PiLp.single 2 (0 : Fin 4) (1 : ℝ)
    ∃ h : E4 ≃ₜ E4, h 0 = e ∧ h (-e) = -e ∧ h ≠ Homeomorph.refl E4 ∧
      IsCompact (closure {x | h x ≠ x}) ∧ closure {x | h x ≠ x} ⊆ ball 0 2 := by
  dsimp only
  let e : E4 := PiLp.single 2 (0 : Fin 4) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have h0neg : (0 : E4) ≠ -e := by simpa using he0
  have heneg : e ≠ -e := by
    intro h
    have hcoord := congrArg (fun x : E4 => x (0 : Fin 4)) h
    norm_num [e, PiLp.single_apply] at hcoord
  obtain ⟨h, hm, hf, hc, hs⟩ := exists_finite_point_move 1 (0 : E4) (R := 2)
    (finite_singleton (-e)) (fun _ => 0) (fun _ => e)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => he0.symm)
    (fun _ => ⟨by simp, by simpa using h0neg⟩)
    (fun _ => ⟨by simp [mem_ball, dist_zero_right, he], by simpa using heneg⟩)
  refine ⟨h, hm 0, hf (mem_singleton (-e)), ?_, hc, hs⟩
  intro hid
  have hzero := hm 0
  rw [hid] at hzero
  exact he0 hzero.symm

end BoundedFinitePointMove
