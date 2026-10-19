import FibreContraction
import CircleContraction
import Unclasp

/-!
# Relative unclasping: shrinking the standard tube while fixing a transverse disk

Freedman 1982, Lemma 8.1 (p. 427) and Diagram 8.2 (p. 428): the shrinking homeomorphisms of Theorem 7.4
Addendum D "can be chosen to be the identity on `d` and near boundary `d`. … the shrinking homeomorphisms
consist of an unclasping (away from `d`) followed by an ambient isotopy which may be taken to be the identity
near `d`"; in the diagram, "the point `z` is an intersection of `d` and `S_n`", and an "ambient isotopy fixed near
`d ∪ S_{n−1}` makes `S_n` small".

On the standard model (`Unclasp`): the plane `dPlane = {θ = θ₀, y₁ = 1/2}` meets the clasped loop exactly at the
point `z₀ = (θ₀, 1/2, -1/4)` of strand `P`, transversally (the strand runs in the `θ` direction). The lift and the
twist of `Unclasp` fix `dPlane` pointwise (their cutoffs vanish at `θ₀` and at `y₁ = 1/2`). The "ambient isotopy
fixed near `d`" is realised by two explicit contractions with variable factors:

* `fibreContraction` (fibre coordinate `w` towards `c₁ = -1/4`, factor `ℓ₁ (θ, y₁)` equal to `1` near the plane and
  to a small `l` away from it) — points of the moved loop away from the plane are pulled to the fibre of `z₀`,
  points near the plane are already near `z₀` (compactness: the moved loop meets the plane only at `z₀`);
* `circleContraction` (coordinates `(θ, y₁)` towards `(θ₀, 1/2)`, factor `ℓ₂ w` equal to `1/2` near the fibre of
  `z₀`), iterated: every point of the moved loop has box norm `≤ 126/127 < 1`, so the iterates bring the whole
  loop arbitrarily close to the plane and then to `z₀` (`exists_iterate_profile_le_half`).

The composite `g` fixes `dPlane` pointwise, is the identity outside `solidTorus 2`, preserves every `solidTorus r`
(`r ≥ 2`), and carries a thin closed tube around the loop into any prescribed ball around `z₀`
(`exists_unclasp_rel`). The stage torus is `solidTorus 2` here (the fibre contraction needs room `‖c₁‖ + 3/2`
around the fibre of `z₀`). In 4 dimensions a 2-plane does not separate, which is why the loop can be collapsed to a
point of the plane without moving the plane; the explicit formulas never use this fact — it is built into the
coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

/-! ### The base point and the transverse plane -/

/-- The base point `z₀ = (θ₀, 1/2, -1/4)` on strand `P`. -/
def z₀ : Ambient := pt θ₀r (1 / 2) (-(1 / 4)) 0

/-- The plane `{θ = θ₀, y₁ = 1/2}` through `z₀`, transverse to the strand. -/
def dPlane : Set Ambient := {p | p.1 = θ₀ ∧ p.2.1 = 1 / 2}

theorem z₀_fst : z₀.1 = θ₀ := rfl
theorem z₀_snd_fst : z₀.2.1 = 1 / 2 := rfl
theorem z₀_snd_snd : z₀.2.2 = c₁ := by simp [z₀, pt, c₁]

theorem z₀_mem_dPlane : z₀ ∈ dPlane := ⟨rfl, rfl⟩

theorem z₀_mem_whiteheadLoop : z₀ ∈ whiteheadLoop := by
  have hP : z₀ ∈ strandP := ⟨θ₀r, ⟨by unfold bPar θ₀r; linarith [Real.pi_pos],
    by unfold aPar θ₀r; linarith [Real.pi_pos]⟩, rfl⟩
  unfold whiteheadLoop
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ hP))))))))))

/-- Two reals within `π` of each other define the same angle only if they are equal. -/
theorem coe_eq_coe_of_abs_le {t u : ℝ} (h : |t - u| ≤ π) (he : (t : Real.Angle) = u) : t = u := by
  have : ‖((t - u : ℝ) : Real.Angle)‖ = 0 := by
    rw [Real.Angle.coe_sub, he, sub_self, norm_zero]
  rw [norm_angle_coe h, abs_eq_zero, sub_eq_zero] at this
  exact this

theorem coe_ne_coe_of_abs_le {t u : ℝ} (h : |t - u| ≤ π) (hne : t ≠ u) : (t : Real.Angle) ≠ u :=
  fun he => hne (coe_eq_coe_of_abs_le h he)

theorem coe_ne_coe_of_abs_le' {t u : ℝ} (h : |t + 2 * π - u| ≤ π) (hne : t + 2 * π ≠ u) :
    (t : Real.Angle) ≠ u := by
  have : ((t + 2 * π : ℝ) : Real.Angle) = t := by rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  rw [← this]
  exact coe_ne_coe_of_abs_le h hne

/-- The loop meets the plane only at `z₀`. -/
theorem eq_z₀_of_mem_whiteheadLoop_of_mem_dPlane {p : Ambient} (hp : p ∈ whiteheadLoop) (hd : p ∈ dPlane) :
    p = z₀ := by
  obtain ⟨hθ, hy⟩ := hd
  have hπ := Real.pi_pos
  simp only [whiteheadLoop, strandP, strandQ, hook1LegP, hook1LegQ, hook1Bar, hook2LegU, hook2LegD, hook2Bar,
    connP1, connP2, connQ1, connQ2, mem_union, mem_image] at hp
  rcases hp with ((((((((((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) |
    ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
  · -- strand P: the angle forces `s = θ₀r`
    obtain ⟨h1, h2⟩ := hs
    have hs' : s = θ₀r := coe_eq_coe_of_abs_le (by unfold bPar aPar θ₀r at *; rw [abs_le]; constructor <;> linarith) hθ
    rw [hs']; rfl
  · exact absurd hy (by show (-(1 / 2) : ℝ) ≠ 1 / 2; norm_num)
  · -- hook 1, upper leg: `θ ∈ [-π/4, -π/8]` is never `θ₀`
    obtain ⟨h1, h2⟩ := hs
    exact absurd hθ (coe_ne_coe_of_abs_le' (by unfold aPar θ₁r θ₀r at *; rw [abs_le]; constructor <;> linarith)
      (by unfold aPar θ₁r θ₀r at *; linarith))
  · exact absurd hy (by show (-(1 / 2) : ℝ) ≠ 1 / 2; norm_num)
  · -- hook 1, crossbar at `θ₁`
    exact absurd hθ (coe_ne_coe_of_abs_le' (by unfold θ₁r θ₀r; rw [abs_le]; constructor <;> linarith)
      (by unfold θ₁r θ₀r; linarith))
  · exact absurd hy (by show (0 : ℝ) ≠ 1 / 2; norm_num)
  · exact absurd hy (by show (0 : ℝ) ≠ 1 / 2; norm_num)
  · exact absurd hy (by show (0 : ℝ) ≠ 1 / 2; norm_num)
  · -- connector P1 at `θ = π/4`
    exact absurd hθ (coe_ne_coe_of_abs_le (by unfold bPar θ₀r; rw [abs_le]; constructor <;> linarith)
      (by unfold bPar θ₀r; linarith))
  · exact absurd hθ (coe_ne_coe_of_abs_le (by unfold bPar θ₀r; rw [abs_le]; constructor <;> linarith)
      (by unfold bPar θ₀r; linarith))
  · exact absurd hy (by show (-(1 / 2) : ℝ) ≠ 1 / 2; norm_num)
  · exact absurd hθ (coe_ne_coe_of_abs_le (by unfold bPar θ₀r; rw [abs_le]; constructor <;> linarith)
      (by unfold bPar θ₀r; linarith))

/-! ### The lift and the twist fix the plane -/

theorem cutΘ_θ₀ : cutΘ θ₀ = 0 := by
  unfold cutΘ
  refine cut_of_le_abs (by linarith [Real.pi_pos]) ?_
  rw [← norm_angle_eq_abs_toReal]
  have h : θ₀ - (θ₂r : Real.Angle) = ((θ₀r - θ₂r - 2 * π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]; rfl
  rw [h, norm_angle_coe (by unfold θ₀r θ₂r; rw [abs_le]; constructor <;> linarith [Real.pi_pos])]
  unfold θ₀r θ₂r
  rw [abs_of_neg (by linarith [Real.pi_pos])]
  linarith [Real.pi_pos]

theorem unclaspTwist_apply_of_mem_dPlane {p : Ambient} (hp : p ∈ dPlane) : unclaspTwist p = p :=
  unclaspTwist_apply_of_cutΘ (by rw [hp.1]; exact cutΘ_θ₀)

theorem unclaspShear_apply_of_mem_dPlane {p : Ambient} (hp : p ∈ dPlane) : unclaspShear p = p :=
  unclaspShear_apply_of_cutY (by rw [hp.2]; exact cutY_half)

/-- The lift and twist are the identity outside `solidTorus (7/8)`. -/
theorem twistShear_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) :
    unclaspShear (unclaspTwist p) = p := by
  have hn : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  have hcases : cutY p.2.1 = 0 ∨ twistB ‖p.2.2‖ = 0 := by
    rw [Prod.norm_def, Real.norm_eq_abs] at hn
    rcases max_cases |p.2.1| ‖p.2.2‖ with ⟨h, _⟩ | ⟨h, _⟩
    · left; rw [h] at hn; exact cut_of_le_abs (by norm_num) (by linarith)
    · right; rw [h] at hn; exact twistB_of_ge hn.le
  have htwist : unclaspTwist p = p := by
    refine fibreTwist_apply_of_eq_zero _ _ _ _ ?_
    rw [twistAngle_eq]
    rcases hcases with h | h <;> rw [h] <;> ring
  have hshear : unclaspShear p = p := by
    refine circleShear_apply_of_eq_zero _ _ ?_
    show ρmax * cutY p.2.1 * rcut (1 / 16) (3 / 16) ‖p.2.2 - c₁‖ * twistB ‖p.2.2‖ = 0
    rcases hcases with h | h <;> rw [h] <;> ring
  rw [htwist, hshear]

theorem twistShear_mem_solidTorus_iff {r : ℝ} {p : Ambient} :
    unclaspShear (unclaspTwist p) ∈ solidTorus r ↔ p ∈ solidTorus r := by
  rw [unclaspShear, circleShear_mem_solidTorus_iff, unclaspTwist, fibreTwist_mem_solidTorus_iff]

/-! ### The moved loop and its box norm -/

/-- The lifted and twisted loop. -/
def movedLoop : Set Ambient := (fun p => unclaspShear (unclaspTwist p)) '' whiteheadLoop

theorem isCompact_movedLoop : IsCompact movedLoop :=
  isCompact_whiteheadLoop.image (unclaspShear.continuous.comp unclaspTwist.continuous)

theorem good_of_mem_movedLoop {q : Ambient} (hq : q ∈ movedLoop) : Good q := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact whiteheadLoop_good hp

theorem z₀_mem_movedLoop : z₀ ∈ movedLoop :=
  ⟨z₀, z₀_mem_whiteheadLoop, by
    show unclaspShear (unclaspTwist z₀) = z₀
    rw [unclaspTwist_apply_of_mem_dPlane z₀_mem_dPlane, unclaspShear_apply_of_mem_dPlane z₀_mem_dPlane]⟩

/-- The moved loop meets the plane only at `z₀`. -/
theorem eq_z₀_of_mem_movedLoop_of_mem_dPlane {q : Ambient} (hq : q ∈ movedLoop) (hd : q ∈ dPlane) : q = z₀ := by
  obtain ⟨p, hp, rfl⟩ := hq
  change unclaspShear (unclaspTwist p) ∈ dPlane at hd
  show unclaspShear (unclaspTwist p) = z₀
  have hfix : unclaspShear (unclaspTwist (unclaspShear (unclaspTwist p))) = unclaspShear (unclaspTwist p) := by
    rw [unclaspTwist_apply_of_mem_dPlane hd, unclaspShear_apply_of_mem_dPlane hd]
  have hpp : unclaspShear (unclaspTwist p) = p :=
    unclaspTwist.injective (unclaspShear.injective hfix)
  rw [hpp] at hd ⊢
  exact eq_z₀_of_mem_whiteheadLoop_of_mem_dPlane hp hd

/-- The `y₁`-radius of the contraction boxes. -/
def Rc : ℝ := 3 / 2

theorem Rc_pos : 0 < Rc := by norm_num [Rc]

/-- The `(θ, y₁)` box norm relative to `(θ₀, 1/2)`, as a function on `Real.Angle × ℝ`. -/
def uNorm (q : Real.Angle × ℝ) : ℝ := max (‖q.1 - θ₀‖ / R₁) (|q.2 - 1 / 2| / Rc)

theorem continuous_uNorm : Continuous uNorm :=
  ((continuous_fst.sub continuous_const).norm.div_const _).max
    ((continuous_snd.sub continuous_const).abs.div_const _)

theorem uNorm_nonneg (q : Real.Angle × ℝ) : 0 ≤ uNorm q :=
  le_max_of_le_left (div_nonneg (norm_nonneg _) R₁_pos.le)

theorem cNorm_eq_uNorm (p : Ambient) : cNorm θ₀ (1 / 2) R₁ Rc p = uNorm (p.1, p.2.1) := rfl

theorem uNorm_eq_zero_iff (q : Real.Angle × ℝ) : uNorm q = 0 ↔ q.1 = θ₀ ∧ q.2 = 1 / 2 := by
  unfold uNorm
  constructor
  · intro h
    have h1 : ‖q.1 - θ₀‖ / R₁ ≤ 0 := h ▸ le_max_left _ _
    have h2 : |q.2 - 1 / 2| / Rc ≤ 0 := h ▸ le_max_right _ _
    rw [div_le_iff₀ R₁_pos, zero_mul] at h1
    rw [div_le_iff₀ Rc_pos, zero_mul] at h2
    exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))),
      sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sub_self, sub_self, norm_zero, abs_zero, zero_div, zero_div, max_self]

theorem uNorm_of_mem_dPlane {p : Ambient} (hp : p ∈ dPlane) : uNorm (p.1, p.2.1) = 0 :=
  (uNorm_eq_zero_iff _).2 hp

/-- Points of the moved loop have box norm at most `126/127`. -/
theorem uNorm_le_of_good {q : Ambient} (hq : Good q) : uNorm (q.1, q.2.1) ≤ 126 / 127 := by
  obtain ⟨⟨u, hu, hq1⟩, hq2⟩ := hq
  have hπ := Real.pi_pos
  have hu' : |u| ≤ π := hu.trans (by linarith)
  have hy : |q.2.1| ≤ 1 / 2 := by
    have := hq2; rw [Prod.norm_def, Real.norm_eq_abs] at this; exact (le_max_left _ _).trans this
  unfold uNorm
  refine max_le ?_ ?_
  · show ‖q.1 - θ₀‖ / R₁ ≤ 126 / 127
    rw [hq1, θ₀, ← Real.Angle.coe_sub, add_sub_cancel_right, norm_angle_coe hu', div_le_iff₀ R₁_pos]
    unfold R₁
    linarith
  · rw [div_le_iff₀ Rc_pos]
    unfold Rc
    rw [abs_le] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]

theorem norm_sub_c₁_le_of_good {q : Ambient} (hq : Good q) : ‖q.2.2 - c₁‖ ≤ 3 / 4 := by
  have hw : ‖q.2.2‖ ≤ 1 / 2 := by
    have := hq.2; rw [Prod.norm_def] at this; exact (le_max_right _ _).trans this
  calc ‖q.2.2 - c₁‖ ≤ ‖q.2.2‖ + ‖c₁‖ := _root_.norm_sub_le _ _
    _ ≤ 1 / 2 + 1 / 4 := by rw [norm_c₁]; linarith
    _ = 3 / 4 := by norm_num

/-! ### The compactness bound: near the plane, the moved loop is near `z₀` -/

/-- For every `η > 0` there is `δ > 0` such that points of the moved loop with box norm `< δ` have fibre
coordinate within `η` of `c₁`. -/
theorem exists_delta {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ movedLoop, uNorm (q.1, q.2.1) < δ → ‖q.2.2 - c₁‖ ≤ η := by
  set K := movedLoop ∩ {q : Ambient | η ≤ ‖q.2.2 - c₁‖} with hK
  have hKc : IsCompact K :=
    isCompact_movedLoop.inter_right (isClosed_le continuous_const (continuous_snd.snd.sub continuous_const).norm)
  have hcont : Continuous fun q : Ambient => uNorm (q.1, q.2.1) :=
    continuous_uNorm.comp (continuous_fst.prodMk continuous_snd.fst)
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun q hq _ => ?_⟩
    by_contra hlt
    push Not at hlt
    have : q ∈ K := ⟨hq, hlt.le⟩
    rw [hempty] at this
    exact this.elim
  · obtain ⟨q₀, hq₀K, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨uNorm (q₀.1, q₀.2.1), ?_, fun q hq hlt => ?_⟩
    · rcases (uNorm_nonneg (q₀.1, q₀.2.1)).lt_or_eq with h | h
      · exact h
      · exfalso
        have hd : q₀ ∈ dPlane := (uNorm_eq_zero_iff _).1 h.symm
        have hz : q₀ = z₀ := eq_z₀_of_mem_movedLoop_of_mem_dPlane hq₀K.1 hd
        have : η ≤ ‖q₀.2.2 - c₁‖ := hq₀K.2
        rw [hz, z₀_snd_snd, sub_self, norm_zero] at this
        linarith
    · by_contra hlt'
      push Not at hlt'
      have hqK : q ∈ K := ⟨hq, hlt'.le⟩
      exact absurd hlt (not_lt.2 (hmin hqK))

/-! ### The factor functions -/

/-- The bump in the box norm: `0` for `r ≤ δ/2`, `1` on `[δ, 126/127]`, `0` for `r ≥ 1`. -/
def bump (δ r : ℝ) : ℝ := rcut (δ / 2) δ r * cut (126 / 127) 1 r

theorem continuous_bump (δ : ℝ) : Continuous (bump δ) := (continuous_rcut _ _).mul (continuous_cut _ _)

theorem bump_nonneg (δ r : ℝ) : 0 ≤ bump δ r := mul_nonneg (rcut_nonneg _ _ _) (cut_nonneg _ _ _)

theorem bump_le_one (δ r : ℝ) : bump δ r ≤ 1 :=
  calc bump δ r ≤ 1 * 1 := mul_le_mul (rcut_le_one _ _ _) (cut_le_one _ _ _) (cut_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem bump_of_le_half {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr : r ≤ δ / 2) : bump δ r = 0 := by
  rw [bump, rcut_of_abs_le (by linarith) (by rw [abs_of_nonneg hr0]; exact hr), zero_mul]

theorem bump_of_one_le {δ r : ℝ} (hr0 : 0 ≤ r) (hr : 1 ≤ r) : bump δ r = 0 := by
  rw [bump, cut_of_le_abs (by norm_num) (by rw [abs_of_nonneg hr0]; exact hr), mul_zero]

theorem bump_of_mem {δ r : ℝ} (hδ : 0 < δ) (hr1 : δ ≤ r) (hr2 : r ≤ 126 / 127) : bump δ r = 1 := by
  have hr0 : 0 ≤ r := hδ.le.trans hr1
  rw [bump, rcut_of_le_abs (by linarith) (by rw [abs_of_nonneg hr0]; exact hr1),
    cut_of_abs_le (by norm_num) (by rw [abs_of_nonneg hr0]; exact hr2), one_mul]

/-- The factor of the fibre contraction: `1` near the plane and far away, `l` on the moved loop away from the
plane. -/
def ℓ₁ (δ l : ℝ) (q : Real.Angle × ℝ) : ℝ := 1 - (1 - l) * bump δ (uNorm q)

theorem continuous_ℓ₁ (δ l : ℝ) : Continuous (ℓ₁ δ l) :=
  continuous_const.sub (continuous_const.mul ((continuous_bump δ).comp continuous_uNorm))

theorem ℓ₁_le_one {δ l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : ℓ₁ δ l q ≤ 1 := by
  unfold ℓ₁
  have := mul_nonneg (sub_nonneg.2 hl1) (bump_nonneg δ (uNorm q))
  linarith

theorem le_ℓ₁ {δ l : ℝ} (hl1 : l ≤ 1) (q : Real.Angle × ℝ) : l ≤ ℓ₁ δ l q := by
  unfold ℓ₁
  have := mul_le_mul_of_nonneg_left (bump_le_one δ (uNorm q)) (sub_nonneg.2 hl1)
  linarith

theorem ℓ₁_of_le_half {δ l : ℝ} (hδ : 0 < δ) {q : Real.Angle × ℝ} (h : uNorm q ≤ δ / 2) : ℓ₁ δ l q = 1 := by
  rw [ℓ₁, bump_of_le_half hδ (uNorm_nonneg q) h, mul_zero, sub_zero]

theorem ℓ₁_of_one_le {δ l : ℝ} {q : Real.Angle × ℝ} (h : 1 ≤ uNorm q) : ℓ₁ δ l q = 1 := by
  rw [ℓ₁, bump_of_one_le (uNorm_nonneg q) h, mul_zero, sub_zero]

theorem ℓ₁_of_mem {δ l : ℝ} (hδ : 0 < δ) {q : Real.Angle × ℝ} (h1 : δ ≤ uNorm q) (h2 : uNorm q ≤ 126 / 127) :
    ℓ₁ δ l q = l := by
  rw [ℓ₁, bump_of_mem hδ h1 h2, mul_one]; ring

/-- The factor of the circle contraction: `l'` near the fibre of `z₀`, `1` far from it. -/
def ℓ₂ (l' : ℝ) (w : ℂ) : ℝ := 1 - (1 - l') * cut 1 (5 / 4) ‖w - c₁‖

theorem continuous_ℓ₂ (l' : ℝ) : Continuous (ℓ₂ l') :=
  continuous_const.sub (continuous_const.mul ((continuous_cut _ _).comp (continuous_id.sub continuous_const).norm))

theorem ℓ₂_le_one {l' : ℝ} (hl1 : l' ≤ 1) (w : ℂ) : ℓ₂ l' w ≤ 1 := by
  unfold ℓ₂
  have := mul_nonneg (sub_nonneg.2 hl1) (cut_nonneg 1 (5 / 4) ‖w - c₁‖)
  linarith

theorem le_ℓ₂ {l' : ℝ} (hl1 : l' ≤ 1) (w : ℂ) : l' ≤ ℓ₂ l' w := by
  unfold ℓ₂
  have := mul_le_mul_of_nonneg_left (cut_le_one 1 (5 / 4) ‖w - c₁‖) (sub_nonneg.2 hl1)
  linarith

theorem ℓ₂_of_le {l' : ℝ} {w : ℂ} (h : ‖w - c₁‖ ≤ 1) : ℓ₂ l' w = l' := by
  rw [ℓ₂, cut_of_abs_le (by norm_num) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h), mul_one]; ring

theorem ℓ₂_of_ge {l' : ℝ} {w : ℂ} (h : 5 / 4 ≤ ‖w - c₁‖) : ℓ₂ l' w = 1 := by
  rw [ℓ₂, cut_of_le_abs (by norm_num) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h), mul_zero, sub_zero]

/-! ### The two contractions -/

section Contractions

variable (δ : ℝ) {l : ℝ} (hδ : 0 < δ) (hl : 0 < l) (hl1 : l ≤ 1)

/-- The fibre contraction towards `c₁` with factor `ℓ₁ δ l`. -/
def relH₁ : Ambient ≃ₜ Ambient :=
  fibreContraction c₁ (ℓ₁ δ l) (R := 3 / 2) (by norm_num) hl (le_ℓ₁ hl1) (ℓ₁_le_one hl1) (continuous_ℓ₁ δ l)

include hδ in
theorem relH₁_apply_of_mem_dPlane {p : Ambient} (hp : p ∈ dPlane) : relH₁ δ hl hl1 p = p :=
  fibreContraction_apply_of_eq_one c₁ (ℓ₁ δ l) (by norm_num) hl (le_ℓ₁ hl1) (ℓ₁_le_one hl1) (continuous_ℓ₁ δ l)
    (ℓ₁_of_le_half hδ (by rw [uNorm_of_mem_dPlane hp]; positivity))

theorem relH₁_fst (p : Ambient) : (relH₁ δ hl hl1 p).1 = p.1 := rfl

theorem relH₁_snd_fst (p : Ambient) : (relH₁ δ hl hl1 p).2.1 = p.2.1 := rfl

/-- The identity outside `solidTorus 2`. -/
theorem relH₁_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus 2) : relH₁ δ hl hl1 p = p := by
  refine fibreContraction_apply_of_notMem_solidTorus c₁ (ℓ₁ δ l) (by norm_num) hl (le_ℓ₁ hl1) (ℓ₁_le_one hl1)
    (continuous_ℓ₁ δ l) (by rw [norm_c₁]; norm_num) (fun q hq => ℓ₁_of_one_le ?_) hp
  unfold uNorm
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ Rc_pos, one_mul]
  unfold Rc
  have := abs_sub_abs_le_abs_sub q.2 (1 / 2 : ℝ)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  linarith

theorem relH₁_mem_solidTorus {r : ℝ} (hr : 7 / 4 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relH₁ δ hl hl1 p ∈ solidTorus r :=
  fibreContraction_mem_solidTorus c₁ (ℓ₁ δ l) (by norm_num) hl (le_ℓ₁ hl1) (ℓ₁_le_one hl1) (continuous_ℓ₁ δ l)
    (by rw [norm_c₁]; linarith) hp

theorem norm_sub_relH₁_le (p : Ambient) : ‖(relH₁ δ hl hl1 p).2.2 - c₁‖ ≤ ‖p.2.2 - c₁‖ :=
  norm_sub_fibreContraction_le c₁ (ℓ₁ δ l) (by norm_num) hl (le_ℓ₁ hl1) (ℓ₁_le_one hl1) (continuous_ℓ₁ δ l) p

include hδ in
/-- On the moved loop away from the plane the fibre distance to `c₁` is multiplied by `l`. -/
theorem norm_sub_relH₁_of_mem {p : Ambient} (h1 : δ ≤ uNorm (p.1, p.2.1)) (h2 : uNorm (p.1, p.2.1) ≤ 126 / 127)
    (hw : ‖p.2.2 - c₁‖ ≤ 3 / 4) : ‖(relH₁ δ hl hl1 p).2.2 - c₁‖ = l * ‖p.2.2 - c₁‖ := by
  unfold relH₁
  rw [norm_sub_fibreContraction_of_le_half _ _ _ _ _ _ _
    (by unfold fibreNorm; rw [div_le_iff₀ (by norm_num)]; linarith), ℓ₁_of_mem hδ h1 h2]

variable {l' : ℝ} (hl' : 0 < l') (hl'1 : l' ≤ 1)

/-- The circle contraction towards `(θ₀, 1/2)` with factor `ℓ₂ l'`. -/
def relH₂ : Ambient ≃ₜ Ambient :=
  circleContraction θ₀ (1 / 2) (ℓ₂ l') R₁_pos R₁_lt_pi Rc_pos (continuous_ℓ₂ l') hl' (le_ℓ₂ hl'1) (ℓ₂_le_one hl'1)

theorem relH₂_apply_of_mem_dPlane {p : Ambient} (hp : p ∈ dPlane) : relH₂ hl' hl'1 p = p :=
  circleContraction_apply_of_mem_plane θ₀ (1 / 2) (ℓ₂ l') R₁_pos R₁_lt_pi Rc_pos (continuous_ℓ₂ l') hl'
    (le_ℓ₂ hl'1) (ℓ₂_le_one hl'1) hp.1 hp.2

theorem relH₂_snd_snd (p : Ambient) : (relH₂ hl' hl'1 p).2.2 = p.2.2 := rfl

theorem relH₂_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus 2) : relH₂ hl' hl'1 p = p := by
  refine circleContraction_apply_of_notMem_solidTorus θ₀ (1 / 2) (ℓ₂ l') R₁_pos R₁_lt_pi Rc_pos (continuous_ℓ₂ l')
    hl' (le_ℓ₂ hl'1) (ℓ₂_le_one hl'1) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num [Rc])
    (fun w hw => ℓ₂_of_ge ?_) hp
  have := norm_sub_norm_le w c₁
  rw [norm_c₁] at this
  linarith

theorem relH₂_mem_solidTorus {r : ℝ} (hr : 1 / 2 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relH₂ hl' hl'1 p ∈ solidTorus r :=
  circleContraction_mem_solidTorus θ₀ (1 / 2) (ℓ₂ l') R₁_pos R₁_lt_pi Rc_pos (continuous_ℓ₂ l') hl' (le_ℓ₂ hl'1)
    (ℓ₂_le_one hl'1) (by rw [abs_of_pos (by norm_num)]; exact hr) hp

theorem uNorm_relH₂ (p : Ambient) :
    uNorm ((relH₂ hl' hl'1 p).1, (relH₂ hl' hl'1 p).2.1) = profile (ℓ₂ l' p.2.2) (uNorm (p.1, p.2.1)) :=
  cNorm_circleContraction θ₀ (1 / 2) (ℓ₂ l') R₁_pos R₁_lt_pi Rc_pos (continuous_ℓ₂ l') hl' (le_ℓ₂ hl'1)
    (ℓ₂_le_one hl'1) p

/-- The iterated circle contraction. -/
def relH₂Iter (m : ℕ) : Ambient ≃ₜ Ambient :=
  Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans (relH₂ hl' hl'1)) m

theorem relH₂Iter_succ_apply (m : ℕ) (p : Ambient) :
    relH₂Iter hl' hl'1 (m + 1) p = relH₂ hl' hl'1 (relH₂Iter hl' hl'1 m p) := rfl

theorem relH₂Iter_snd_snd (m : ℕ) (p : Ambient) : (relH₂Iter hl' hl'1 m p).2.2 = p.2.2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relH₂Iter_succ_apply, relH₂_snd_snd, ih]

theorem uNorm_relH₂Iter (m : ℕ) (p : Ambient) :
    uNorm ((relH₂Iter hl' hl'1 m p).1, (relH₂Iter hl' hl'1 m p).2.1) =
      (profile (ℓ₂ l' p.2.2))^[m] (uNorm (p.1, p.2.1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relH₂Iter_succ_apply, uNorm_relH₂, relH₂Iter_snd_snd, ih, Function.iterate_succ_apply']

theorem relH₂Iter_apply_of_mem_dPlane (m : ℕ) {p : Ambient} (hp : p ∈ dPlane) : relH₂Iter hl' hl'1 m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relH₂Iter_succ_apply, ih, relH₂_apply_of_mem_dPlane hl' hl'1 hp]

theorem relH₂Iter_apply_of_notMem (m : ℕ) {p : Ambient} (hp : p ∉ solidTorus 2) : relH₂Iter hl' hl'1 m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [relH₂Iter_succ_apply, ih, relH₂_apply_of_notMem hl' hl'1 hp]

theorem relH₂Iter_mem_solidTorus (m : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    relH₂Iter hl' hl'1 m p ∈ solidTorus r := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [relH₂Iter_succ_apply]; exact relH₂_mem_solidTorus hl' hl'1 hr ih

end Contractions

/-- Iterating the profile from the half-box multiplies by the factor each time. -/
theorem iterate_profile_le_pow {l r : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (j : ℕ) :
    (profile l)^[j] r ≤ l ^ j * r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hj0 : 0 ≤ (profile l)^[j] r := iterate_profile_nonneg hl hr0 j
    have hjh : (profile l)^[j] r ≤ 1 / 2 :=
      ((iterate_profile_antitone hl hl1 hr0 (Nat.zero_le j)).trans_eq rfl).trans hr
    rw [profile_of_le_half hjh]
    calc l * (profile l)^[j] r ≤ l * (l ^ j * r) := mul_le_mul_of_nonneg_left ih hl
      _ = l ^ (j + 1) * r := by ring

/-! ### The main theorem -/

/-- **Relative unclasping on the model (Lemma 8.1's shrinking move).** For every `s > 0` there are a
homeomorphism `g` of the model and a radius `r₀ > 0` such that `g` fixes the transverse plane `dPlane` pointwise,
is the identity outside `solidTorus 2`, preserves every `solidTorus r` with `r ≥ 2`, and carries the closed
`r₀`-tube around the standard clasped loop into the open ball of radius `s` around `z₀ ∈ dPlane`. -/
theorem exists_unclasp_rel {s : ℝ} (hs : 0 < s) :
    ∃ (g : Ambient ≃ₜ Ambient) (r₀ : ℝ), 0 < r₀ ∧ (∀ p ∈ dPlane, g p = p) ∧
      (∀ p, p ∉ solidTorus 2 → g p = p) ∧ (∀ r, 2 ≤ r → ∀ p ∈ solidTorus r, g p ∈ solidTorus r) ∧
      ∀ p ∈ whiteheadTube r₀, dist (g p) z₀ < s := by
  have hπ := Real.pi_pos
  -- the compactness bound with `η = s/4`
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := exists_delta (by positivity : 0 < s / 4)
  set δ := min δ₀ (126 / 127) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ127 : δ ≤ 126 / 127 := min_le_right _ _
  -- the fibre factor
  set l : ℝ := min (1 / 2) (s / 3) with hldef
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hls : l * (3 / 4) ≤ s / 4 := by
    calc l * (3 / 4) ≤ (s / 3) * (3 / 4) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = s / 4 := by ring
  -- the circle factor `1/2` and the number of iterations
  have hl' : (0 : ℝ) < 1 / 2 := by norm_num
  have hl'1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨m, hm⟩ := exists_iterate_profile_le_half hl' (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (126 / 127 : ℝ) < 1)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < s / 16) (by norm_num : (1 / 2 : ℝ) < 1)
  -- the move
  set g : Ambient ≃ₜ Ambient :=
    ((unclaspTwist.trans unclaspShear).trans (relH₁ δ hl hl1)).trans (relH₂Iter hl' hl'1 (j + m)) with hg
  have hg_apply : ∀ p, g p = relH₂Iter hl' hl'1 (j + m) (relH₁ δ hl hl1 (unclaspShear (unclaspTwist p))) :=
    fun p => rfl
  -- every point of the moved loop lands in the closed ball of radius `s/4`
  have hloop : ∀ p ∈ whiteheadLoop, dist (g p) z₀ ≤ s / 4 := by
    intro p hp
    set q := unclaspShear (unclaspTwist p) with hq
    have hqK : q ∈ movedLoop := ⟨p, hp, rfl⟩
    have hgood : Good q := whiteheadLoop_good hp
    have hu : uNorm (q.1, q.2.1) ≤ 126 / 127 := uNorm_le_of_good hgood
    have hw : ‖q.2.2 - c₁‖ ≤ 3 / 4 := norm_sub_c₁_le_of_good hgood
    -- after the fibre contraction
    set q₁ := relH₁ δ hl hl1 q with hq₁
    have hq₁w : ‖q₁.2.2 - c₁‖ ≤ s / 4 := by
      by_cases hδq : δ ≤ uNorm (q.1, q.2.1)
      · rw [hq₁, norm_sub_relH₁_of_mem δ hδ hl hl1 hδq hu hw]
        calc l * ‖q.2.2 - c₁‖ ≤ l * (3 / 4) := mul_le_mul_of_nonneg_left hw hl.le
          _ ≤ s / 4 := hls
      · push Not at hδq
        exact (norm_sub_relH₁_le δ hl hl1 q).trans (hδ₀K q hqK (hδq.trans_le (min_le_left _ _)))
    have hq₁u : uNorm (q₁.1, q₁.2.1) = uNorm (q.1, q.2.1) := by rw [hq₁, relH₁_fst, relH₁_snd_fst]
    have hℓ₂ : ℓ₂ (1 / 2) q₁.2.2 = 1 / 2 :=
      ℓ₂_of_le ((norm_sub_relH₁_le δ hl hl1 q).trans (hw.trans (by norm_num)))
    -- after the iterated circle contraction
    set q₂ := relH₂Iter hl' hl'1 (j + m) q₁ with hq₂
    have hq₂w : q₂.2.2 = q₁.2.2 := relH₂Iter_snd_snd hl' hl'1 _ q₁
    have hq₂u : uNorm (q₂.1, q₂.2.1) ≤ (1 / 2) ^ j * (1 / 2) := by
      rw [hq₂, uNorm_relH₂Iter, hℓ₂, hq₁u, Function.iterate_add_apply]
      have hhalf : (profile (1 / 2))^[m] (uNorm (q.1, q.2.1)) ≤ 1 / 2 := hm _ (uNorm_nonneg _) hu
      have h0 : 0 ≤ (profile (1 / 2))^[m] (uNorm (q.1, q.2.1)) := iterate_profile_nonneg hl'.le (uNorm_nonneg _) m
      calc (profile (1 / 2))^[j] ((profile (1 / 2))^[m] (uNorm (q.1, q.2.1)))
          ≤ (1 / 2) ^ j * (profile (1 / 2))^[m] (uNorm (q.1, q.2.1)) :=
            iterate_profile_le_pow hl'.le hl'1 h0 hhalf j
        _ ≤ (1 / 2) ^ j * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    have hsmall : 4 * ((1 / 2 : ℝ) ^ j * (1 / 2)) ≤ s / 4 := by
      calc 4 * ((1 / 2 : ℝ) ^ j * (1 / 2)) = 2 * (1 / 2) ^ j := by ring
        _ ≤ s / 4 := by linarith
    -- the distance to `z₀`
    have hθ : ‖q₂.1 - θ₀‖ ≤ s / 4 := by
      have h := norm_sub_le_cNorm θ₀ (1 / 2) R₁_pos (R₂ := Rc) q₂
      rw [cNorm_eq_uNorm] at h
      have hR : R₁ ≤ 4 := by unfold R₁; linarith [Real.pi_le_four]
      calc ‖q₂.1 - θ₀‖ ≤ R₁ * uNorm (q₂.1, q₂.2.1) := h
        _ ≤ 4 * ((1 / 2) ^ j * (1 / 2)) := mul_le_mul hR hq₂u (uNorm_nonneg _) (by norm_num)
        _ ≤ s / 4 := hsmall
    have hy : |q₂.2.1 - 1 / 2| ≤ s / 4 := by
      have h := abs_sub_le_cNorm θ₀ (1 / 2) Rc_pos (R₁ := R₁) q₂
      rw [cNorm_eq_uNorm] at h
      calc |q₂.2.1 - 1 / 2| ≤ Rc * uNorm (q₂.1, q₂.2.1) := h
        _ ≤ 4 * ((1 / 2) ^ j * (1 / 2)) := mul_le_mul (by norm_num [Rc]) hq₂u (uNorm_nonneg _) (by norm_num)
        _ ≤ s / 4 := hsmall
    have hw₂ : ‖q₂.2.2 - c₁‖ ≤ s / 4 := by rw [hq₂w]; exact hq₁w
    rw [hg_apply]
    show dist q₂ z₀ ≤ s / 4
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, Real.dist_eq, dist_eq_norm, z₀_fst, z₀_snd_fst, z₀_snd_snd]
    exact max_le hθ (max_le hy hw₂)
  -- the tube
  have hopen : IsOpen (g ⁻¹' ball z₀ s) := isOpen_ball.preimage g.continuous
  have hsub : whiteheadLoop ⊆ g ⁻¹' ball z₀ s := fun p hp => by
    show dist (g p) z₀ < s
    linarith [hloop p hp]
  obtain ⟨r₀, hr₀, hr₀sub⟩ := isCompact_whiteheadLoop.exists_cthickening_subset_open hopen hsub
  refine ⟨g, r₀, hr₀, ?_, ?_, ?_, fun p hp => ?_⟩
  · intro p hp
    rw [hg_apply, unclaspTwist_apply_of_mem_dPlane hp, unclaspShear_apply_of_mem_dPlane hp,
      relH₁_apply_of_mem_dPlane δ hδ hl hl1 hp, relH₂Iter_apply_of_mem_dPlane hl' hl'1 _ hp]
  · intro p hp
    have hp' : p ∉ solidTorus (7 / 8) := fun h => hp (show ‖p.2‖ ≤ 2 from le_trans (show ‖p.2‖ ≤ 7 / 8 from h) (by norm_num))
    rw [hg_apply, twistShear_apply_of_notMem hp', relH₁_apply_of_notMem δ hl hl1 hp,
      relH₂Iter_apply_of_notMem hl' hl'1 _ hp]
  · intro r hr p hp
    rw [hg_apply]
    exact relH₂Iter_mem_solidTorus hl' hl'1 _ (by linarith)
      (relH₁_mem_solidTorus δ hl hl1 (by linarith) (twistShear_mem_solidTorus_iff.2 hp))
  · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    exact hr₀sub (closedBall_subset_cthickening hx r₀ hpx)

end Poincare4D.BingShrinking.Whitehead

end
