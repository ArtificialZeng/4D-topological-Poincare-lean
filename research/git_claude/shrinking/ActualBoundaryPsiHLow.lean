import ActualBoundaryPsiLambdaN
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutDisk

/-!
# E2.7n: the negative-sign Hopf region below height `ρ` (the library region, the crosscut and the two cells)

Same task (CL-ACTUAL-BOUNDARY-PSI). For `s = true` the strip bends inside the Hopf annulus, so below height `ρ` the kept
Hopf region is not a product. We use the library's own planar model of the whole local kept piece.
* `planeMap` sends the local kept piece to `(σ, arg (e^{i(π - sectionAngle σ)} c))`.
* `GeneratorLocalCutDisk`: its image is a closed Jordan region, bounded by the two seams and the two ports.

This file proves:
* `range_pm`: the image of the local kept piece is `closure (inside J₀)`.
* `pm_re`: the first coordinate of `planeMap` is the Hopf height.
* `pm_top`: at height `ρ` a kept point of meridian angle `kHinv X` goes to `rep (ρ, kHinv X - 3π/2)`.
  * There the library section angle is `π/2`, by `sectionAngle_upper`.
  * So the kept part at height `ρ` is the horizontal segment `Pρ` (`kept_level_rho`).
* `cutJ0`: each seam crosses height `ρ` exactly once, at the local time `tρ = 2 ℓ_H(ρ)`. This cuts `J₀` into two arcs:
  * `Aup`, at heights `≥ ρ`, through the port at `+gap`;
  * `Alow`, at heights `≤ ρ`, through the port at `-gap`.
* `hPC_low`: the crosscut `Pc`, the segment `Pρ`, lies inside `J₀` except for its two ends.
* `cells_rho`: the closed region is the union of the two closed cells of `Aup ∪ Pc` and `Alow ∪ Pc`. They meet in `Pc`.
* `closure_inside_re_le/ge`: a Jordan curve in a closed half-plane has its closed cell in that half-plane.
* `D_low_eq`, `D_up_eq`: the two cells are exactly the kept local points at heights `≤ ρ` and `≥ ρ`.

Not claimed: the cell map of the lower cell, `HRegion true`, `Λ_n` for `s = true`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorLocalCutBoundary GeneratorLocalCutDisk
open Poincare4D.BoundaryPeriodicLocal

local notation "rp" => GeneratorOutsideCutQuad.repr

/-! ### The library local kept region of the negative sign -/

/-- The library boundary curve of the local kept piece (negative sign, radius `ρ`). -/
def J0 : Set Schoenflies.Plane := boundaryCurveSet true (rho_pos true) (rho_protected true) (rho_le_ribbon true)

/-- The library planar model of the local kept piece. -/
def pm : C(LocalKept true (rho_protected true), Schoenflies.Plane) := planeMap true (rho_pos true) (rho_protected true)

theorem jc_J0 : Schoenflies.IsJordanCurve J0 :=
  isJordanCurve_boundaryCurveSet true (rho_pos true) (rho_protected true) (rho_le_ribbon true)

/-- **The local kept piece is the closed Jordan region of its boundary curve.** -/
theorem range_pm : range pm = closure (Schoenflies.inside J0) := by
  have hb := planeStraightening_closedBall true (rho_pos true) (rho_protected true) (rho_le_ribbon true)
  have hs := planeStraightening_sphere true (rho_pos true) (rho_protected true) (rho_le_ribbon true)
  have hc := PlanarJordan.image_closedBall_eq_closure_inside_image_sphere
    (planeStraightening true (rho_pos true) (rho_protected true) (rho_le_ribbon true)) 0 (r := 1) one_pos
  rw [hs, hb] at hc
  exact hc

theorem pm_apply (p : LocalKept true (rho_protected true)) :
    pm p = rp ⟨(p.val.1 : ℝ), Complex.arg (rotatedPhase true (rho true) p.val : ℂ)⟩ := by
  show GeneratorLocalCutBoundary.planeCoordinates _ = _
  unfold GeneratorLocalCutBoundary.planeCoordinates
  rfl

theorem pm_re (p : LocalKept true (rho_protected true)) : (GeneratorOutsideCutQuad.repr.symm (pm p)).re = p.val.1 := by
  rw [pm_apply, GeneratorOutsideCutQuad.repr.symm_apply_apply]

theorem pm_injective : Function.Injective pm := (isClosedEmbedding_planeMap true (rho_pos true) (rho_protected true)).injective

/-! ### The kept points at height `ρ` -/

theorem rho_mem_gap : rho true ∈ Icc (-gap) gap := by
  have := rho_pos true; have := rhoTwo_lt_gap true
  constructor <;> (unfold rhoTwo at *; linarith)

/-- The kept annulus point of height `ρ` and meridian angle `α`. -/
def topPt (α : ℝ) : Annulus := (⟨rho true, rho_mem_gap⟩, Circle.exp α)

theorem topPt_kept {X : ℝ} (hX : X ∈ Icc (-1 / 4 : ℝ) (1 / 4)) : topPt (kHinv true X) ∈ LocalKept true (rho_protected true) := by
  have h := (annulus_kept_iff true (topPt (kHinv true X)) (fun _ => le_rfl)).mpr (kept_angle_not_strip true hX)
  rw [mem_keptPage_iff] at h
  exact h

theorem sectionAngle_rho : sectionAngle true (rho true) (rho true) = Real.pi / 2 :=
  sectionAngle_upper (rho_pos true) (by linarith [rho_pos true])

theorem arg_exp_of_mem {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) : Complex.arg (Circle.exp θ : ℂ) = θ := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self _ |>.mpr ⟨by linarith, by linarith⟩]

/-- **At height `ρ` the kept point of angle `kHinv X` is `rep (ρ, kHinv X - 3π/2)`.** -/
theorem pm_top {X : ℝ} (hX : X ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    pm ⟨topPt (kHinv true X), topPt_kept hX⟩ = rp ⟨rho true, kHinv true X - 3 * Real.pi / 2⟩ := by
  rw [pm_apply]
  congr 2
  show Complex.arg ((Circle.exp (Real.pi - sectionAngle true (rho true) (rho true)) * Circle.exp (kHinv true X) : Circle) : ℂ) = _
  rw [sectionAngle_rho, ← Circle.exp_add]
  have hk := kHinv_mem true hX
  have hr := rho_pos true
  have hrpi := rho_lt_pi_chart true
  rw [show Real.pi - Real.pi / 2 + kHinv true X = (kHinv true X - 3 * Real.pi / 2) + 2 * Real.pi by ring,
    Circle.exp_add_two_pi]
  exact arg_exp_of_mem (by linarith [hk.1]) (by linarith [hk.2])

/-- **A kept local point at height `ρ` lies on the segment `Pρ`.** -/
theorem kept_level_rho (p : LocalKept true (rho_protected true)) (hp : (p.val.1 : ℝ) = rho true) :
    ∃ X ∈ Icc (-1 / 4 : ℝ) (1 / 4), pm p = rp ⟨rho true, kHinv true X - 3 * Real.pi / 2⟩ := by
  have hkept : annulusPage true p.val ∈ keptPage true := by rw [mem_keptPage_iff]; exact p.2
  have hk' := (annulus_kept_iff true p.val (fun _ => le_of_eq hp.symm)).mp hkept
  obtain ⟨α, hα, hαe⟩ := exists_kept_angle true p.val.2 hk'
  obtain ⟨X, hX, hXe⟩ := kHinv_surj true hα
  refine ⟨X, hX, ?_⟩
  have hp' : p = ⟨topPt (kHinv true X), topPt_kept hX⟩ := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hp) ?_
    show p.val.2 = Circle.exp (kHinv true X)
    rw [hXe, hαe]
  rw [hp', pm_top hX]

/-! ### Plane-valued curves on `[0, 1]` -/

/-- A plane-valued curve on the unit interval, read on `ℝ`. -/
def liftE (c : C(unitInterval, Schoenflies.Plane)) : ℝ → Schoenflies.Plane := fun t => c (Set.projIcc 0 1 zero_le_one t)

theorem liftE_apply (c : C(unitInterval, Schoenflies.Plane)) {t : ℝ} (ht : t ∈ unitInterval) :
    liftE c t = c ⟨t, ht⟩ := by
  unfold liftE; rw [Set.projIcc_of_mem _ ht]

theorem continuous_liftE (c : C(unitInterval, Schoenflies.Plane)) : Continuous (liftE c) :=
  c.continuous.comp continuous_projIcc

/-- The sub-curve on `[a, b]`, reparametrized by `[0, 1]`. -/
def subE (c : C(unitInterval, Schoenflies.Plane)) (a b : ℝ) : ℝ → Schoenflies.Plane := fun u => liftE c (a + u * (b - a))

theorem sub_mem {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hu : u ∈ unitInterval) :
    a + u * (b - a) ∈ unitInterval := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem pa_subE {c : C(unitInterval, Schoenflies.Plane)} (hc : Function.Injective c) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : OutsideCells.PA (subE c a b) := by
  refine ⟨((continuous_liftE c).comp (by fun_prop)).continuousOn, ?_⟩
  intro u hu v hv he
  unfold subE at he
  rw [liftE_apply c (sub_mem ha hab.le hb hu), liftE_apply c (sub_mem ha hab.le hb hv)] at he
  have := congrArg Subtype.val (hc he)
  simp only at this
  have hne : b - a ≠ 0 := by linarith
  have : (u - v) * (b - a) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hne

theorem subE_zero (c : C(unitInterval, Schoenflies.Plane)) (a b : ℝ) : subE c a b 0 = liftE c a := by
  unfold subE; simp

theorem subE_one (c : C(unitInterval, Schoenflies.Plane)) (a b : ℝ) : subE c a b 1 = liftE c b := by
  unfold subE; simp

theorem mem_image_subE {c : C(unitInterval, Schoenflies.Plane)} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {z : Schoenflies.Plane} :
    z ∈ subE c a b '' unitInterval ↔ ∃ t : unitInterval, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b ∧ c t = z := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨_, sub_mem ha hab.le hb hu⟩, by simp only; nlinarith [hu.1], by simp only; nlinarith [hu.2], ?_⟩
    unfold subE; rw [liftE_apply c (sub_mem ha hab.le hb hu)]
  · rintro ⟨t, h1, h2, rfl⟩
    have hd : 0 < b - a := by linarith
    refine ⟨((t : ℝ) - a) / (b - a), ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
    unfold subE
    rw [show a + ((t : ℝ) - a) / (b - a) * (b - a) = t by field_simp; ring, liftE_apply c t.2]

theorem pa_liftE {c : C(unitInterval, Schoenflies.Plane)} (hc : Function.Injective c) : OutsideCells.PA (liftE c) :=
  ⟨(continuous_liftE c).continuousOn, fun u hu v hv he => by
    rw [liftE_apply c hu, liftE_apply c hv] at he; exact congrArg Subtype.val (hc he)⟩

theorem image_liftE (c : C(unitInterval, Schoenflies.Plane)) : liftE c '' unitInterval = range c := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (liftE_apply c ht).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, liftE_apply c t.2⟩

/-! ### The seams, the ports and their heights -/

/-- The kept seam `x = +ρ` (`b = true`) or `x = -ρ` (`b = false`) in the library plane. -/
def seamE (b : Bool) : C(unitInterval, Schoenflies.Plane) := seamCurve true (rho_pos true) (rho_protected true) b
/-- The library port long arc in the library plane. -/
def portE (b : Bool) : C(unitInterval, Schoenflies.Plane) :=
  portCurve true (rho_pos true) (rho_protected true) (rho_le_ribbon true) b

theorem seamE_injective (b : Bool) : Function.Injective (seamE b) :=
  (isClosedEmbedding_planeMap true (rho_pos true) (rho_protected true)).injective.comp
    (isClosedEmbedding_localSeam true (rho_pos true) (rho_protected true) b).injective

theorem portE_injective (b : Bool) : Function.Injective (portE b) :=
  (isClosedEmbedding_planeMap true (rho_pos true) (rho_protected true)).injective.comp
    (fun _ _ h => (isClosedEmbedding_portLong true (rho_pos true) (rho_protected true) b).injective (congrArg Subtype.val h))

/-- The local time of the kept seams at height `ρ`. -/
def tRho : ℝ := 2 * ellH true (rho true)

theorem sigA_tRho : sigA true tRho = rho true := sigA_two_ellH true (rho true)

theorem tRho_pos : 0 < tRho := by
  have := rhoTwo_lt_gap true; have := rho_pos true; have := gap_pos; have := Real.pi_pos
  unfold tRho ellH; simp only [↓reduceIte]
  apply mul_pos (by norm_num); apply div_pos (by unfold rhoTwo at *; linarith); positivity

theorem tRho_lt_one : tRho < 1 := by
  have := rhoTwo_lt_gap true; have := rho_pos true; have := gap_pos; have := Real.pi_pos
  unfold tRho ellH; simp only [↓reduceIte]
  rw [show 2 * ((gap - rho true) / (2 * (Real.pi + 2 * gap))) = (gap - rho true) / (Real.pi + 2 * gap) by
    field_simp]
  rw [div_lt_one (by positivity)]; linarith

theorem tRho_mem : tRho ∈ unitInterval := ⟨tRho_pos.le, tRho_lt_one.le⟩

theorem sigA_true_lt {t t' : ℝ} (h : t < t') : sigA true t' < sigA true t := by
  have := gap_pos; have := Real.pi_pos
  unfold sigA; simp only [↓reduceIte]; nlinarith

/-- The height of a kept seam point. -/
theorem seam_height (b : Bool) (t : unitInterval) :
    (GeneratorOutsideCutQuad.repr.symm (seamE b t)).re =
      ((localStrip true (rho_protected true) (t, ⟨if b then rho true else -rho true, by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; cases b <;> simp [abs_of_pos (rho_pos true)]⟩)).1 : ℝ) := by
  show (GeneratorOutsideCutQuad.repr.symm (pm (localSeam true (rho_pos true) (rho_protected true) b t))).re = _
  rw [pm_re]; rfl

theorem seam_height_of_le (b : Bool) {t : unitInterval} (ht : (t : ℝ) ≤ tRho) :
    (GeneratorOutsideCutQuad.repr.symm (seamE b t)).re = sigA true t := by
  rw [seam_height]
  refine (localStrip_coords true t _ (fun _ => ?_)).1
  have h1 : sigA true tRho ≤ sigA true t := by
    rcases eq_or_lt_of_le ht with h | h
    · rw [h]
    · exact (sigA_true_lt h).le
  rw [sigA_tRho] at h1
  have := rho_pos true
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem seam_height_le (b : Bool) {t : unitInterval} (ht : tRho ≤ (t : ℝ)) :
    (GeneratorOutsideCutQuad.repr.symm (seamE b t)).re ≤ rho true := by
  rw [seam_height]
  have h := localStrip_sigma_true t ⟨if b then rho true else -rho true, by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; cases b <;> simp [abs_of_pos (rho_pos true)]⟩
  have h1 : sigA true t ≤ sigA true tRho := by
    rcases eq_or_lt_of_le ht with h' | h'
    · rw [h']
    · exact (sigA_true_lt h').le
  rw [sigA_tRho] at h1
  have := rho_pos true
  refine h.trans (max_le h1 ?_)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem seam_height_eq_iff (b : Bool) (t : unitInterval) :
    (GeneratorOutsideCutQuad.repr.symm (seamE b t)).re = rho true ↔ (t : ℝ) = tRho := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [seam_height_of_le b hlt.le] at h
      have := sigA_true_lt hlt; rw [sigA_tRho] at this; linarith
    · rw [seam_height] at h
      have hb := localStrip_sigma_true t ⟨if b then rho true else -rho true, by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; cases b <;> simp [abs_of_pos (rho_pos true)]⟩
      have h1 := sigA_true_lt hgt; rw [sigA_tRho] at h1
      have := rho_pos true
      rw [h] at hb
      have h2 : max (sigA true t) ((if b then rho true else -rho true) / 2) < rho true :=
        max_lt h1 (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith)
      linarith
  · intro h
    rw [seam_height_of_le b h.le, h, sigA_tRho]

theorem port_height (b : Bool) (t : unitInterval) :
    (GeneratorOutsideCutQuad.repr.symm (portE b t)).re = if b then -gap else gap := by
  show (GeneratorOutsideCutQuad.repr.symm (pm (localPortLong true (rho_pos true) (rho_protected true)
    (rho_le_ribbon true) b t))).re = _
  rw [pm_re]; rfl

/-! ### The cut of the library boundary curve at height `ρ` -/

open OutsideCells (PA rev rev_zero rev_one image_rev)

theorem endTime_false : GeneratorLocalCutBoundary.endTime false = 0 := rfl
theorem endTime_true : GeneratorLocalCutBoundary.endTime true = 1 := rfl

theorem portE_zero (b : Bool) : portE b 0 = seamE true (GeneratorLocalCutBoundary.endTime b) :=
  portCurve_zero true (rho_pos true) (rho_protected true) (rho_le_ribbon true) b
theorem portE_one (b : Bool) : portE b 1 = seamE false (GeneratorLocalCutBoundary.endTime b) :=
  portCurve_one true (rho_pos true) (rho_protected true) (rho_le_ribbon true) b

theorem seam_port_iff (sb b : Bool) (t u : unitInterval) :
    seamE sb t = portE b u ↔ t = GeneratorLocalCutBoundary.endTime b ∧ u = (if sb then 0 else 1) :=
  seamCurve_eq_portCurve_iff true (rho_pos true) (rho_protected true) (rho_le_ribbon true) sb b t u

theorem seams_ne (t u : unitInterval) : seamE false t ≠ seamE true u :=
  seamCurves_disjoint true (rho_pos true) (rho_protected true) t u

theorem ports_ne (t u : unitInterval) : portE false t ≠ portE true u :=
  portCurves_disjoint true (rho_pos true) (rho_protected true) (rho_le_ribbon true) t u

/-- The upper half of the library boundary curve, from `a = seam₊(tρ)` to `b = seam₋(tρ)`. -/
def Aup : ℝ → Schoenflies.Plane :=
  Schoenflies.concatenate (Schoenflies.concatenate (rev (subE (seamE true) 0 tRho)) (liftE (portE false)))
    (subE (seamE false) 0 tRho)
/-- The lower half of the library boundary curve, from `a` to `b`. -/
def Alow : ℝ → Schoenflies.Plane :=
  Schoenflies.concatenate (Schoenflies.concatenate (subE (seamE true) tRho 1) (liftE (portE true)))
    (rev (subE (seamE false) tRho 1))

/-- The two cut points. -/
def ptA : Schoenflies.Plane := seamE true ⟨tRho, tRho_mem⟩
def ptB : Schoenflies.Plane := seamE false ⟨tRho, tRho_mem⟩

theorem liftE_seam_tRho (b : Bool) : liftE (seamE b) tRho = seamE b ⟨tRho, tRho_mem⟩ := liftE_apply _ tRho_mem

theorem liftE_zero (c : C(unitInterval, Schoenflies.Plane)) : liftE c 0 = c 0 := liftE_apply c zero_mem
theorem liftE_one (c : C(unitInterval, Schoenflies.Plane)) : liftE c 1 = c 1 := liftE_apply c one_mem

theorem mem_subE_low {c : C(unitInterval, Schoenflies.Plane)} {z : Schoenflies.Plane} :
    z ∈ subE c 0 tRho '' unitInterval ↔ ∃ t : unitInterval, (t : ℝ) ≤ tRho ∧ c t = z := by
  rw [mem_image_subE le_rfl tRho_pos tRho_lt_one.le]
  constructor
  · rintro ⟨t, -, h2, h3⟩; exact ⟨t, h2, h3⟩
  · rintro ⟨t, h2, h3⟩; exact ⟨t, t.2.1, h2, h3⟩

theorem mem_subE_high {c : C(unitInterval, Schoenflies.Plane)} {z : Schoenflies.Plane} :
    z ∈ subE c tRho 1 '' unitInterval ↔ ∃ t : unitInterval, tRho ≤ (t : ℝ) ∧ c t = z := by
  rw [mem_image_subE tRho_pos.le tRho_lt_one le_rfl]
  constructor
  · rintro ⟨t, h1, -, h3⟩; exact ⟨t, h1, h3⟩
  · rintro ⟨t, h1, h3⟩; exact ⟨t, h1, t.2.2, h3⟩

theorem Aup_j1 : rev (subE (seamE true) 0 tRho) 1 = liftE (portE false) 0 := by
  rw [rev_one, subE_zero, liftE_zero, liftE_zero, portE_zero, endTime_false]
theorem Aup_j2 : Schoenflies.concatenate (rev (subE (seamE true) 0 tRho)) (liftE (portE false)) 1 =
    subE (seamE false) 0 tRho 0 := by
  rw [Schoenflies.concatenate_one, liftE_one, subE_zero, liftE_zero, portE_one, endTime_false]
theorem Alow_j1 : subE (seamE true) tRho 1 1 = liftE (portE true) 0 := by
  rw [subE_one, liftE_one, liftE_zero, portE_zero, endTime_true]
theorem Alow_j2 : Schoenflies.concatenate (subE (seamE true) tRho 1) (liftE (portE true)) 1 =
    rev (subE (seamE false) tRho 1) 0 := by
  rw [Schoenflies.concatenate_one, liftE_one, rev_zero, subE_one, liftE_one, portE_one, endTime_true]

theorem Aup_zero : Aup 0 = ptA := by
  rw [Aup, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, rev_zero, subE_one, liftE_seam_tRho]; rfl
theorem Aup_one : Aup 1 = ptB := by
  rw [Aup, Schoenflies.concatenate_one, subE_one, liftE_seam_tRho]; rfl
theorem Alow_zero : Alow 0 = ptA := by
  rw [Alow, Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, subE_zero, liftE_seam_tRho]; rfl
theorem Alow_one : Alow 1 = ptB := by
  rw [Alow, Schoenflies.concatenate_one, rev_one, subE_zero, liftE_seam_tRho]; rfl

theorem pa_Aup : PA Aup := by
  have h1 : PA (Schoenflies.concatenate (rev (subE (seamE true) 0 tRho)) (liftE (portE false))) := by
    refine (pa_subE (seamE_injective true) le_rfl tRho_pos tRho_lt_one.le).rev.cat (pa_liftE (portE_injective false))
      Aup_j1 ?_
    rw [image_rev, image_liftE]
    rintro z hz ⟨u, rfl⟩
    obtain ⟨t, -, ht⟩ := mem_subE_low.mp hz
    obtain ⟨h0, -⟩ := (seam_port_iff true false t u).mp ht
    rw [← ht, h0, endTime_false, rev_one, subE_zero, liftE_zero]
  refine h1.cat (pa_subE (seamE_injective false) le_rfl tRho_pos tRho_lt_one.le) Aup_j2 ?_
  rw [Schoenflies.image_concatenate Aup_j1, image_rev, image_liftE, Aup_j2, subE_zero, liftE_zero]
  rintro z (hz | ⟨u, rfl⟩) hz'
  · obtain ⟨t, -, rfl⟩ := mem_subE_low.mp hz
    obtain ⟨t', -, ht'⟩ := mem_subE_low.mp hz'
    exact (seams_ne t' t ht').elim
  · obtain ⟨t', -, ht'⟩ := mem_subE_low.mp hz'
    obtain ⟨h0, -⟩ := (seam_port_iff false false t' u).mp ht'
    rw [← ht', h0, endTime_false]

theorem pa_Alow : PA Alow := by
  have h1 : PA (Schoenflies.concatenate (subE (seamE true) tRho 1) (liftE (portE true))) := by
    refine (pa_subE (seamE_injective true) tRho_pos.le tRho_lt_one le_rfl).cat (pa_liftE (portE_injective true))
      Alow_j1 ?_
    rw [image_liftE]
    rintro z hz ⟨u, rfl⟩
    obtain ⟨t, -, ht⟩ := mem_subE_high.mp hz
    obtain ⟨h0, -⟩ := (seam_port_iff true true t u).mp ht
    rw [← ht, h0, endTime_true, subE_one, liftE_one]
  refine h1.cat (pa_subE (seamE_injective false) tRho_pos.le tRho_lt_one le_rfl).rev Alow_j2 ?_
  rw [Schoenflies.image_concatenate Alow_j1, image_rev, image_liftE, Alow_j2, rev_zero, subE_one, liftE_one]
  rintro z (hz | ⟨u, rfl⟩) hz'
  · obtain ⟨t, -, rfl⟩ := mem_subE_high.mp hz
    obtain ⟨t', -, ht'⟩ := mem_subE_high.mp hz'
    exact (seams_ne t' t ht').elim
  · obtain ⟨t', -, ht'⟩ := mem_subE_high.mp hz'
    obtain ⟨h0, -⟩ := (seam_port_iff false true t' u).mp ht'
    rw [← ht', h0, endTime_true]

theorem image_Aup : Aup '' unitInterval =
    subE (seamE true) 0 tRho '' unitInterval ∪ range (portE false) ∪ subE (seamE false) 0 tRho '' unitInterval := by
  rw [Aup, Schoenflies.image_concatenate Aup_j2, Schoenflies.image_concatenate Aup_j1, image_rev, image_liftE]

theorem image_Alow : Alow '' unitInterval =
    subE (seamE true) tRho 1 '' unitInterval ∪ range (portE true) ∪ subE (seamE false) tRho 1 '' unitInterval := by
  rw [Alow, Schoenflies.image_concatenate Alow_j2, Schoenflies.image_concatenate Alow_j1, image_rev, image_liftE]

theorem seam_cases (c : C(unitInterval, Schoenflies.Plane)) (t : unitInterval) :
    c t ∈ subE c 0 tRho '' unitInterval ∨ c t ∈ subE c tRho 1 '' unitInterval := by
  rcases le_total (t : ℝ) tRho with h | h
  · exact Or.inl (mem_subE_low.mpr ⟨t, h, rfl⟩)
  · exact Or.inr (mem_subE_high.mpr ⟨t, h, rfl⟩)

theorem J0_eq : J0 = Aup '' unitInterval ∪ Alow '' unitInterval := by
  rw [image_Aup, image_Alow]
  ext z; constructor
  · rintro (⟨t, rfl⟩ | ((⟨u, rfl⟩ | ⟨t, rfl⟩) | ⟨u, rfl⟩))
    · rcases seam_cases (seamE false) t with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr ⟨u, rfl⟩))
    · rcases seam_cases (seamE true) t with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr ⟨u, rfl⟩))
  · rintro (((h | h) | h) | ((h | h) | h))
    · obtain ⟨t, -, rfl⟩ := mem_subE_low.mp h; exact Or.inr (Or.inl (Or.inr ⟨t, rfl⟩))
    · exact Or.inr (Or.inl (Or.inl h))
    · obtain ⟨t, -, rfl⟩ := mem_subE_low.mp h; exact Or.inl ⟨t, rfl⟩
    · obtain ⟨t, -, rfl⟩ := mem_subE_high.mp h; exact Or.inr (Or.inl (Or.inr ⟨t, rfl⟩))
    · exact Or.inr (Or.inr h)
    · obtain ⟨t, -, rfl⟩ := mem_subE_high.mp h; exact Or.inl ⟨t, rfl⟩

theorem tRho_eq_of {t : unitInterval} (h1 : (t : ℝ) ≤ tRho) (h2 : tRho ≤ (t : ℝ)) : t = ⟨tRho, tRho_mem⟩ :=
  Subtype.ext (le_antisymm h1 h2)

theorem Aup_Alow {z : Schoenflies.Plane} (h1 : z ∈ Aup '' unitInterval) (h2 : z ∈ Alow '' unitInterval) :
    z = ptA ∨ z = ptB := by
  rw [image_Aup] at h1; rw [image_Alow] at h2
  have hr := tRho_pos; have hr1 := tRho_lt_one
  rcases h1 with ((h1 | ⟨u, rfl⟩) | h1) <;> rcases h2 with ((h2 | ⟨u', h2⟩) | h2)
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨t', ht', he⟩ := mem_subE_high.mp h2
    have := seamE_injective true he
    subst this
    exact Or.inl (by rw [tRho_eq_of ht ht']; rfl)
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨h0, -⟩ := (seam_port_iff true true t u').mp h2.symm
    rw [h0, endTime_true] at ht; norm_num at ht; linarith
  · obtain ⟨t, -, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨t', -, he⟩ := mem_subE_high.mp h2
    exact (seams_ne t' t he).elim
  · obtain ⟨t', ht', he⟩ := mem_subE_high.mp h2
    obtain ⟨h0, -⟩ := (seam_port_iff true false t' u).mp he
    rw [h0, endTime_false] at ht'; norm_num at ht'; linarith
  · exact (ports_ne u u' h2.symm).elim
  · obtain ⟨t', ht', he⟩ := mem_subE_high.mp h2
    obtain ⟨h0, -⟩ := (seam_port_iff false false t' u).mp he
    rw [h0, endTime_false] at ht'; norm_num at ht'; linarith
  · obtain ⟨t, -, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨t', -, he⟩ := mem_subE_high.mp h2
    exact (seams_ne t t' he.symm).elim
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨h0, -⟩ := (seam_port_iff false true t u').mp h2.symm
    rw [h0, endTime_true] at ht; norm_num at ht; linarith
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h1
    obtain ⟨t', ht', he⟩ := mem_subE_high.mp h2
    have := seamE_injective false he
    subst this
    exact Or.inr (by rw [tRho_eq_of ht ht']; rfl)

theorem cutJ0 : Schoenflies.IsCutPair J0 ptA ptB (Aup '' unitInterval) (Alow '' unitInterval) where
  fst := by rw [← Aup_zero, ← Aup_one]; exact ⟨Aup, pa_Aup.cont, pa_Aup.inj, rfl, rfl, rfl⟩
  snd := by rw [← Alow_zero, ← Alow_one]; exact ⟨Alow, pa_Alow.cont, pa_Alow.inj, rfl, rfl, rfl⟩
  union_eq := J0_eq.symm
  inter_eq := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      rcases Aup_Alow h1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, zero_mem, Aup_zero⟩, ⟨0, zero_mem, Alow_zero⟩⟩
      · exact ⟨⟨1, one_mem, Aup_one⟩, ⟨1, one_mem, Alow_one⟩⟩

/-! ### The crosscut at height `ρ` -/

/-- The crosscut at height `ρ`: the kept meridian arc, from `a` to `b`. -/
def Pc (u : ℝ) : Schoenflies.Plane := rp ⟨rho true, kHinv true (-1 / 4 + u / 2) - 3 * Real.pi / 2⟩

theorem Pc_mem {u : ℝ} (hu : u ∈ unitInterval) : -1 / 4 + u / 2 ∈ Icc (-1 / 4 : ℝ) (1 / 4) :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem Pc_eq_pm {u : ℝ} (hu : u ∈ unitInterval) :
    Pc u = pm ⟨topPt (kHinv true (-1 / 4 + u / 2)), topPt_kept (Pc_mem hu)⟩ := (pm_top (Pc_mem hu)).symm

theorem Pc_height (u : ℝ) : (GeneratorOutsideCutQuad.repr.symm (Pc u)).re = rho true := by
  unfold Pc; rw [GeneratorOutsideCutQuad.repr.symm_apply_apply]

theorem pa_Pc : PA Pc := by
  have hc : Continuous fun u : ℝ => (⟨rho true, kHinv true (-1 / 4 + u / 2) - 3 * Real.pi / 2⟩ : ℂ) := by
    have h2 : Continuous fun u : ℝ => kHinv true (-1 / 4 + u / 2) - 3 * Real.pi / 2 :=
      ((continuous_kHinv true).comp (continuous_const.add (continuous_id.div_const 2))).sub continuous_const
    have e : (fun u : ℝ => (⟨rho true, kHinv true (-1 / 4 + u / 2) - 3 * Real.pi / 2⟩ : ℂ)) =
        fun u => ((rho true : ℝ) : ℂ) + ((kHinv true (-1 / 4 + u / 2) - 3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      funext u; apply Complex.ext <;> simp
    rw [e]; exact continuous_const.add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  refine ⟨(GeneratorOutsideCutQuad.repr.continuous.comp hc).continuousOn, ?_⟩
  intro u hu v hv he
  have he' := congrArg Complex.im (OutsideCells.repr_inj he)
  simp only at he'
  have := (kHinv_strictMonoOn true).injOn (Pc_mem hu) (Pc_mem hv) (by linarith)
  linarith

theorem seam_at_tRho (b : Bool) :
    localStrip true (rho_protected true) (⟨tRho, tRho_mem⟩, ⟨if b then rho true else -rho true, by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; cases b <;> simp [abs_of_pos (rho_pos true)]⟩) =
      topPt (Real.pi / 2 + (if b then rho true else -rho true) / 2) := by
  have hc := localStrip_coords true ⟨tRho, tRho_mem⟩ ⟨if b then rho true else -rho true, by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; cases b <;> simp [abs_of_pos (rho_pos true)]⟩ (fun _ => by
    show _ ≤ sigA true tRho
    rw [sigA_tRho]; have := rho_pos true; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith)
  exact Prod.ext (Subtype.ext (hc.1.trans sigA_tRho)) hc.2

theorem Pc_zero : Pc 0 = ptA := by
  have h := seam_at_tRho true
  have hk : kHinv true (-1 / 4 + 0 / 2) = Real.pi / 2 + (if true then rho true else -rho true) / 2 := by
    rw [show (-1 / 4 + 0 / 2 : ℝ) = -1 / 4 by norm_num, kHinv_left]; rfl
  rw [Pc_eq_pm zero_mem]
  show _ = pm (localSeam true (rho_pos true) (rho_protected true) true ⟨tRho, tRho_mem⟩)
  congr 1
  apply Subtype.ext
  show topPt (kHinv true (-1 / 4 + 0 / 2)) = _
  rw [hk]; exact h.symm

theorem Pc_one : Pc 1 = ptB := by
  have h := seam_at_tRho false
  have hk : Circle.exp (kHinv true (-1 / 4 + 1 / 2)) =
      Circle.exp (Real.pi / 2 + (if false then rho true else -rho true) / 2) := by
    rw [show (-1 / 4 + 1 / 2 : ℝ) = 1 / 4 by norm_num, kHinv_right,
      show 5 * Real.pi / 2 - rho true / 2 = Real.pi / 2 + (if false then rho true else -rho true) / 2 + 2 * Real.pi by
        simp only [Bool.false_eq_true, ↓reduceIte]; ring, Circle.exp_add_two_pi]
  rw [Pc_eq_pm one_mem]
  show _ = pm (localSeam true (rho_pos true) (rho_protected true) false ⟨tRho, tRho_mem⟩)
  congr 1
  apply Subtype.ext
  show topPt (kHinv true (-1 / 4 + 1 / 2)) = _
  have e : topPt (kHinv true (-1 / 4 + 1 / 2)) =
      topPt (Real.pi / 2 + (if false then rho true else -rho true) / 2) := by
    unfold topPt; rw [hk]
  rw [e]; exact h.symm

theorem arc_Pc : Schoenflies.IsArcBetween (Pc '' unitInterval) ptA ptB := by
  rw [← Pc_zero, ← Pc_one]; exact ⟨Pc, pa_Pc.cont, pa_Pc.inj, rfl, rfl, rfl⟩

theorem gap_ne_rho : gap ≠ rho true := by
  have := rhoTwo_lt_gap true; have := rho_pos true; unfold rhoTwo at *; intro h; linarith

/-- **The crosscut condition.** -/
theorem hPC_low : Pc '' unitInterval \ {ptA, ptB} ⊆ Schoenflies.inside J0 := by
  rintro z ⟨⟨u, hu, rfl⟩, hne⟩
  have hin : Pc u ∈ closure (Schoenflies.inside J0) := by
    rw [← range_pm]; exact ⟨_, (Pc_eq_pm hu).symm⟩
  rw [OutsideCells.closure_inside_eq jc_J0] at hin
  rcases hin with h | h
  · exact h
  · exfalso
    unfold J0 boundaryCurveSet at h
    have hp := gap_pos
    rcases h with ⟨t, ht⟩ | ((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩)
    · have h1 : (GeneratorOutsideCutQuad.repr.symm (seamE false t)).re = rho true := by
        rw [show seamE false t = Pc u from ht, Pc_height]
      have := (seam_height_eq_iff false t).mp h1
      apply hne; right
      rw [← ht]; show seamE false t = seamE false ⟨tRho, tRho_mem⟩
      congr 1; exact Subtype.ext this
    · have h1 := port_height false t
      rw [show portE false t = Pc u from ht, Pc_height] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact gap_ne_rho h1.symm
    · have h1 : (GeneratorOutsideCutQuad.repr.symm (seamE true t)).re = rho true := by
        rw [show seamE true t = Pc u from ht, Pc_height]
      have := (seam_height_eq_iff true t).mp h1
      apply hne; left
      rw [← ht]; show seamE true t = seamE true ⟨tRho, tRho_mem⟩
      congr 1; exact Subtype.ext this
    · have h1 := port_height true t
      rw [show portE true t = Pc u from ht, Pc_height] at h1
      simp only [↓reduceIte] at h1
      have := rho_pos true
      linarith

/-- **The two cells of the library local kept region, cut at height `ρ`.** -/
theorem cells_rho :
    closure (Schoenflies.inside (Aup '' unitInterval ∪ Pc '' unitInterval)) ∪
        closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) = J0 ∪ Schoenflies.inside J0 ∧
      closure (Schoenflies.inside (Aup '' unitInterval ∪ Pc '' unitInterval)) ∩
        closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) = Pc '' unitInterval :=
  PlanarJordan.closed_crosscut_regions jc_J0 arc_Pc cutJ0 hPC_low

/-! ### Half-planes -/

theorem closure_inside_re_le {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsJordanCurve J) {c : ℝ}
    (hsub : ∀ z ∈ J, (GeneratorOutsideCutQuad.repr.symm z).re ≤ c) :
    ∀ z ∈ closure (Schoenflies.inside J), (GeneratorOutsideCutQuad.repr.symm z).re ≤ c := by
  rw [OutsideCells.closure_inside_eq hJ]
  rintro z (hz | hz)
  · by_contra hlt
    have hlt' := not_le.mp hlt
    set w := GeneratorOutsideCutQuad.repr.symm z with hw
    let ray : Set ℂ := {v | v.im = w.im ∧ w.re ≤ v.re}
    have hconv : Convex ℝ ray := by
      intro x hx y hy a b ha hb hab
      simp only [ray, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      refine ⟨by rw [hx.1, hy.1]; rw [← add_mul, hab, one_mul], ?_⟩
      have hx2 : _ := hx.2
      have hy2 : _ := hy.2
      have h1 := mul_le_mul_of_nonneg_left hx2 ha
      have h2 := mul_le_mul_of_nonneg_left hy2 hb
      have hab' : a * w.re + b * w.re = w.re := by rw [← add_mul, hab, one_mul]
      linarith
    have hsubR : rp '' ray ⊆ Jᶜ := by
      rintro _ ⟨v, ⟨-, hv⟩, rfl⟩ hJv
      have := hsub _ hJv
      rw [GeneratorOutsideCutQuad.repr.symm_apply_apply] at this
      linarith
    have hunb : ¬ Bornology.IsBounded (rp '' ray) := by
      apply OutsideCells.not_bounded_reprImage
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have hm : (⟨max R 0 + |w.re| + 1, w.im⟩ : ℂ) ∈ ray := ⟨rfl, by
        simp only; linarith [le_abs_self w.re, le_max_right R 0]⟩
      have := hR hm
      rw [mem_closedBall_zero_iff] at this
      have h2 := Complex.abs_re_le_norm (⟨max R 0 + |w.re| + 1, w.im⟩ : ℂ)
      simp only at h2
      rw [abs_of_pos (by linarith [abs_nonneg w.re, le_max_right R 0])] at h2
      linarith [abs_nonneg w.re, le_max_left R 0]
    have hout := OutsideCells.subset_outside_of_unbounded hJ
      (hconv.isPreconnected.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn) hsubR hunb
    have hzr : z ∈ rp '' ray := ⟨w, ⟨rfl, le_rfl⟩, by rw [hw, GeneratorOutsideCutQuad.repr.apply_symm_apply]⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hz (hout hzr)
  · exact hsub z hz

theorem closure_inside_re_ge {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsJordanCurve J) {c : ℝ}
    (hsub : ∀ z ∈ J, c ≤ (GeneratorOutsideCutQuad.repr.symm z).re) :
    ∀ z ∈ closure (Schoenflies.inside J), c ≤ (GeneratorOutsideCutQuad.repr.symm z).re := by
  rw [OutsideCells.closure_inside_eq hJ]
  rintro z (hz | hz)
  · by_contra hlt
    have hlt' := not_le.mp hlt
    set w := GeneratorOutsideCutQuad.repr.symm z with hw
    let ray : Set ℂ := {v | v.im = w.im ∧ v.re ≤ w.re}
    have hconv : Convex ℝ ray := by
      intro x hx y hy a b ha hb hab
      simp only [ray, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      refine ⟨by rw [hx.1, hy.1]; rw [← add_mul, hab, one_mul], ?_⟩
      have hx2 : _ := hx.2
      have hy2 : _ := hy.2
      have h1 := mul_le_mul_of_nonneg_left hx2 ha
      have h2 := mul_le_mul_of_nonneg_left hy2 hb
      have hab' : a * w.re + b * w.re = w.re := by rw [← add_mul, hab, one_mul]
      linarith
    have hsubR : rp '' ray ⊆ Jᶜ := by
      rintro _ ⟨v, ⟨-, hv⟩, rfl⟩ hJv
      have := hsub _ hJv
      rw [GeneratorOutsideCutQuad.repr.symm_apply_apply] at this
      linarith
    have hunb : ¬ Bornology.IsBounded (rp '' ray) := by
      apply OutsideCells.not_bounded_reprImage
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have hm : (⟨-(max R 0 + |w.re| + 1), w.im⟩ : ℂ) ∈ ray := ⟨rfl, by
        simp only; linarith [neg_abs_le w.re, le_max_right R 0]⟩
      have := hR hm
      rw [mem_closedBall_zero_iff] at this
      have h2 := Complex.abs_re_le_norm (⟨-(max R 0 + |w.re| + 1), w.im⟩ : ℂ)
      simp only at h2
      rw [abs_of_neg (by linarith [abs_nonneg w.re, le_max_right R 0])] at h2
      linarith [abs_nonneg w.re, le_max_left R 0]
    have hout := OutsideCells.subset_outside_of_unbounded hJ
      (hconv.isPreconnected.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn) hsubR hunb
    have hzr : z ∈ rp '' ray := ⟨w, ⟨rfl, le_rfl⟩, by rw [hw, GeneratorOutsideCutQuad.repr.apply_symm_apply]⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hz (hout hzr)
  · exact hsub z hz

/-! ### The two cells are the kept local parts above and below height `ρ` -/

theorem rho_le_gap : rho true ≤ gap := by
  have := rhoTwo_lt_gap true; have := rho_pos true; unfold rhoTwo at *; linarith

theorem jc_up : Schoenflies.IsJordanCurve (Aup '' unitInterval ∪ Pc '' unitInterval) :=
  PlanarJordan.isJordanCurve_cut_arc_union arc_Pc cutJ0 hPC_low

theorem jc_low : Schoenflies.IsJordanCurve (Alow '' unitInterval ∪ Pc '' unitInterval) :=
  PlanarJordan.isJordanCurve_cut_arc_union arc_Pc cutJ0.symm hPC_low

theorem up_height : ∀ z ∈ Aup '' unitInterval ∪ Pc '' unitInterval,
    rho true ≤ (GeneratorOutsideCutQuad.repr.symm z).re := by
  rw [image_Aup]
  rintro z (((h | ⟨u, rfl⟩) | h) | ⟨u, -, rfl⟩)
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h
    rw [seam_height_of_le true ht]
    rcases eq_or_lt_of_le ht with h' | h'
    · rw [h', sigA_tRho]
    · have := sigA_true_lt h'; rw [sigA_tRho] at this; linarith
  · rw [port_height]; simp only [Bool.false_eq_true, ↓reduceIte]; exact rho_le_gap
  · obtain ⟨t, ht, rfl⟩ := mem_subE_low.mp h
    rw [seam_height_of_le false ht]
    rcases eq_or_lt_of_le ht with h' | h'
    · rw [h', sigA_tRho]
    · have := sigA_true_lt h'; rw [sigA_tRho] at this; linarith
  · rw [Pc_height]

theorem low_height : ∀ z ∈ Alow '' unitInterval ∪ Pc '' unitInterval,
    (GeneratorOutsideCutQuad.repr.symm z).re ≤ rho true := by
  rw [image_Alow]
  rintro z (((h | ⟨u, rfl⟩) | h) | ⟨u, -, rfl⟩)
  · obtain ⟨t, ht, rfl⟩ := mem_subE_high.mp h
    exact seam_height_le true ht
  · rw [port_height]; simp only [↓reduceIte]; linarith [gap_pos, rho_pos true]
  · obtain ⟨t, ht, rfl⟩ := mem_subE_high.mp h
    exact seam_height_le false ht
  · rw [Pc_height]

/-- A kept local point at height `ρ` is on the crosscut. -/
theorem mem_Pc_of_level (p : LocalKept true (rho_protected true)) (hp : (p.val.1 : ℝ) = rho true) :
    pm p ∈ Pc '' unitInterval := by
  obtain ⟨X, hX, hXe⟩ := kept_level_rho p hp
  refine ⟨2 * X + 1 / 2, ⟨by linarith [hX.1], by linarith [hX.2]⟩, ?_⟩
  rw [hXe]; unfold Pc; rw [show (-1 / 4 + (2 * X + 1 / 2) / 2 : ℝ) = X by ring]

theorem range_pm_eq_cells : range pm =
    closure (Schoenflies.inside (Aup '' unitInterval ∪ Pc '' unitInterval)) ∪
      closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) := by
  rw [range_pm, OutsideCells.closure_inside_eq jc_J0, union_comm, cells_rho.1]

/-- **The lower cell is the kept local region at heights `≤ ρ`.** -/
theorem D_low_eq : closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) =
    {z | z ∈ range pm ∧ (GeneratorOutsideCutQuad.repr.symm z).re ≤ rho true} := by
  ext z; constructor
  · intro hz
    refine ⟨?_, closure_inside_re_le jc_low low_height z hz⟩
    rw [range_pm_eq_cells]; exact Or.inr hz
  · rintro ⟨hz, hre⟩
    have hz' := hz
    rw [range_pm_eq_cells] at hz'
    rcases hz' with h | h
    · have hge := closure_inside_re_ge jc_up up_height z h
      obtain ⟨p, rfl⟩ := hz
      have heq : (p.val.1 : ℝ) = rho true := by rw [← pm_re p]; exact le_antisymm hre hge
      have hP := mem_Pc_of_level p heq
      rw [← cells_rho.2] at hP; exact hP.2
    · exact h

/-- **The upper cell is the kept local region at heights `≥ ρ`.** -/
theorem D_up_eq : closure (Schoenflies.inside (Aup '' unitInterval ∪ Pc '' unitInterval)) =
    {z | z ∈ range pm ∧ rho true ≤ (GeneratorOutsideCutQuad.repr.symm z).re} := by
  ext z; constructor
  · intro hz
    refine ⟨?_, closure_inside_re_ge jc_up up_height z hz⟩
    rw [range_pm_eq_cells]; exact Or.inl hz
  · rintro ⟨hz, hre⟩
    have hz' := hz
    rw [range_pm_eq_cells] at hz'
    rcases hz' with h | h
    · exact h
    · have hle := closure_inside_re_le jc_low low_height z h
      obtain ⟨p, rfl⟩ := hz
      have heq : (p.val.1 : ℝ) = rho true := by rw [← pm_re p]; exact le_antisymm hle hre
      have hP := mem_Pc_of_level p heq
      rw [← cells_rho.2] at hP; exact hP.1

end Poincare4D.ActualBoundaryPsi
