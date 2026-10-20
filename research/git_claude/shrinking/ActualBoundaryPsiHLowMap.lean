import ActualBoundaryPsiHLow
import ActualBoundaryPsiRectLoop

/-!
# E2.7p: the negative-sign Hopf region (the cell map below height `ρ` and `HRegion true`)

Same task (CL-ACTUAL-BOUNDARY-PSI). Receipt 76 cut the library local kept region of `s = true` at height `ρ`. Its
lower cell `D_low` is exactly the kept local points at heights `≤ ρ`. This file maps the torus rectangle
`cLow = [-1/4, 1/4] × [eρ, 1/2]` onto `D_low`. Here `eρ = ℓ_H(ρ)` is the torus height of the level `ρ`.

* The source loop is `Alow' · Pc⁻¹`. `Alow'` is the receipt 76 arc `Alow` with its port reparametrized by the torus
  abscissa: `(2π - ρ) uOf v = kHinv (-1/4 + v/2) - (π/2 + ρ/2)`.
* `cellLow`: the Schoenflies cell map (receipt 72 `exists_cell_map`) from the receipt 76 rectangle loop. Its side
  pairings (`cellLow_sides`, `cellLow_left/right/bot/top`) are:
  * left side `X = -1/4` ↔ seam `+ρ` at time `2Y`;
  * right side `X = 1/4` ↔ seam `-ρ` at time `2Y`;
  * bottom side `Y = 1/2` ↔ the port `-gap` at meridian angle `kHinv X + π`;
  * top side `Y = eρ` ↔ the crosscut `Pc` at meridian angle `kHinv X`.
* `hLow = annulusPage ∘ planeMap⁻¹ ∘ cellLow`: continuous and injective on `cLow`, with image the kept local points
  at heights `≤ ρ` (`image_hLow`). On the sides it takes the strip-edge, port and Hopf-chart values.
* `low_port_edge`: a lower point on the port `-gap` lies on the bottom side. An interior point of the cell cannot sit at
  the minimal height, and a seam reaches `-gap` only at its port end.
* **`hRegTrue : HRegion true`**: the explicit Hopf chart above the level `ρ` (receipt 74), `hLow` below it. Every field
  of the receipt 74 interface is proved, with the same `kHinv` and `botShift` conventions.
* `hRegion s` for both signs, and **`pantsN s kW : PantsMap s s`**, the receipt 75 normalized pants map, for both
  signs and every net turn `kW`.

Not claimed: the choice of `kW`; the band part of the chart and the homeomorphism `A`; the isotopy, the window, E2,
CP2, ψ.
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
open OutsideCells (PA rev rev_zero rev_one image_rev pair_cat pair_rev)

local notation "rp" => GeneratorOutsideCutQuad.repr

/-! ### The torus height of the level `ρ` -/

/-- The torus height of the Hopf level `ρ`. -/
def eRho : ℝ := ellH true (rho true)

theorem tRho_eq : tRho = 2 * eRho := rfl

theorem eRho_pos : 0 < eRho := by have := tRho_pos; rw [tRho_eq] at this; linarith

theorem eRho_lt_half : eRho < 1 / 2 := by have := tRho_lt_one; rw [tRho_eq] at this; linarith

/-! ### The bottom port, reparametrized by the torus abscissa -/

theorem twoPi_sub_rho_pos : 0 < 2 * Real.pi - rho true := by
  have := rho_lt_pi_chart true; linarith [Real.pi_pos]

/-- The port time of the torus abscissa `X = -1/4 + v/2`. -/
def uOf (v : ℝ) : ℝ := (kHinv true (-1 / 4 + v / 2) - (Real.pi / 2 + rho true / 2)) / (2 * Real.pi - rho true)

theorem uOf_mem {v : ℝ} (hv : v ∈ unitInterval) : uOf v ∈ unitInterval := by
  have hk := kHinv_mem true (Pc_mem hv)
  have hp := twoPi_sub_rho_pos
  constructor
  · unfold uOf; exact div_nonneg (by linarith [hk.1]) hp.le
  · unfold uOf; rw [div_le_one hp]; linarith [hk.2]

theorem uOf_zero : uOf 0 = 0 := by
  unfold uOf; rw [show (-1 / 4 + 0 / 2 : ℝ) = -1 / 4 by norm_num, kHinv_left]; simp

theorem uOf_one : uOf 1 = 1 := by
  unfold uOf; rw [show (-1 / 4 + 1 / 2 : ℝ) = 1 / 4 by norm_num, kHinv_right]
  rw [div_eq_one_iff_eq twoPi_sub_rho_pos.ne']; ring

theorem continuous_uOf : Continuous uOf :=
  (((continuous_kHinv true).comp (continuous_const.add (continuous_id.div_const 2))).sub continuous_const).div_const _

theorem uOf_injOn : InjOn uOf unitInterval := by
  intro u hu v hv he
  unfold uOf at he
  have hp := twoPi_sub_rho_pos
  have h1 : kHinv true (-1 / 4 + u / 2) = kHinv true (-1 / 4 + v / 2) := by
    have := (div_left_inj' hp.ne').mp he; linarith
  have := (kHinv_strictMonoOn true).injOn (Pc_mem hu) (Pc_mem hv) h1
  linarith

theorem uOf_surj {u : ℝ} (hu : u ∈ unitInterval) : ∃ v ∈ unitInterval, uOf v = u := by
  have hp := twoPi_sub_rho_pos
  obtain ⟨X, hX, hXe⟩ := kHinv_surj true (α := Real.pi / 2 + rho true / 2 + (2 * Real.pi - rho true) * u)
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  refine ⟨2 * X + 1 / 2, ⟨by linarith [hX.1], by linarith [hX.2]⟩, ?_⟩
  unfold uOf
  rw [show (-1 / 4 + (2 * X + 1 / 2) / 2 : ℝ) = X by ring, hXe,
    show Real.pi / 2 + rho true / 2 + (2 * Real.pi - rho true) * u - (Real.pi / 2 + rho true / 2) =
      (2 * Real.pi - rho true) * u by ring, mul_div_cancel_left₀ _ hp.ne']

/-- The bottom port, run by the torus abscissa. -/
def Pport (v : ℝ) : Schoenflies.Plane := liftE (portE true) (uOf v)

theorem Pport_apply {v : ℝ} (hv : v ∈ unitInterval) : Pport v = portE true ⟨uOf v, uOf_mem hv⟩ :=
  liftE_apply _ (uOf_mem hv)

theorem Pport_zero : Pport 0 = liftE (portE true) 0 := by unfold Pport; rw [uOf_zero]
theorem Pport_one : Pport 1 = liftE (portE true) 1 := by unfold Pport; rw [uOf_one]

theorem pa_Pport : PA Pport := by
  refine ⟨((continuous_liftE _).comp continuous_uOf).continuousOn, ?_⟩
  intro u hu v hv he
  rw [Pport_apply hu, Pport_apply hv] at he
  exact uOf_injOn hu hv (congrArg Subtype.val (portE_injective true he))

theorem image_Pport : Pport '' unitInterval = range (portE true) := by
  ext z; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, (Pport_apply hv).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨v, hv, hve⟩ := uOf_surj t.2
    refine ⟨v, hv, ?_⟩
    rw [Pport_apply hv]; congr 1; exact Subtype.ext hve

/-! ### The source loop `Alow' · Pc⁻¹` -/

/-- The arc `Alow` with its port run by the torus abscissa. -/
def Alow' : ℝ → Schoenflies.Plane :=
  Schoenflies.concatenate (Schoenflies.concatenate (subE (seamE true) tRho 1) Pport) (rev (subE (seamE false) tRho 1))

theorem Alow'_j1 : subE (seamE true) tRho 1 1 = Pport 0 := by rw [Pport_zero]; exact Alow_j1

theorem Alow'_j2 : Schoenflies.concatenate (subE (seamE true) tRho 1) Pport 1 = rev (subE (seamE false) tRho 1) 0 := by
  rw [Schoenflies.concatenate_one, Pport_one, ← Alow_j2, Schoenflies.concatenate_one]

theorem Alow'_zero : Alow' 0 = ptA := by
  rw [Alow', Schoenflies.concatenate_zero, Schoenflies.concatenate_zero, subE_zero, liftE_seam_tRho]; rfl

theorem Alow'_one : Alow' 1 = ptB := by
  rw [Alow', Schoenflies.concatenate_one, rev_one, subE_zero, liftE_seam_tRho]; rfl

theorem image_Alow' : Alow' '' unitInterval = Alow '' unitInterval := by
  rw [image_Alow, Alow', Schoenflies.image_concatenate Alow'_j2, Schoenflies.image_concatenate Alow'_j1, image_rev,
    image_Pport]

theorem pa_Alow' : PA Alow' := by
  have h1 : PA (Schoenflies.concatenate (subE (seamE true) tRho 1) Pport) := by
    refine (pa_subE (seamE_injective true) tRho_pos.le tRho_lt_one le_rfl).cat pa_Pport Alow'_j1 ?_
    rw [image_Pport]
    rintro z hz ⟨u, rfl⟩
    obtain ⟨t, -, ht⟩ := mem_subE_high.mp hz
    obtain ⟨h0, -⟩ := (seam_port_iff true true t u).mp ht
    rw [← ht, h0, endTime_true, subE_one, liftE_one]
  refine h1.cat (pa_subE (seamE_injective false) tRho_pos.le tRho_lt_one le_rfl).rev Alow'_j2 ?_
  rw [Schoenflies.image_concatenate Alow'_j1, image_rev, image_Pport, Alow'_j2, rev_zero, subE_one, liftE_one]
  rintro z (hz | ⟨u, rfl⟩) hz'
  · obtain ⟨t, -, rfl⟩ := mem_subE_high.mp hz
    obtain ⟨t', -, ht'⟩ := mem_subE_high.mp hz'
    exact (seams_ne t' t ht').elim
  · obtain ⟨t', -, ht'⟩ := mem_subE_high.mp hz'
    obtain ⟨h0, -⟩ := (seam_port_iff false true t' u).mp ht'
    rw [← ht', h0, endTime_true]

/-- The boundary loop of the lower cell. -/
def fLow : ℝ → Schoenflies.Plane := Schoenflies.concatenate Alow' (rev Pc)

theorem fLow_mid : Alow' 1 = rev Pc 0 := by rw [Alow'_one, rev_zero, Pc_one]

theorem loop_fLow : Schoenflies.IsLoop fLow := by
  have hp := pa_Alow'
  have hq : PA (rev Pc) := pa_Pc.rev
  refine Schoenflies.IsLoop.concatenate hp.cont hp.inj hq.cont hq.inj fLow_mid (by rw [rev_one, Pc_zero, Alow'_zero])
    ?_
  rw [image_rev, Alow'_zero, Alow'_one, image_Alow']
  intro z hz hz'
  by_contra hne
  obtain ⟨hA, hB⟩ := not_or.mp hne
  have hin : z ∈ Schoenflies.inside J0 := hPC_low ⟨hz', by rintro (h | h); exacts [hA h, hB h]⟩
  have hJ : z ∈ J0 := by rw [J0_eq]; exact Or.inr hz
  exact hin.1 hJ

theorem image_fLow : fLow '' unitInterval = Alow '' unitInterval ∪ Pc '' unitInterval := by
  rw [fLow, Schoenflies.image_concatenate fLow_mid, image_rev, image_Alow']

/-! ### The cell map from the torus rectangle -/

/-- The lower torus rectangle `[-1/4, 1/4] × [eρ, 1/2]`. -/
def cLow : Set ℂ := OutsideCells.Rect.cRect (-1 / 4) (1 / 4) eRho (1 / 2)

/-- Its boundary loop. -/
def gLow : ℝ → Schoenflies.Plane := OutsideCells.Rect.rectLoop (-1 / 4) (1 / 4) eRho (1 / 2)

theorem quarter_lt : (-1 / 4 : ℝ) < 1 / 4 := by norm_num

theorem exists_cellLow : ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane, (∀ t ∈ unitInterval, F (gLow t) = fLow t) ∧
    F '' (rp '' cLow) = closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) := by
  obtain ⟨F, hF, himg⟩ := OutsideCells.exists_cell_map loop_fLow
    (OutsideCells.Rect.loop_rect quarter_lt eRho_lt_half)
  refine ⟨F, hF, ?_⟩
  rw [← image_fLow, ← himg, OutsideCells.Rect.closure_inside_rect quarter_lt eRho_lt_half]; rfl

/-- **The cell map of the lower Hopf cell.** -/
def cellLow : Schoenflies.Plane ≃ₜ Schoenflies.Plane := Classical.choose exists_cellLow

theorem cellLow_loop : ∀ t ∈ unitInterval, cellLow (gLow t) = fLow t := (Classical.choose_spec exists_cellLow).1

theorem cellLow_image : cellLow '' (rp '' cLow) = closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) :=
  (Classical.choose_spec exists_cellLow).2

/-! ### The four side pairings -/

theorem cellLow_sides :
    (∀ t ∈ unitInterval, cellLow (OutsideCells.Rect.eL (-1 / 4) (1 / 4) eRho (1 / 2) t) = subE (seamE true) tRho 1 t) ∧
    (∀ t ∈ unitInterval, cellLow (OutsideCells.Rect.eU (-1 / 4) (1 / 4) eRho (1 / 2) t) = Pport t) ∧
    (∀ t ∈ unitInterval, cellLow (OutsideCells.Rect.eR (-1 / 4) (1 / 4) eRho (1 / 2) t) = subE (seamE false) tRho 1 t) ∧
    (∀ t ∈ unitInterval, cellLow (OutsideCells.Rect.eD (-1 / 4) (1 / 4) eRho (1 / 2) t) = Pc t) := by
  have h0 := pair_cat (F := cellLow)
    (by rw [OutsideCells.Rect.LUR_one, rev_zero, OutsideCells.Rect.eD_one]) fLow_mid cellLow_loop
  have h1 := pair_cat (F := cellLow) OutsideCells.Rect.LUR_mid Alow'_j2 h0.1
  have h2 := pair_cat (F := cellLow) OutsideCells.Rect.LU_mid Alow'_j1 h1.1
  exact ⟨h2.1, h2.2, pair_rev h1.2, pair_rev h0.2⟩

/-! ### The side values in the plane -/

/-- The side parameter of the torus height `Y ∈ [eρ, 1/2]`. -/
def tY (Y : ℝ) : ℝ := (Y - eRho) / (1 / 2 - eRho)

theorem half_sub_eRho_pos : 0 < 1 / 2 - eRho := by linarith [eRho_lt_half]

theorem tY_mem {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) : tY Y ∈ unitInterval :=
  ⟨div_nonneg (by linarith) half_sub_eRho_pos.le, (div_le_one half_sub_eRho_pos).mpr (by linarith)⟩

theorem tY_spec (Y : ℝ) : eRho + tY Y * (1 / 2 - eRho) = Y := by
  unfold tY; rw [div_mul_cancel₀ _ half_sub_eRho_pos.ne']; ring

theorem tY_time (Y : ℝ) : tRho + tY Y * (1 - tRho) = 2 * Y := by
  have h := tY_spec Y
  rw [tRho_eq]; linarith

theorem twoY_mem {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) : 2 * Y ∈ unitInterval :=
  ⟨by linarith [eRho_pos], by linarith⟩

theorem cellLow_left {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) :
    cellLow (rp ⟨-1 / 4, Y⟩) = seamE true ⟨2 * Y, twoY_mem h0 h1⟩ := by
  have ht := tY_mem h0 h1
  have h := cellLow_sides.1 _ ht
  rw [OutsideCells.Rect.eL_apply _ _ _ _ ht, tY_spec] at h
  rw [h]; unfold subE
  rw [liftE_apply _ (by rw [tY_time]; exact twoY_mem h0 h1)]
  congr 1; exact Subtype.ext (tY_time Y)

theorem cellLow_right {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) :
    cellLow (rp ⟨1 / 4, Y⟩) = seamE false ⟨2 * Y, twoY_mem h0 h1⟩ := by
  have ht := tY_mem h0 h1
  have h := cellLow_sides.2.2.1 _ ht
  rw [OutsideCells.Rect.eR_apply _ _ _ _ ht, tY_spec] at h
  rw [h]; unfold subE
  rw [liftE_apply _ (by rw [tY_time]; exact twoY_mem h0 h1)]
  congr 1; exact Subtype.ext (tY_time Y)

theorem abscissa_mem {X : ℝ} (h0 : -1 / 4 ≤ X) (h1 : X ≤ 1 / 4) : 2 * X + 1 / 2 ∈ unitInterval :=
  ⟨by linarith, by linarith⟩

theorem cellLow_bot {X : ℝ} (h0 : -1 / 4 ≤ X) (h1 : X ≤ 1 / 4) : cellLow (rp ⟨X, 1 / 2⟩) = Pport (2 * X + 1 / 2) := by
  have ht := abscissa_mem h0 h1
  have h := cellLow_sides.2.1 _ ht
  rwa [OutsideCells.Rect.eU_apply _ _ _ _ ht, show (-1 / 4 + (2 * X + 1 / 2) * (1 / 4 - -1 / 4) : ℝ) = X by ring] at h

theorem cellLow_top {X : ℝ} (h0 : -1 / 4 ≤ X) (h1 : X ≤ 1 / 4) : cellLow (rp ⟨X, eRho⟩) = Pc (2 * X + 1 / 2) := by
  have ht := abscissa_mem h0 h1
  have h := cellLow_sides.2.2.2 _ ht
  rwa [OutsideCells.Rect.eD_apply _ _ _ _ ht, show (-1 / 4 + (2 * X + 1 / 2) * (1 / 4 - -1 / 4) : ℝ) = X by ring] at h

/-! ### The lower page map -/

instance : Nonempty (LocalKept true (rho_protected true)) :=
  ⟨⟨topPt (kHinv true 0), topPt_kept ⟨by norm_num, by norm_num⟩⟩⟩

/-- The local kept point of a lower torus point. -/
def qLow (w : ℂ) : LocalKept true (rho_protected true) := Function.invFun pm (cellLow (rp w))

theorem cellLow_mem_D {w : ℂ} (hw : w ∈ cLow) :
    cellLow (rp w) ∈ closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) := by
  rw [← cellLow_image]; exact ⟨rp w, ⟨w, hw, rfl⟩, rfl⟩

theorem pm_qLow {w : ℂ} (hw : w ∈ cLow) : pm (qLow w) = cellLow (rp w) := by
  have h := cellLow_mem_D hw
  rw [D_low_eq] at h
  exact Function.invFun_eq h.1

theorem qLow_eq {w : ℂ} (hw : w ∈ cLow) {p : LocalKept true (rho_protected true)} (hp : pm p = cellLow (rp w)) :
    qLow w = p :=
  pm_injective ((pm_qLow hw).trans hp.symm)

theorem qLow_height {w : ℂ} (hw : w ∈ cLow) : ((qLow w).val.1 : ℝ) ≤ rho true := by
  have h := cellLow_mem_D hw
  rw [D_low_eq] at h
  rw [← pm_re, pm_qLow hw]; exact h.2

theorem continuousOn_qLow : ContinuousOn qLow cLow := by
  have he := (isClosedEmbedding_planeMap true (rho_pos true) (rho_protected true)).isEmbedding
  refine he.isInducing.continuousOn_iff.mpr ?_
  exact ((cellLow.continuous.comp GeneratorOutsideCutQuad.repr.continuous).continuousOn).congr
    (fun w hw => pm_qLow hw)

/-- **The lower Hopf page map.** -/
def hLow (w : ℂ) : Page true := annulusPage true (qLow w).val

theorem continuousOn_hLow : ContinuousOn hLow cLow :=
  (continuous_annulusPage true).comp_continuousOn (continuous_subtype_val.comp_continuousOn continuousOn_qLow)

theorem injOn_hLow : InjOn hLow cLow := by
  intro w hw w' hw' he
  have h1 : qLow w = qLow w' := Subtype.ext (annulusPage_injective true he)
  have h2 : cellLow (rp w) = cellLow (rp w') := by rw [← pm_qLow hw, ← pm_qLow hw', h1]
  exact GeneratorOutsideCutQuad.repr.injective (cellLow.injective h2)

theorem image_hLow : hLow '' cLow = (fun p : LocalKept true (rho_protected true) => annulusPage true p.val) ''
    {p | ((p.val.1 : ℝ)) ≤ rho true} := by
  ext x; constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨qLow w, qLow_height hw, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hm : pm p ∈ closure (Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval)) := by
      rw [D_low_eq]; exact ⟨⟨p, rfl⟩, by rw [pm_re]; exact hp⟩
    rw [← cellLow_image] at hm
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hm
    exact ⟨w, hw, by unfold hLow; rw [qLow_eq hw he.symm]⟩

/-! ### The lower page map on the four sides -/

theorem abs_rightEdge : |((rightEdge true : Strip true) : ℝ)| ≤ rho true := by
  show |rho true| ≤ rho true; rw [abs_of_pos (rho_pos true)]

theorem abs_leftEdge : |((leftEdge true : Strip true) : ℝ)| ≤ rho true := by
  show |-rho true| ≤ rho true; rw [abs_neg, abs_of_pos (rho_pos true)]

theorem hLow_left {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) :
    hLow ⟨-1 / 4, Y⟩ = pageChart true (((Y : ℝ) : loopCircle), rightEdge true) := by
  have hw : (⟨-1 / 4, Y⟩ : ℂ) ∈ cLow := ⟨le_rfl, by norm_num, h0, h1⟩
  have hY0 : 0 ≤ Y := by linarith [eRho_pos]
  have hq := qLow_eq (p := localSeam true (rho_pos true) (rho_protected true) true ⟨2 * Y, twoY_mem h0 h1⟩) hw
    (cellLow_left h0 h1).symm
  unfold hLow; rw [hq, ← loop_tOfY hY0 h1, pageChart_local true (tOfY hY0 h1) (rightEdge true) abs_rightEdge]
  rfl

theorem hLow_right {Y : ℝ} (h0 : eRho ≤ Y) (h1 : Y ≤ 1 / 2) :
    hLow ⟨1 / 4, Y⟩ = pageChart true (((Y : ℝ) : loopCircle), leftEdge true) := by
  have hw : (⟨1 / 4, Y⟩ : ℂ) ∈ cLow := ⟨by norm_num, le_rfl, h0, h1⟩
  have hY0 : 0 ≤ Y := by linarith [eRho_pos]
  have hq := qLow_eq (p := localSeam true (rho_pos true) (rho_protected true) false ⟨2 * Y, twoY_mem h0 h1⟩) hw
    (cellLow_right h0 h1).symm
  unfold hLow; rw [hq, ← loop_tOfY hY0 h1, pageChart_local true (tOfY hY0 h1) (leftEdge true) abs_leftEdge]
  rfl

theorem uOf_angle {X : ℝ} : (2 * Real.pi - rho true) * uOf (2 * X + 1 / 2) =
    kHinv true X - (Real.pi / 2 + rho true / 2) := by
  unfold uOf
  rw [show (-1 / 4 + (2 * X + 1 / 2) / 2 : ℝ) = X by ring, mul_div_cancel₀ _ twoPi_sub_rho_pos.ne']

theorem hLow_bot {X : ℝ} (h0 : -1 / 4 ≤ X) (h1 : X ≤ 1 / 4) :
    hLow ⟨X, 1 / 2⟩ = annulusPage true (portSigma true, Circle.exp (kHinv true X + botShift true)) := by
  have hw : (⟨X, 1 / 2⟩ : ℂ) ∈ cLow := ⟨h0, h1, eRho_lt_half.le, le_rfl⟩
  have ht := abscissa_mem h0 h1
  have hq := qLow_eq (p := localPortLong true (rho_pos true) (rho_protected true) (rho_le_ribbon true) true
    ⟨uOf (2 * X + 1 / 2), uOf_mem ht⟩) hw ((cellLow_bot h0 h1).trans (Pport_apply ht)).symm
  unfold hLow; rw [hq]
  show annulusPage true (portLong true (rho true) true ⟨uOf (2 * X + 1 / 2), uOf_mem ht⟩) = _
  unfold portLong portAngle botShift
  simp only [Bool.and_self, ↓reduceIte]
  congr 3
  have := uOf_angle (X := X)
  linarith

theorem hLow_top {X : ℝ} (h0 : -1 / 4 ≤ X) (h1 : X ≤ 1 / 4) : hLow ⟨X, eRho⟩ = hChartInv true (X, eRho) := by
  have hw : (⟨X, eRho⟩ : ℂ) ∈ cLow := ⟨h0, h1, le_rfl, eRho_lt_half.le⟩
  have hX : X ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨h0, h1⟩
  have hq : qLow ⟨X, eRho⟩ = ⟨topPt (kHinv true X), topPt_kept hX⟩ := qLow_eq hw (by
    rw [cellLow_top h0 h1, pm_top hX]; unfold Pc; rw [show (-1 / 4 + (2 * X + 1 / 2) / 2 : ℝ) = X by ring])
  unfold hLow hChartInv; rw [hq]
  congr 1
  refine Prod.ext (Subtype.ext ?_) rfl
  show rho true = ((sigY true eRho : Icc (-gap) gap) : ℝ)
  rw [sigY_val true (by rw [← tRho_eq, sigA_tRho]; exact rho_mem_gap), ← tRho_eq, sigA_tRho]

/-- A lower point whose kept point lies on the port `-gap` is on the bottom side. -/
theorem low_port_edge {w : ℂ} (hw : w ∈ cLow) (hg : ((qLow w).val.1 : ℝ) = -gap) : w.im = 1 / 2 := by
  have hzh : (GeneratorOutsideCutQuad.repr.symm (cellLow (rp w))).re = -gap := by
    rw [← pm_qLow hw, pm_re]; exact hg
  have hzD := cellLow_mem_D hw
  have hport : cellLow (rp w) ∈ range (portE true) := by
    rw [OutsideCells.closure_inside_eq jc_low] at hzD
    rcases hzD with hin | hL
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (Schoenflies.jordan_curve_theorem jc_low).isOpen_inside _ hin
      have hu : rp (GeneratorOutsideCutQuad.repr.symm (cellLow (rp w)) - ((ε / 2 : ℝ) : ℂ)) ∈
          Schoenflies.inside (Alow '' unitInterval ∪ Pc '' unitInterval) := by
        apply hball
        rw [mem_ball, ← GeneratorOutsideCutQuad.repr.apply_symm_apply (cellLow (rp w)), OutsideCells.Target.dist_rp,
          GeneratorOutsideCutQuad.repr.symm_apply_apply, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have hD := subset_closure hu
      rw [D_low_eq] at hD
      obtain ⟨⟨p, hp⟩, -⟩ := hD
      have hlo := (p.val.1).2.1
      have hre := pm_re p
      rw [hp, GeneratorOutsideCutQuad.repr.symm_apply_apply, Complex.sub_re, Complex.ofReal_re, hzh] at hre
      linarith
    · rcases hL with hA | ⟨u, -, hu⟩
      · rw [image_Alow] at hA
        rcases hA with (hS | hR) | hS
        · obtain ⟨t, -, hte⟩ := mem_subE_high.mp hS
          have h1 := (seam_height true t).symm.trans
            ((congrArg (fun z => (GeneratorOutsideCutQuad.repr.symm z).re) hte).trans hzh)
          have ht1' := (localStrip_sigma_neg_gap_iff true (rho_protected true) _).mp h1
          have ht1 : t = 1 := ht1'
          exact ⟨0, by rw [portE_zero, endTime_true, ← hte, ht1]⟩
        · exact hR
        · obtain ⟨t, -, hte⟩ := mem_subE_high.mp hS
          have h1 := (seam_height false t).symm.trans
            ((congrArg (fun z => (GeneratorOutsideCutQuad.repr.symm z).re) hte).trans hzh)
          have ht1' := (localStrip_sigma_neg_gap_iff true (rho_protected true) _).mp h1
          have ht1 : t = 1 := ht1'
          exact ⟨1, by rw [portE_one, endTime_true, ← hte, ht1]⟩
      · exfalso
        rw [← hu, Pc_height] at hzh
        linarith [rho_pos true, gap_pos]
  rw [← image_Pport] at hport
  obtain ⟨v, hv, hve⟩ := hport
  have he := (cellLow_sides.2.1 v hv).trans hve
  rw [OutsideCells.Rect.eU_apply _ _ _ _ hv] at he
  have h2 := GeneratorOutsideCutQuad.repr.injective (cellLow.injective he)
  rw [← h2]

/-! ### The negative-sign Hopf region -/

theorem sigA_true_zero : sigA true 0 = gap := by unfold sigA; simp

/-- Above the level `ρ` the Hopf chart is valid and stays at heights `≥ ρ`. -/
theorem hup_valid {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y ≤ eRho) : validY true Y ∧ rho true ≤ sigA true (2 * Y) := by
  have hge : rho true ≤ sigA true (2 * Y) := by
    rw [← sigA_tRho]
    rcases eq_or_lt_of_le (show 2 * Y ≤ tRho by rw [tRho_eq]; linarith) with h | h
    · rw [h]
    · exact (sigA_true_lt h).le
  have hle : sigA true (2 * Y) ≤ gap := by
    rw [← sigA_true_zero]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 2 * Y by linarith) with h | h
    · rw [← h]
    · exact (sigA_true_lt h).le
  exact ⟨⟨by linarith [rho_pos true, gap_pos], hle⟩, hge⟩

/-- The negative-sign Hopf chart: the explicit Hopf chart above the level `ρ`, the cell map below it. -/
def hTrue (w : ℂ) : Page true := if w.im ≤ eRho then hChartInv true (w.re, w.im) else hLow w

theorem hTrue_up {w : ℂ} (h : w.im ≤ eRho) : hTrue w = hChartInv true (w.re, w.im) := by
  unfold hTrue; rw [ite_eq_left h]

theorem hTrue_low {w : ℂ} (hw : w ∈ cLow) : hTrue w = hLow w := by
  unfold hTrue
  by_cases h : w.im ≤ eRho
  · rw [ite_eq_left h]
    have hw' : w = ⟨w.re, eRho⟩ := Complex.ext rfl (le_antisymm h hw.2.2.1)
    rw [hw', hLow_top hw.1 hw.2.1]
  · rw [ite_eq_right h]

/-- The part of the Hopf rectangle above the level `ρ`. -/
def Hup : Set ℂ := Hrect ∩ {w | w.im ≤ eRho}

theorem Hrect_eq : Hrect = Hup ∪ cLow := by
  ext w; constructor
  · intro hw
    by_cases h : w.im ≤ eRho
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw.1, hw.2.1, (not_le.mp h).le, hw.2.2.2⟩
  · rintro (⟨hw, -⟩ | ⟨h1, h2, h3, h4⟩)
    · exact hw
    · exact ⟨h1, h2, by linarith [eRho_pos], h4⟩

theorem isClosed_Hup : IsClosed Hup := isClosed_Hrect.inter (isClosed_le Complex.continuous_im continuous_const)

theorem continuousOn_hTrue : ContinuousOn hTrue Hrect := by
  rw [Hrect_eq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Hup OutsideCells.Rect.isClosed_cRect
  · exact ((continuous_hChartInv true).comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn.congr
      (fun w hw => hTrue_up hw.2)
  · exact continuousOn_hLow.congr (fun w hw => hTrue_low hw)

theorem mem_cLow_of_up {w w' : ℂ} (hw : w ∈ Hup) (hw' : w' ∈ cLow) (he : hTrue w = hTrue w') : w ∈ cLow := by
  rw [hTrue_up hw.2, hTrue_low hw'] at he
  unfold hChartInv hLow at he
  have h1 := congrArg (fun a : Annulus => (a.1 : ℝ)) (annulusPage_injective true he)
  simp only at h1
  have hv := hup_valid hw.1.2.2.1 hw.2
  rw [sigY_val true hv.1] at h1
  have hle := qLow_height hw'
  have heq : sigA true (2 * w.im) = sigA true tRho := by rw [sigA_tRho]; linarith [hv.2]
  have := sigA_injective true heq
  rw [tRho_eq] at this
  exact ⟨hw.1.1, hw.1.2.1, by linarith, by linarith [eRho_lt_half]⟩

theorem injOn_hTrue : InjOn hTrue Hrect := by
  have hlow : ∀ {w w' : ℂ}, w ∈ cLow → w' ∈ cLow → hTrue w = hTrue w' → w = w' := fun hw hw' he => by
    rw [hTrue_low hw, hTrue_low hw'] at he; exact injOn_hLow hw hw' he
  intro w hw w' hw' he
  rw [Hrect_eq] at hw hw'
  rcases hw with hw | hw <;> rcases hw' with hw' | hw'
  · rw [hTrue_up hw.2, hTrue_up hw'.2] at he
    have := hChartInv_injOn true (p := (w.re, w.im)) (q := (w'.re, w'.im)) ⟨hw.1.1, hw.1.2.1⟩ ⟨hw'.1.1, hw'.1.2.1⟩
      (hup_valid hw.1.2.2.1 hw.2).1 (hup_valid hw'.1.2.2.1 hw'.2).1 he
    exact Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  · exact hlow (mem_cLow_of_up hw hw' he) hw' he
  · exact hlow hw (mem_cLow_of_up hw' hw he.symm) he
  · exact hlow hw hw' he

theorem image_hTrue : hTrue '' Hrect = keptHopf true := by
  ext p; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Hrect_eq] at hw
    rcases hw with hw | hw
    · rw [hTrue_up hw.2]
      refine ⟨?_, _, rfl⟩
      have hv := hup_valid hw.1.2.2.1 hw.2
      exact (annulus_kept_iff true _ (fun _ => by
        show rho true ≤ ((sigY true w.im : Icc (-gap) gap) : ℝ); rw [sigY_val true hv.1]; exact hv.2)).mpr
        (kept_angle_not_strip true ⟨hw.1.1, hw.1.2.1⟩)
    · rw [hTrue_low hw]
      refine ⟨?_, _, rfl⟩
      rw [mem_keptPage_iff]; exact (qLow w).2
  · rintro ⟨hk, a, rfl⟩
    by_cases ha : rho true ≤ (a.1 : ℝ)
    · have hk' := (annulus_kept_iff true a (fun _ => ha)).mp hk
      obtain ⟨α, hα, hαe⟩ := exists_kept_angle true a.2 hk'
      obtain ⟨X, hX, hXe⟩ := kHinv_surj true hα
      have hg := gap_pos; have hpi := Real.pi_pos
      have hY0 : 0 ≤ ellH true a.1 := by
        unfold ellH; simp only [↓reduceIte]; exact div_nonneg (by linarith [a.1.2.2]) (by positivity)
      have hY1 : ellH true a.1 ≤ eRho := by
        unfold eRho ellH; simp only [↓reduceIte]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hup : (⟨X, ellH true a.1⟩ : ℂ) ∈ Hup := ⟨⟨hX.1, hX.2, hY0, by linarith [eRho_lt_half]⟩, hY1⟩
      refine ⟨⟨X, ellH true a.1⟩, hup.1, ?_⟩
      rw [hTrue_up hup.2]
      unfold hChartInv
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((sigY true (ellH true a.1) : Icc (-gap) gap) : ℝ) = a.1
        rw [sigY_val true (by rw [sigA_two_ellH]; exact a.1.2), sigA_two_ellH]
      · show Circle.exp (kHinv true X) = a.2
        rw [hXe, hαe]
    · have hmem : a ∈ LocalKept true (rho_protected true) := by rw [mem_keptPage_iff] at hk; exact hk
      have hm : annulusPage true a ∈ hLow '' cLow := by
        rw [image_hLow]; exact ⟨⟨a, hmem⟩, (not_le.mp ha).le, rfl⟩
      obtain ⟨w, hw, he⟩ := hm
      exact ⟨w, by rw [Hrect_eq]; exact Or.inr hw, by rw [hTrue_low hw, he]⟩

/-- **`hRegTrue`: the Hopf region of the negative sign.** -/
def hRegTrue : HRegion true where
  f := hTrue
  cont := continuousOn_hTrue
  inj := injOn_hTrue
  image := image_hTrue
  top := by
    intro X h0 h1
    rw [hTrue_up (show (⟨X, 0⟩ : ℂ).im ≤ eRho from eRho_pos.le)]
    unfold hChartInv
    congr 2
    apply Subtype.ext
    show ((sigY true 0 : Icc (-gap) gap) : ℝ) = gap
    rw [sigY_val true (by rw [mul_zero, sigA_true_zero]; exact ⟨by linarith [gap_pos], le_rfl⟩), mul_zero,
      sigA_true_zero]
  bot := by
    intro X h0 h1
    rw [hTrue_low ⟨h0, h1, eRho_lt_half.le, le_rfl⟩]
    exact hLow_bot h0 h1
  right := by
    intro Y h0 h1
    by_cases hY : Y ≤ eRho
    · have hv := hup_valid h0 hY
      rw [hTrue_up (show (⟨1 / 4, Y⟩ : ℂ).im ≤ eRho from hY)]
      exact hChartInv_left_edge true h0 h1 hv.1 (fun _ => by linarith [rho_pos true, hv.2])
    · rw [hTrue_low ⟨by norm_num, le_rfl, (not_le.mp hY).le, h1⟩]
      exact hLow_right (not_le.mp hY).le h1
  left := by
    intro Y h0 h1
    by_cases hY : Y ≤ eRho
    · have hv := hup_valid h0 hY
      rw [hTrue_up (show (⟨-1 / 4, Y⟩ : ℂ).im ≤ eRho from hY)]
      exact hChartInv_right_edge true h0 h1 hv.1 (fun _ => by linarith [rho_pos true, hv.2])
    · rw [hTrue_low ⟨le_rfl, by norm_num, (not_le.mp hY).le, h1⟩]
      exact hLow_left (not_le.mp hY).le h1
  port_edge := by
    intro w hw hout
    rw [Hrect_eq] at hw
    rcases hw with hw | hw
    · rw [hTrue_up hw.2] at hout
      have hcase := GeneratorOutsideCutSource.annulus_in_outside_end true _ hout
      have hv := hup_valid hw.1.2.2.1 hw.2
      change ((sigY true w.im : Icc (-gap) gap) : ℝ) = gap ∨ ((sigY true w.im : Icc (-gap) gap) : ℝ) = -gap at hcase
      rw [sigY_val true hv.1] at hcase
      left
      rcases hcase with h | h
      · have := sigA_injective true (h.trans sigA_true_zero.symm)
        linarith
      · exfalso; linarith [rho_pos true, gap_pos, hv.2]
    · rw [hTrue_low hw] at hout
      have hcase := GeneratorOutsideCutSource.annulus_in_outside_end true _ hout
      have hle := qLow_height hw
      right
      rcases hcase with h | h
      · exfalso
        have : gap ≤ rho true := h ▸ hle
        have := rho_le_gap
        have := rhoTwo_lt_gap true; have := rho_pos true; unfold rhoTwo at *; linarith
      · exact low_port_edge hw h

/-! ### Both signs -/

/-- **The Hopf region of each sign**: receipt 74 for `s = false`, this file for `s = true`. -/
def hRegion : (s : Bool) → HRegion s
  | false => hRegFalse
  | true => hRegTrue

/-- **The normalized pants map of each sign**: receipt 75 with the Hopf region of that sign, for every net turn `kW`.
It carries the receipt 53 markings. -/
def pantsN (s : Bool) (kW : ℤ) : PantsMap s s := lamNMap s kW (hRegion s)

end Poincare4D.ActualBoundaryPsi
