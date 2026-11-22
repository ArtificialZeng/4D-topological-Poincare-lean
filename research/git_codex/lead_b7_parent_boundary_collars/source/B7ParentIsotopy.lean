import B7ParentPatchCoordinates

/-! The radial boundary isotopy on the actual expanded parent patch. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7Parent
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead SeamCompression
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius)

private def radialCoeff (δ R L : ℝ) : ℝ := (1 - L) * R / (R - δ)

/-- The piecewise affine radius, with the bend at the old radius and a fixed outer radius. -/
def radialRadius (δ R L a : ℝ) : ℝ := L * a + radialCoeff δ R L * max 0 (a - δ)

private def radialScale (δ R L a : ℝ) : ℝ :=
  L + radialCoeff δ R L * max 0 (a - δ) / max δ a

/-- Phase-preserving normal motion, written in the original complex normal coordinate. -/
def radialNormal (δ R L : ℝ) (z : ℂ) : ℂ := radialScale δ R L ‖z‖ • z

theorem radialNormal_inner {δ R L : ℝ} {z : ℂ} (hz : ‖z‖ ≤ δ) :
    radialNormal δ R L z = L • z := by
  simp [radialNormal, radialScale, max_eq_left (sub_nonpos.mpr hz)]

private theorem radialCoeff_nonneg {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R) (hL : L ≤ 1) :
    0 ≤ radialCoeff δ R L :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hL) (hδ.trans hR).le) (sub_pos.mpr hR).le

private theorem radialScale_pos {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hL : 0 < L) (hL₁ : L ≤ 1) (a : ℝ) : 0 < radialScale δ R L a :=
  add_pos_of_pos_of_nonneg hL (div_nonneg (mul_nonneg (radialCoeff_nonneg hδ hR hL₁)
    (le_max_left _ _)) (hδ.le.trans (le_max_left _ _)))

private theorem radialScale_mul {δ R L a : ℝ} (hδ : 0 < δ) :
    radialScale δ R L a * a = radialRadius δ R L a := by
  by_cases ha : a ≤ δ
  · simp [radialScale, radialRadius, max_eq_left (sub_nonpos.mpr ha)]
  · have ha' := lt_of_not_ge ha
    rw [radialScale, radialRadius, max_eq_right ha'.le, add_mul,
      div_mul_cancel₀ _ (hδ.trans ha').ne']

theorem strictMono_radialRadius {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hL : 0 < L) (hL₁ : L ≤ 1) : StrictMono (radialRadius δ R L) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy hL)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hxy.le _))
      (radialCoeff_nonneg hδ hR hL₁))

theorem radialRadius_outer {δ R L : ℝ} (hR : δ < R) :
    radialRadius δ R L R = R := by
  have h := sub_pos.mpr hR
  rw [radialRadius, max_eq_right h.le, radialCoeff, div_mul_cancel₀ _ h.ne']
  ring

theorem radialNormal_outer {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R)
    {z : ℂ} (hz : ‖z‖ = R) : radialNormal δ R L z = z := by
  have he : radialScale δ R L R * R = 1 * R := by
    rw [radialScale_mul hδ, radialRadius_outer hR, one_mul]
  change radialScale δ R L ‖z‖ • z = z
  rw [hz, mul_right_cancel₀ (hδ.trans hR).ne' he, one_smul]

private theorem norm_radialNormal {δ R L : ℝ} (hδ : 0 < δ) (hR : δ < R)
    (hL : 0 < L) (hL₁ : L ≤ 1) (z : ℂ) :
    ‖radialNormal δ R L z‖ = radialRadius δ R L ‖z‖ := by
  rw [radialNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (radialScale_pos hδ hR hL hL₁ _),
    radialScale_mul hδ]

private theorem continuous_radialNormal {δ R : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : ℝ × ℂ => radialNormal δ R p.1 p.2) := by
  have hA : Continuous (fun p : ℝ × ℂ => radialCoeff δ R p.1) :=
    ((continuous_const.sub continuous_fst).mul continuous_const).div_const _
  have hB : Continuous (fun p : ℝ × ℂ => max 0 (‖p.2‖ - δ)) :=
    continuous_const.max (continuous_snd.norm.sub continuous_const)
  have hC : Continuous (fun p : ℝ × ℂ => max δ ‖p.2‖) :=
    continuous_const.max continuous_snd.norm
  exact (continuous_fst.add ((hA.mul hB).div hC
    (fun _ => (hδ.trans_le (le_max_left _ _)).ne'))).smul continuous_snd

/-- The affine interpolation of the scale on the old closed disk. -/
def timeScale (lam : ℝ) (u : unitInterval) : ℝ := 1 - u.val + u.val * lam

private theorem timeScale_bounds {lam : ℝ} (hpos : 0 < lam) (hlt : lam < 1) (u : unitInterval) :
    0 < timeScale lam u ∧ timeScale lam u ≤ 1 := by
  have hu₀ := u.property.1
  have hu₁ := u.property.2
  have he : timeScale lam u = lam + (1 - lam) * (1 - u.val) := by unfold timeScale; ring
  rw [he]
  constructor
  · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (by linarith) (by linarith))
  · have hl := mul_le_mul_of_nonneg_left (show 1 - u.val ≤ 1 by linarith)
      (show 0 ≤ 1 - lam by linarith)
    linarith

private theorem continuous_timeScale (lam : ℝ) : Continuous (timeScale lam) :=
  (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)

section Disk
variable {δ R lam : ℝ} (hδ : 0 < δ) (hR : δ < R) (hpos : 0 < lam) (hlt : lam < 1)

def radialDiskAt (p : unitInterval × NormalDisk R) : NormalDisk R :=
  ⟨radialNormal δ R (timeScale lam p.1) p.2.val, mem_closedBall_zero_iff.mpr (by
    obtain ⟨hp, hl⟩ := timeScale_bounds hpos hlt p.1
    rw [norm_radialNormal hδ hR hp hl]
    exact ((strictMono_radialRadius hδ hR hp hl).monotone
      (mem_closedBall_zero_iff.mp p.2.property)).trans_eq (radialRadius_outer hR))⟩

private theorem continuous_radialDiskAt : Continuous (radialDiskAt hδ hR hpos hlt) :=
  ((continuous_radialNormal (R := R) hδ).comp (((continuous_timeScale lam).comp
    continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem bijective_radialDiskAt (u : unitInterval) :
    Function.Bijective (fun z : NormalDisk R => radialDiskAt hδ hR hpos hlt (u, z)) := by
  let L := timeScale lam u
  obtain ⟨hL, hL₁⟩ := timeScale_bounds hpos hlt u
  have hn := norm_radialNormal hδ hR hL hL₁
  constructor
  · intro z w he
    have he' : radialNormal δ R L z.val = radialNormal δ R L w.val := congrArg Subtype.val he
    have hm : radialRadius δ R L ‖z.val‖ = radialRadius δ R L ‖w.val‖ := by
      rw [← hn, ← hn, he']
    have hz := (strictMono_radialRadius hδ hR hL hL₁).injective hm
    apply Subtype.ext
    change radialScale δ R L ‖z.val‖ • z.val = radialScale δ R L ‖w.val‖ • w.val at he'
    rw [hz] at he'
    exact smul_right_injective ℂ (radialScale_pos hδ hR hL hL₁ _).ne' he'
  · intro w
    have hc : Continuous (radialRadius δ R L) := (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))
    have hr0 : radialRadius δ R L 0 = 0 := by
      have hnδ : 0 - δ ≤ 0 := by linarith
      simp only [radialRadius, mul_zero, max_eq_left hnδ, zero_add]
    have hw : ‖w.val‖ ∈ Icc (radialRadius δ R L 0) (radialRadius δ R L R) := by
      rw [hr0, radialRadius_outer hR]
      exact ⟨norm_nonneg _, mem_closedBall_zero_iff.mp w.property⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (hδ.trans hR).le hc.continuousOn hw
    have hp := radialScale_pos hδ hR hL hL₁ t
    let z : ℂ := (radialScale δ R L t)⁻¹ • w.val
    have hnz : ‖z‖ = t := by
      change ‖(radialScale δ R L t)⁻¹ • w.val‖ = t
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← he, ← radialScale_mul hδ,
        ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    refine ⟨⟨z, mem_closedBall_zero_iff.mpr (hnz ▸ ht.2)⟩, Subtype.ext ?_⟩
    change radialScale δ R L ‖z‖ • z = w.val
    rw [hnz]
    change radialScale δ R L t • ((radialScale δ R L t)⁻¹ • w.val) = w.val
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

end Disk

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
variable {R lam : ℝ}
variable (C : SeamCollar B s) (hR : s.delta < R) (hr : R < s.delta + C.ε)
variable (hpos : 0 < lam) (hlt : lam < 1)


private def patchFamily (p : unitInterval × closedPatch C R) : closedPatch C R :=
  let q := (patchCoordinates C hr).symm p.2
  (patchCoordinates C hr) (q.1, radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (p.1, q.2))

private theorem continuous_patchFamily : Continuous (patchFamily C hR hr hpos hlt) := by
  have hc : Continuous (fun p : unitInterval × closedPatch C R => (patchCoordinates C hr).symm p.2) :=
    (patchCoordinates C hr).symm.continuous.comp continuous_snd
  exact (patchCoordinates C hr).continuous.comp (hc.fst.prodMk ((continuous_radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt).comp
    (continuous_fst.prodMk hc.snd)))

private theorem bijective_patchFamily (u : unitInterval) :
    Function.Bijective (fun x : closedPatch C R => patchFamily C hR hr hpos hlt (u, x)) :=
  (patchCoordinates C hr).bijective.comp ((Function.bijective_id.prodMap
    (bijective_radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt u)).comp (patchCoordinates C hr).symm.bijective)

private theorem patchFamily_outside (u : unitInterval) (x : closedPatch C R)
    (hx : x.val ∉ openPatch C R) : patchFamily C hR hr hpos hlt (u, x) = x := by
  let q := (patchCoordinates C hr).symm x
  have hq : (patchCoordinates C hr) q = x := (patchCoordinates C hr).apply_symm_apply x
  have hlt' : ¬ ‖q.2.val‖ < R := by
    intro hz
    exact hx (hq ▸ (patchCoordinates_mem_open C hr q).2 hz)
  have hnorm := le_antisymm (mem_closedBall_zero_iff.mp q.2.property) (le_of_not_gt hlt')
  change (patchCoordinates C hr) (q.1, radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (u, q.2)) = x
  rw [← hq]
  apply congrArg (patchCoordinates C hr)
  refine Prod.ext rfl (Subtype.ext ?_)
  exact radialNormal_outer (lt_trans C.ε_pos C.ε_lt) hR hnorm

private def boundaryFamily (p : unitInterval × ParentBoundary s) : ParentBoundary s := by
  classical
  exact if hx : p.2 ∈ closedPatch C R then (patchFamily C hR hr hpos hlt (p.1, ⟨p.2, hx⟩)).val
    else p.2

private theorem boundaryFamily_on {p : unitInterval × ParentBoundary s} (hx : p.2 ∈ closedPatch C R) :
    boundaryFamily C hR hr hpos hlt p = (patchFamily C hR hr hpos hlt (p.1, ⟨p.2, hx⟩)).val :=
  dite_eq_left hx

private theorem boundaryFamily_off {p : unitInterval × ParentBoundary s} (hx : p.2 ∉ closedPatch C R) :
    boundaryFamily C hR hr hpos hlt p = p.2 :=
  dite_eq_right hx

private theorem boundaryFamily_outside {p : unitInterval × ParentBoundary s} (hx : p.2 ∉ openPatch C R) :
    boundaryFamily C hR hr hpos hlt p = p.2 := by
  by_cases hk : p.2 ∈ closedPatch C R
  · exact (boundaryFamily_on C hR hr hpos hlt hk).trans
      (congrArg Subtype.val (patchFamily_outside C hR hr hpos hlt p.1 ⟨p.2, hk⟩ hx))
  · exact boundaryFamily_off C hR hr hpos hlt hk

private theorem continuous_boundaryFamily : Continuous (boundaryFamily C hR hr hpos hlt) := by
  let A : Set (unitInterval × ParentBoundary s) := Prod.snd ⁻¹' closedPatch C R
  let D : Set (unitInterval × ParentBoundary s) := Prod.snd ⁻¹' (openPatch C R)ᶜ
  have hA : IsClosed A := (isCompact_closedPatch C hr).isClosed.preimage continuous_snd
  have hD : IsClosed D := (isOpen_openPatch C hr.le).isClosed_compl.preimage continuous_snd
  have hcA : ContinuousOn (boundaryFamily C hR hr hpos hlt) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let f (p : A) : unitInterval × closedPatch C R := (p.val.1, ⟨p.val.2, p.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hc := continuous_subtype_val.comp ((continuous_patchFamily C hR hr hpos hlt).comp hf)
    convert hc using 1
    funext p
    exact boundaryFamily_on C hR hr hpos hlt p.property
  have hcD : ContinuousOn (boundaryFamily C hR hr hpos hlt) D :=
    continuous_snd.continuousOn.congr fun _ hp => boundaryFamily_outside C hR hr hpos hlt hp
  refine continuousOn_univ.mp ((hcA.union_of_isClosed hcD hA hD).mono ?_)
  intro p _
  by_cases hp : p.2 ∈ openPatch C R
  · obtain ⟨q, hn, he⟩ := hp
    exact Or.inl ⟨q, (show ‖q.2‖ < R from hn).le, he⟩
  · exact Or.inr hp

private theorem bijective_boundaryFamily (u : unitInterval) :
    Function.Bijective (fun x : ParentBoundary s => boundaryFamily C hR hr hpos hlt (u, x)) := by
  have hK (x : ParentBoundary s) :
      boundaryFamily C hR hr hpos hlt (u, x) ∈ closedPatch C R ↔ x ∈ closedPatch C R := by
    by_cases hx : x ∈ closedPatch C R
    · rw [boundaryFamily_on C hR hr hpos hlt (p := (u, x)) hx]
      exact iff_of_true (patchFamily C hR hr hpos hlt (u, ⟨x, hx⟩)).property hx
    · rw [boundaryFamily_off C hR hr hpos hlt (p := (u, x)) hx]
  constructor
  · intro x y he
    change boundaryFamily C hR hr hpos hlt (u, x) = boundaryFamily C hR hr hpos hlt (u, y) at he
    have hxy : x ∈ closedPatch C R ↔ y ∈ closedPatch C R := by rw [← hK x, ← hK y, he]
    by_cases hx : x ∈ closedPatch C R
    · have hy := hxy.mp hx
      have hp : patchFamily C hR hr hpos hlt (u, ⟨x, hx⟩) =
          patchFamily C hR hr hpos hlt (u, ⟨y, hy⟩) := Subtype.ext
        ((boundaryFamily_on C hR hr hpos hlt (p := (u, x)) hx).symm.trans
          (he.trans (boundaryFamily_on C hR hr hpos hlt (p := (u, y)) hy)))
      exact congrArg (fun z : closedPatch C R => z.val)
        ((bijective_patchFamily C hR hr hpos hlt u).injective hp)
    · rw [boundaryFamily_off C hR hr hpos hlt (p := (u, x)) hx,
        boundaryFamily_off C hR hr hpos hlt (p := (u, y)) (fun hy => hx (hxy.mpr hy))] at he
      exact he
  · intro y
    by_cases hy : y ∈ closedPatch C R
    · obtain ⟨x, hx⟩ := (bijective_patchFamily C hR hr hpos hlt u).surjective ⟨y, hy⟩
      exact ⟨x.val, (boundaryFamily_on C hR hr hpos hlt (p := (u, x.val)) x.property).trans
        (congrArg Subtype.val hx)⟩
    · exact ⟨y, boundaryFamily_off C hR hr hpos hlt (p := (u, y)) hy⟩

/-- A time-preserving homeomorphism of the product of time with the actual parent boundary.
In particular the motion and its inverse are jointly continuous. -/
def radialIsotopy : (unitInterval × ParentBoundary s) ≃ₜ (unitInterval × ParentBoundary s) := by
  let : CompactSpace (ParentBoundary s) := isCompact_iff_compactSpace.mp
    (FiniteKinkBoundary.isClosed_boundarySet _).isCompact
  let F := fun p : unitInterval × ParentBoundary s => (p.1, boundaryFamily C hR hr hpos hlt p)
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨u, x⟩ ⟨v, y⟩ he
      have hv : u = v := congrArg Prod.fst he
      subst v
      exact Prod.ext rfl ((bijective_boundaryFamily C hR hr hpos hlt u).injective (congrArg Prod.snd he))
    · rintro ⟨u, y⟩
      obtain ⟨x, hx⟩ := (bijective_boundaryFamily C hR hr hpos hlt u).surjective y
      exact ⟨(u, x), Prod.ext rfl hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb)
    (continuous_fst.prodMk (continuous_boundaryFamily C hR hr hpos hlt))

theorem radialIsotopy_time (p : unitInterval × ParentBoundary s) :
    (radialIsotopy C hR hr hpos hlt p).1 = p.1 := rfl

theorem radialIsotopy_outside (u : unitInterval) (x : ParentBoundary s) (hx : x ∉ openPatch C R) :
    (radialIsotopy C hR hr hpos hlt (u, x)).2 = x :=
  boundaryFamily_outside C hR hr hpos hlt (p := (u, x)) hx

theorem radialIsotopy_coordinates (u : unitInterval) (q : loopCircle × NormalDisk R) :
    (radialIsotopy C hR hr hpos hlt (u, ((patchCoordinates C hr) q).val)).2 =
      ((patchCoordinates C hr) (q.1, radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (u, q.2))).val := by
  change boundaryFamily C hR hr hpos hlt (u, ((patchCoordinates C hr) q).val) = _
  rw [boundaryFamily_on C hR hr hpos hlt (p := (u, ((patchCoordinates C hr) q).val)) ((patchCoordinates C hr) q).property]
  change ((patchCoordinates C hr) (((patchCoordinates C hr).symm ((patchCoordinates C hr) q)).1, radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (u, ((patchCoordinates C hr).symm ((patchCoordinates C hr) q)).2))).val = _
  rw [Homeomorph.symm_apply_apply]

theorem radialIsotopy_at_zero (x : ParentBoundary s) :
    radialIsotopy C hR hr hpos hlt (0, x) = (0, x) := by
  refine Prod.ext rfl ?_
  by_cases hx : x ∈ closedPatch C R
  · let q := (patchCoordinates C hr).symm ⟨x, hx⟩
    have he : (patchCoordinates C hr) q = ⟨x, hx⟩ := (patchCoordinates C hr).apply_symm_apply _
    have hv : ((patchCoordinates C hr) q).val = x := congrArg Subtype.val he
    rw [← hv, radialIsotopy_coordinates C hR hr hpos hlt]
    apply congrArg Subtype.val
    apply congrArg (patchCoordinates C hr)
    refine Prod.ext rfl (Subtype.ext ?_)
    change radialNormal s.delta R (timeScale lam 0) q.2.val = q.2.val
    simp [radialNormal, radialScale, radialCoeff, timeScale]
  · exact boundaryFamily_off C hR hr hpos hlt (p := (0, x)) hx

theorem radialIsotopy_normal_zero (u : unitInterval) (θ : loopCircle) :
    let z : NormalDisk R := ⟨0, mem_closedBall_self ((lt_trans C.ε_pos C.ε_lt).trans hR).le⟩
    radialIsotopy C hR hr hpos hlt (u, ((patchCoordinates C hr) (θ, z)).val) = (u, ((patchCoordinates C hr) (θ, z)).val) := by
  intro z
  refine Prod.ext rfl ?_
  rw [radialIsotopy_coordinates C hR hr hpos hlt]
  apply congrArg Subtype.val
  apply congrArg (patchCoordinates C hr)
  refine Prod.ext rfl (Subtype.ext ?_)
  change radialNormal s.delta R (timeScale lam u) 0 = 0
  simp [radialNormal]

theorem radialIsotopy_outer (u : unitInterval) (θ : loopCircle) (z : NormalDisk R)
    (hz : ‖z.val‖ = R) :
    radialIsotopy C hR hr hpos hlt (u, ((patchCoordinates C hr) (θ, z)).val) = (u, ((patchCoordinates C hr) (θ, z)).val) := by
  refine Prod.ext rfl ?_
  apply radialIsotopy_outside C hR hr hpos hlt
  intro hw
  exact (ne_of_lt ((patchCoordinates_mem_open C hr (θ, z)).1 hw)) hz

theorem radialIsotopy_negative (u : unitInterval) (x : ParentBoundary s)
    (hx : x.val ∈ PlacementContract.negativeFace (Q.sign s.d s.parent))
    (havoid : ∀ b ∈ closedPatch C R, b.val ∉ PlacementContract.negativeFace (Q.sign s.d s.parent)) :
    radialIsotopy C hR hr hpos hlt (u, x) = (u, x) := by
  refine Prod.ext rfl (radialIsotopy_outside C hR hr hpos hlt u x ?_)
  rintro ⟨p, hp, he⟩
  exact havoid x ⟨p, (show ‖p.2‖ < R from hp).le, he⟩ hx

/-- At the end of the isotopy the original parent mark agrees pointwise with the same
parameter compression used on the child side. -/
theorem radialIsotopy_mark (a : FiniteKinkPorts.OuterTorus s.count) :
    (radialIsotopy C hR hr hpos hlt (1, ⟨attach s a, attach_mem_boundary s a⟩)).2.val =
      attach s (compressMark lam hpos hlt a) := by
  obtain ⟨t, ht, hz, he⟩ := exists_zeroRead_mark C a
  let b := compressMark lam hpos hlt a
  obtain ⟨u, hu, hw, hread⟩ := exists_zeroRead_mark C b
  let z : NormalDisk R := ⟨(s.delta / normalRadius) • (a.2 : ℂ), mem_closedBall_zero_iff.mpr (hz.trans hR.le)⟩
  let w : NormalDisk R := ⟨(s.delta / normalRadius) • (b.2 : ℂ), mem_closedBall_zero_iff.mpr (hw.trans hR.le)⟩
  have ha : ((patchCoordinates C hr) ((t : loopCircle), z)).val = ⟨attach s a, attach_mem_boundary s a⟩ := by
    apply (isEmbedding_boundaryIn s).injective
    rw [boundaryIn_patchCoordinates C hr, he]
    exact (parentIn_attach s a).symm
  have hb : ((patchCoordinates C hr) ((u : loopCircle), w)).val = ⟨attach s b, attach_mem_boundary s b⟩ := by
    apply (isEmbedding_boundaryIn s).injective
    rw [boundaryIn_patchCoordinates C hr, hread]
    exact (parentIn_attach s b).symm
  have hphase : (t : loopCircle) = (u : loopCircle) := ht.trans hu.symm
  have hnormal : radialDiskAt (lt_trans C.ε_pos C.ε_lt) hR hpos hlt (1, z) = w := by
    apply Subtype.ext
    change radialNormal s.delta R (timeScale lam 1) z.val = w.val
    rw [radialNormal_inner hz, show timeScale lam 1 = lam by simp [timeScale]]
    exact smul_comm lam (s.delta / normalRadius) (a.2 : ℂ)
  rw [← ha, radialIsotopy_coordinates C hR hr hpos hlt, hphase, hnormal, hb]

end Poincare4D.B7Parent
