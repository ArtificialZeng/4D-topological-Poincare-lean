import B7OffSeamChild
import B7OffSeamChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower rootMark RootTorus)
open GlobalSelfPlumbing (Ambient)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression
open B7Thinning B7BBranch B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam)
open B7FullRim (placedRadius shift collar_shift eq_shift_of_collar)
open B7SectorSplice (Scale Fits tube formula lift)
open SSRimCharts (forwardNormal)
open SSLeafCrossing (crossingSrc crossingPatch crossing_source crossingSrc_model)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)

variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
variable {P : Scale} {η : ℝ}

/-- The exact chart coordinate on the whole open source-child room when the
chosen unadjusted lift lies in the indicated literal phase window. -/
theorem child_collar_read (x : Stage (OldChild h41 G pin a) 2) {q : Ambient} {τ : ℝ}
    (hq : q ∈ strictStrip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a))
    (hτ : q ∈ phaseWindow τ) (he : unadjusted h41 G pin a x = (oldHost a).Γ q) :
    let y := B7GraftSource.into Q (ChildTree h41 G pin) a 2 x
    y ∈ rootRoom h41 G pin a τ ∧
      oldCoordinates a τ (oldMap h41 G pin y) =
        compressCoord (stripHeight h41 G pin a) (half Q a) q := by
  dsimp only
  have hcoord := childStrip_coordinates h41 G pin a hq hτ
  dsimp only at hcoord
  have h := old_child_strip h41 G pin a x ⟨hq.1,hq.2.1.le,hq.2.2⟩ he
  constructor
  · change oldMap h41 G pin _ ∈ (crossingPatch (oldHost a) τ).half.source
    rw [h,crossing_source]
    exact ⟨_,hcoord.1,rfl⟩
  · rw [h,oldCoordinates_apply a τ hcoord.1]

/-- Comparison with the isotropic plateau keeps the two real depth/radius
conditions and the complete complex angular condition distinct. -/
theorem child_affine_compare (F : Fits P C' (oldHost a) (placedRadius a) η)
    (x : Stage (OldChild h41 G pin a) 2) {q u : Ambient}
    (hq : q ∈ tube C' η)
    (hb : P.b ≤ ‖forwardNormal (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta q‖)
    (hu : u ∈ strictStrip (originalPortSeam Q 2 a).delta (stripHeight h41 G pin a))
    (hj : unadjusted h41 G pin a x = (oldHost a).Γ u)
    (hx : C'.Γ q = B7GraftSource.into Q (ChildTree h41 G pin) a 2 x) :
    let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
    let k := scale (stripHeight h41 G pin a) (half Q a) u.1.im
    let R := placedRadius a + P.lam * (‖q.2‖ - delta)
    formula C' (oldHost a) P (placedRadius a) η (C'.Γ q) = oldMap h41 G pin (C'.Γ q) ↔
      ∃ j : ℤ, u.1.re = q.1.re + j ∧ u.1.im = P.lam * q.1.im ∧
        k * ‖u.2‖ = R ∧ k • u.2 = (R / ‖q.2‖) • q.2 := by
  dsimp only
  let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
  let r := placedRadius a
  let k := scale (stripHeight h41 G pin a) (half Q a) u.1.im
  let R := r + P.lam * (‖q.2‖ - delta)
  let z := lift P delta r q
  let v := compressCoord (stripHeight h41 G pin a) (half Q a) u
  have h1 := old_child_strip h41 G pin a x ⟨hu.1,hu.2.1.le,hu.2.2⟩ hj
  have hOld : oldMap h41 G pin (C'.Γ q) = (oldHost a).Γ v := (congrArg (oldMap h41 G pin) hx).trans h1
  rw [B7SectorSplice.formula_rep C' (oldHost a) F hq,hOld]
  have hz := B7SectorSplice.lift_mem C' (oldHost a) F hq
  have hv := childStrip_coordinates h41 G pin a hu (B7SectorSplice.mem_own_phase u)
  dsimp only at hv
  have hp := (crossingSrc_model (oldHost a) u.1.re hv.1).1
  have hc := affine_coordinates h41 G pin a C' F hq hb
  dsimp only at hc
  have hZphase : z.1.re = q.1.re := hc.1
  have hZdepth : z.1.im = P.lam * q.1.im := hc.2.1
  have hnorm : z.2 = (R / ‖q.2‖) • q.2 := by
    change (lift P delta r q).2 = _
    rw [B7SectorSplice.lift_far hb]
  constructor
  · intro he
    obtain ⟨j,hs⟩ := eq_shift_of_collar (oldHost a) hz hp he
    have hphase := congrArg (fun p : Ambient => p.1.re) hs
    have hdepth := congrArg (fun p : Ambient => p.1.im) hs
    have hvec := congrArg Prod.snd hs
    have hρ := congrArg (fun p : Ambient => ‖p.2‖) hs
    refine ⟨j,?_,?_,?_,?_⟩
    · change u.1.re = (z.1 + (j : ℂ)).re at hphase
      simpa only [Complex.add_re,Complex.intCast_re,hZphase] using hphase
    · change u.1.im = (z.1 + (j : ℂ)).im at hdepth
      simpa only [Complex.add_im,Complex.intCast_im,add_zero,hZdepth] using hdepth
    · exact hv.2.2.2.2.symm.trans (hρ.trans hc.2.2)
    · exact hvec.trans hnorm
  · rintro ⟨j,hphase,hdepth,_,hvec⟩
    have hs : v = shift j z := by
      apply Prod.ext
      · apply Complex.ext
        · change u.1.re = (z.1 + (j : ℂ)).re
          simpa only [Complex.add_re,Complex.intCast_re,hZphase] using hphase
        · change u.1.im = (z.1 + (j : ℂ)).im
          simpa only [Complex.add_im,Complex.intCast_im,add_zero,hZdepth] using hdepth
      · exact hvec.trans hnorm.symm
    rw [hs,collar_shift (oldHost a) hz]

/-- The native child compression has an anisotropic smooth inverse in its
actual unadjusted coordinates, on the range where the depth scale is positive. -/
theorem compression_smooth_rank {h lam : ℝ} {q : Ambient}
    (hk : 0 < scale h lam q.1.im) :
    ContDiffAt ℝ ∞ (compressCoord h lam) q ∧
      Injective (fderiv ℝ (compressCoord h lam) q) := by
  let k := fun z : Ambient => scale h lam z.1.im
  let f := compressCoord h lam
  let g := fun z : Ambient => (z.1, (k z)⁻¹ • z.2)
  have hkdiff : ContDiff ℝ ∞ k := by
    change ContDiff ℝ ∞ (fun z : Ambient => lam + (1-lam) * z.1.im / h)
    have h := Complex.imCLM.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Ambient → ℂ))
    exact contDiff_const.add ((contDiff_const.mul h).div_const _)
  have hf : ContDiffAt ℝ ∞ f q :=
    (contDiff_fst.prodMk (hkdiff.smul contDiff_snd)).contDiffAt
  have hk' : k (f q) ≠ 0 := hk.ne'
  have hg : ContDiffAt ℝ ∞ g (f q) :=
    contDiffAt_fst.prodMk ((hkdiff.contDiffAt.inv hk').smul contDiffAt_snd)
  have he : g ∘ f =ᶠ[𝓝 q] id := by
    filter_upwards [hkdiff.continuous.continuousAt.eventually (eventually_ne_nhds hk.ne')] with y hy
    change (y.1, (k y)⁻¹ • (k y • y.2)) = y
    rw [smul_smul,inv_mul_cancel₀ hy,one_smul]
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he.symm
  have hD := hd.fderiv
  rw [fderiv_id] at hD
  refine ⟨hf,?_⟩
  intro a b hab
  have h := congrArg (fderiv ℝ g (f q)) hab
  change ((fderiv ℝ g (f q)).comp (fderiv ℝ f q)) a =
    ((fderiv ℝ g (f q)).comp (fderiv ℝ f q)) b at h
  rw [← hD] at h
  exact h

end Poincare4D.B7OffSeam
