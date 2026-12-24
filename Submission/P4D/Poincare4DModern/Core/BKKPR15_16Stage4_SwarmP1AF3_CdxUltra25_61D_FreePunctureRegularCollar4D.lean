import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60D_FreePunctureFramedCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The free collar has a local smooth inverse of full rank in four
dimensions. This supplies the regularity needed for annular gluing at
its own exact rim, without identifying that rim with the initial finger. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

local instance : Fact (Module.finrank ℝ (Euc 2) = 1 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

def cdxUltra25_freeCollarParam4 (p q : BoundaryS1) (z : Euc4) : Euc4 :=
  cdxUltra25_freeCollarParam p q (euc4ToEuc2Prod z)

/-- Euclidean extension of the stereographic coordinate, smooth on the
complement of the pole's affine tangent hyperplane. -/
def cdxUltra25_freeStereoCoord (p : BoundaryS1) (x : Euc2) : Euc 1 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere p)).repr (stereoToFun p.1 x)

theorem cdxUltra25_freeStereoCoord_eq (p x : BoundaryS1) :
    cdxUltra25_freeStereoCoord p x.1 = stereographic' 1 p x := rfl

theorem cdxUltra25_freeStereoCoord_smoothAt (p x : BoundaryS1) (hx : x ≠ p) :
    ContDiffAt ℝ ∞ (cdxUltra25_freeStereoCoord p) x.1 := by
  have hne : innerSL ℝ p.1 x.1 ≠ (1:ℝ) := by
    intro he
    exact hx (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp p.2) (mem_sphere_zero_iff_norm.mp x.2)).mp he).symm)
  unfold cdxUltra25_freeStereoCoord
  exact ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere p)).repr.contDiff.contDiffAt).comp x.1
    (contDiffOn_stereoToFun.contDiffAt
      (((isOpen_ne : IsOpen {a : ℝ | a ≠ 1}).preimage (innerSL ℝ p.1).continuous).mem_nhds hne))

def cdxUltra25_freeCollarInv4 (p q : BoundaryS1) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (WithLp.toLp 2 ![
      cdxUltra25_freeStereoCoord p (torusThickInvTheta z) 0,
      cdxUltra25_freeStereoCoord q (torusThickInvPhi z) 0],
    torusThickInvV z)

theorem cdxUltra25_freeCollarParam4_smooth (p q : BoundaryS1) :
    ContDiff ℝ ∞ (cdxUltra25_freeCollarParam4 p q) :=
  (cdxUltra25_freeCollarParam_smooth p q).comp
    euc4ToEuc2Prod_contDiff

/-- The inverse identity holds on an open thickened coordinate box,
not just on the closed normal disk. -/
theorem cdxUltra25_freeCollarInv4_left (p q : BoundaryS1) (z : Euc4)
    (hn : ‖euc4SndCLM z‖ < 5/4) :
    cdxUltra25_freeCollarInv4 p q (cdxUltra25_freeCollarParam4 p q z) = z := by
  let a := (euc4ToEuc2Prod z).1
  let n := (euc4ToEuc2Prod z).2
  let s := cdxUltra25_productStereo p q a
  have hnt (i : Fin 2) : |n i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n i).trans_lt hn).trans (by norm_num)
  obtain ⟨h1,h2,h3,h4⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp s.1.2) (mem_sphere_zero_iff_norm.mp s.2.2) (hnt 0) (hnt 1)
  change cdxUltra25_freeCollarInv4 p q (torusThickMap s.1.1 s.2.1 n) = z
  unfold cdxUltra25_freeCollarInv4
  rw [h1,h2,h3,cdxUltra25_freeStereoCoord_eq,cdxUltra25_freeStereoCoord_eq]
  dsimp only [s,cdxUltra25_productStereo]
  rw [(stereographic' 1 p).right_inv (by simp),(stereographic' 1 q).right_inv (by simp)]
  have ha : (WithLp.toLp 2 ![(WithLp.toLp 2 ![a 0] : Euc 1) 0,
      (WithLp.toLp 2 ![a 1] : Euc 1) 0] : Euc2) = a := by ext i; fin_cases i <;> rfl
  rw [ha]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- Nonsingularity of the actual four-dimensional annular coordinates
on a neighborhood of the entire normal disk. -/
theorem cdxUltra25_freeCollarParam4_regular (p q : BoundaryS1) (z : Euc4)
    (hn : ‖euc4SndCLM z‖ < 5/4) :
    Bijective (fderiv ℝ (cdxUltra25_freeCollarParam4 p q) z) := by
  let a := (euc4ToEuc2Prod z).1
  let n := (euc4ToEuc2Prod z).2
  let s := cdxUltra25_productStereo p q a
  let y := cdxUltra25_freeCollarParam4 p q z
  have hnt (i : Fin 2) : |n i| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n i).trans_lt hn).trans (by norm_num)
  obtain ⟨h1,h2,h3,h4⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp s.1.2) (mem_sphere_zero_iff_norm.mp s.2.2) (hnt 0) (hnt 1)
  have hy : y ∈ torusThickOpenDom := h4
  have hθ : torusThickInvTheta y = s.1.1 := h1
  have hφ : torusThickInvPhi y = s.2.1 := h2
  have hInv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy)
  have hS := cdxUltra25_productStereo_avoids_poles p q a
  have hp : ContDiffAt ℝ ∞ (fun w : Euc4 => cdxUltra25_freeStereoCoord p (torusThickInvTheta w) 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 1)).contDiff.contDiffAt.comp y
      (((hθ.symm ▸ cdxUltra25_freeStereoCoord_smoothAt p s.1 hS.1) :
        ContDiffAt ℝ ∞ (cdxUltra25_freeStereoCoord p) (torusThickInvTheta y)).comp y hInv.fst)
  have hq : ContDiffAt ℝ ∞ (fun w : Euc4 => cdxUltra25_freeStereoCoord q (torusThickInvPhi w) 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 1)).contDiff.contDiffAt.comp y
      (((hφ.symm ▸ cdxUltra25_freeStereoCoord_smoothAt q s.2 hS.2) :
        ContDiffAt ℝ ∞ (cdxUltra25_freeStereoCoord q) (torusThickInvPhi y)).comp y hInv.snd.fst)
  have he : ContDiffAt ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![
      cdxUltra25_freeStereoCoord p (torusThickInvTheta w) 0,
      cdxUltra25_freeStereoCoord q (torusThickInvPhi w) 0] : Euc2)) y := by
    apply PiLp.contDiff_toLp.contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i; fin_cases i
    · exact hp
    · exact hq
  have hG : ContDiffAt ℝ ∞ (cdxUltra25_freeCollarInv4 p q) y :=
    contDiff_euc2ProdToEuc4.contDiffAt.comp y (he.prodMk hInv.snd.snd)
  have hU : IsOpen {w : Euc4 | ‖euc4SndCLM w‖ < 5/4} :=
    isOpen_lt euc4SndCLM.continuous.norm continuous_const
  have hL : cdxUltra25_freeCollarInv4 p q ∘ cdxUltra25_freeCollarParam4 p q =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hn] with w hw
    exact cdxUltra25_freeCollarInv4_left p q w hw
  exact bijective_fderiv_of_local_leftInverse_A3
    ((cdxUltra25_freeCollarParam4_smooth p q).differentiable (by simp) z)
    (hG.differentiableAt (by simp)) hL

section Actual
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

/-- Full rank of the four-dimensional collar in the actual corner
coordinates. Its domain is the whole framed annulus, including both
boundary levels and the full normal disk. -/
theorem cdxUltra25_freeSweepCollar_regular
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) (t R : ℝ)
    (p q : BoundaryS1)
    (hF : ∀ z ∈ cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R),
      Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z))
    (z : Euc4) (hz : euc4ToEuc2Prod z ∈ cdxUltra25_freeCollarDom R) :
    Bijective (fderiv ℝ
      (cdxUltra25_freeSweepCoord C α v t ∘ cdxUltra25_freeCollarParam4 p q) z) := by
  have hn : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
  have hP := (cdxUltra25_freeCollarParam_mem p q R (euc4ToEuc2Prod z) hz.2.2).2 hz.1
  have hA : cdxUltra25_freeCollarParam4 p q z ∈
      cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) := hP
  have hBij := hF _ hA
  have hD : DifferentiableAt ℝ (cdxUltra25_freeSweepCoord C α v t)
      (cdxUltra25_freeCollarParam4 p q z) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hBij
    have he : (0:Euc4) = euc2ProdToEuc4 (torusBaseE0,0) := hBij.1 (by simp)
    have hnz := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) he
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hnz
    change euc4FstCLM (0:Euc4) = torusBaseE0 at hnz
    rw [map_zero] at hnz
    have he0 := congrArg (fun u : Euc2 => ‖u‖) hnz
    rw [norm_zero,norm_torusBaseE0] at he0
    norm_num at he0
  rw [fderiv_comp z hD ((cdxUltra25_freeCollarParam4_smooth p q).differentiable (by simp) z)]
  exact hBij.comp (cdxUltra25_freeCollarParam4_regular p q z (hn.trans_lt (by norm_num)))

end Actual
#print axioms cdxUltra25_freeStereoCoord_eq
#print axioms cdxUltra25_freeStereoCoord_smoothAt
#print axioms cdxUltra25_freeCollarParam4_smooth
#print axioms cdxUltra25_freeCollarInv4_left
#print axioms cdxUltra25_freeCollarParam4_regular
#print axioms cdxUltra25_freeSweepCollar_regular
end Poincare4DModern.Core
