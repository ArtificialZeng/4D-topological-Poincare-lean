import OriginalChartCrossingTrack
import SameChartRadialShellField

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff

namespace Poincare4D.ActualRadialBoundaryTrackAgreement
open ActualCriticalSurgeryComplement ActualCriticalShellField

section Basic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original local track in physical height time, not normalized time. -/
def physicalSplitTrack (p : E × F) (t : ℝ) : E × F :=
  (Real.sqrt (‖p.1‖^2-t) • direction p.1,
   Real.sqrt (‖p.2‖^2+t) • direction p.2)

theorem physicalSplitTrack_eq_normalized {h : ℝ} (hh : 0<h) (p : E×F) (t : ℝ) :
    physicalSplitTrack p t = splitCrossingTrack h (t/(3*h/2)) p := by
  have he : 3*h*(t/(3*h/2))/2=t := by field_simp
  simp only [physicalSplitTrack,splitCrossingTrack,he]

theorem physical_time_normalized_mem {h t : ℝ} (hh : 0<h)
    (ht : t∈Icc (0:ℝ) (3*h/2)) : t/(3*h/2)∈Icc (0:ℝ) 1 := by
  have hT : 0<3*h/2 := by positivity
  exact ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem physicalSplitTrack_args_pos {h ρ L t : ℝ} (hh : 0<h)
    {p : E×F} (hp : p∈incomingSet h ρ L) (ht : t∈Icc (0:ℝ) (3*h/2)) :
    0<‖p.1‖^2-t ∧ 0<‖p.2‖^2+t := by
  constructor <;> nlinarith [hp.1,hp.2.1,ht.1,ht.2,sq_nonneg ρ]

theorem physicalSplitTrack_norms_sq {h ρ L t : ℝ} (hh : 0<h)
    {p : E×F} (hp : p∈incomingSet h ρ L) (ht : t∈Icc (0:ℝ) (3*h/2)) :
    ‖(physicalSplitTrack p t).1‖^2=‖p.1‖^2-t ∧
      ‖(physicalSplitTrack p t).2‖^2=‖p.2‖^2+t := by
  have hp0 := incoming_norms_pos hh hp
  have ha := physicalSplitTrack_args_pos hh hp ht
  constructor
  · rw [physicalSplitTrack,norm_smul_direction hp0.1 (Real.sqrt_nonneg _),Real.sq_sqrt ha.1.le]
  · rw [physicalSplitTrack,norm_smul_direction hp0.2 (Real.sqrt_nonneg _),Real.sq_sqrt ha.2.le]

end Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The model track solves the actual split radial vector field. -/
theorem hasDerivAt_physicalSplitTrack
    {h ρ L t : ℝ} (hh : 0<h) {p : E×F}
    (hp : p∈incomingSet h ρ L) (ht : t∈Icc (0:ℝ) (3*h/2)) :
    HasDerivAt (physicalSplitTrack p) (radialField (physicalSplitTrack p t)) t := by
  have ha := physicalSplitTrack_args_pos hh hp ht
  have hn := physicalSplitTrack_norms_sq hh hp ht
  have hu : HasDerivAt (fun s:ℝ => Real.sqrt (‖p.1‖^2-s) • direction p.1)
      ((-1/(2*Real.sqrt (‖p.1‖^2-t))) • direction p.1) t := by
    simpa only [Pi.sub_apply,id_eq,zero_sub] using
      (((hasDerivAt_const t (‖p.1‖^2)).sub (hasDerivAt_id t)).sqrt ha.1.ne').smul_const
        (direction p.1)
  have hv : HasDerivAt (fun s:ℝ => Real.sqrt (‖p.2‖^2+s) • direction p.2)
      ((1/(2*Real.sqrt (‖p.2‖^2+t))) • direction p.2) t := by
    simpa only [Pi.add_apply,id_eq,zero_add] using
      (((hasDerivAt_const t (‖p.2‖^2)).add (hasDerivAt_id t)).sqrt ha.2.ne').smul_const
        (direction p.2)
  have hucoef : -(2*(‖p.1‖^2-t))⁻¹ * Real.sqrt (‖p.1‖^2-t) =
      -1/(2*Real.sqrt (‖p.1‖^2-t)) := by
    field_simp [(Real.sqrt_pos.mpr ha.1).ne',ha.1.ne']
    nlinarith [Real.sq_sqrt ha.1.le]
  have hvcoef : (2*(‖p.2‖^2+t))⁻¹ * Real.sqrt (‖p.2‖^2+t) =
      1/(2*Real.sqrt (‖p.2‖^2+t)) := by
    field_simp [(Real.sqrt_pos.mpr ha.2).ne',ha.2.ne']
    nlinarith [Real.sq_sqrt ha.2.le]
  convert hu.prodMk hv using 1
  · rfl
  · apply Prod.ext
    · change -(2*‖(physicalSplitTrack p t).1‖^2)⁻¹ • (physicalSplitTrack p t).1 = _
      rw [hn.1]
      change -(2*(‖p.1‖^2-t))⁻¹ • (Real.sqrt (‖p.1‖^2-t) • direction p.1) = _
      rw [smul_smul,hucoef]
    · change (2*‖(physicalSplitTrack p t).2‖^2)⁻¹ • (physicalSplitTrack p t).2 = _
      rw [hn.2]
      change (2*(‖p.2‖^2+t))⁻¹ • (Real.sqrt (‖p.2‖^2+t) • direction p.2) = _
      rw [smul_smul,hvcoef]

end Poincare4D.ActualRadialBoundaryTrackAgreement
