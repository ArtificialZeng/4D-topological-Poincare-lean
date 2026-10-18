import ClaspAnnularPlacement

/-! Literal source-to-mixed-band equations in the original physical S3. The
placement is an explicit local formula, not a global sphere homeomorphism.
Its opposite-half foot obstruction is proved on actual frozen source points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.ClaspSimultaneousPlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut ClaspSourcePlacement

/-- Undo precisely the original signed interchange, including both conjugations. -/
def unsigned (b side : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  if side then KinkyPlumbing.signedSwap b p else p

theorem unsigned_smul (b side : Bool) (r : ℝ) (p : ℂ × ℂ) :
    unsigned b side (r • p)=r • unsigned b side p := by
  cases side
  · rfl
  · exact (KinkyPlumbing.signedSwap b).map_smul r p

theorem unsigned_signedAxis (b side : Bool) (q : Circle) (n : ℂ) :
    unsigned b side (if side then KinkyPlumbing.signedSwap b ((q:ℂ),n)
      else ((q:ℂ),n))=((q:ℂ),n) := by
  cases side
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive b _

def axisRead (p : ℂ × ℂ) : ℂ × ℂ :=
  (‖p.1‖⁻¹ • p.1,(2/25:ℝ) • (‖p.1‖⁻¹ • p.2))

theorem axisRead_scaled (r : ℝ) (hr : 0<r) (q : Circle) (v : ℂ) :
    axisRead (r • ((q:ℂ),(25/2:ℂ)*v))=((q:ℂ),v) := by
  have hn : ‖r • (q:ℂ)‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Circle.norm_coe,mul_one]
  apply Prod.ext
  · change ‖r • (q:ℂ)‖⁻¹ • (r • (q:ℂ))=(q:ℂ)
    rw [hn,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · change (2/25:ℝ) • (‖r • (q:ℂ)‖⁻¹ • (r • ((25/2:ℂ)*v)))=v
    rw [hn]
    have hh : r⁻¹ • (r • ((25/2:ℂ)*v))=(25/2:ℂ)*v := by
      rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    rw [hh,Complex.real_smul]
    norm_num
    ring

def readAnnular (p : ℂ × ℂ) : ℝ × ℂ :=
  ((1+p.2.re)*p.1.re,⟨(1+p.2.re)*p.1.im,p.2.im⟩)

def sourceRead (b side : Bool) (p : ClosedCrossBall.E4) : ℝ × ℂ :=
  readAnnular (axisRead (unsigned b side (ClosedCrossBall.coordinates.symm p)))

def physicalPlacement (b side : Bool) (p : ClosedCrossBall.E4) : ℝ × ℂ :=
  placement b side (sourceRead b side p)

theorem normalizedBand_ne_zero (b side : Bool) (p : Band side) :
    normalizedBand b side p≠0 := by
  intro h
  have hh := congrArg (unsigned b side) h
  have hu : unsigned b side (normalizedBand b side p)=
      ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ)) := unsigned_signedAxis b side _ _
  rw [hu] at hh
  have hz : unsigned b side 0=0 := by cases side <;> simp [unsigned]
  rw [hz] at hh
  have he := congrArg (fun z : ℂ × ℂ => ‖z.1‖) hh
  norm_num only [Circle.norm_coe,Prod.fst_zero,norm_zero] at he

theorem sourceRead_normalizedBand (b side : Bool) (p : Band side) :
    sourceRead b side
      (‖ClosedCrossBall.coordinates (normalizedBand b side p)‖⁻¹ •
        ClosedCrossBall.coordinates (normalizedBand b side p))=
      annular (bandParameters side p) := by
  have hn := ClosedCrossBall.norm_coordinates_pos (normalizedBand_ne_zero b side p)
  unfold sourceRead
  rw [ClosedCrossBall.coordinates_symm_smul,Homeomorph.symm_apply_apply,unsigned_smul]
  have hu : unsigned b side (normalizedBand b side p)=
      ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ)) := unsigned_signedAxis b side _ _
  rw [hu,axisRead_scaled _ (inv_pos.mpr hn)]
  apply Prod.ext
  · simp [readAnnular,annular,base,radial,bandParameters]
  · apply Complex.ext <;> simp [readAnnular,annular,base,radial,bandParameters]

/-- Both ORIGINAL signed cross-sphere whole bands are sent to the SAME frozen
mixedBand formula. This equation includes all normal centers, rims and ends.
It is a local formula only; no foot-compatible ambient extension is asserted. -/
theorem original_physical_band_placement (b side : Bool) (p : Band side) :
    physicalPlacement b side
      (boundaryMap ⟨originalBallBand b side p,originalBallBand_sphere b side p⟩)=
      (((ClaspBandShear.mixedBand b side p).1:ℝ),
        ((ClaspBandShear.mixedBand b side p).2.val).2) := by
  unfold physicalPlacement
  rw [boundaryMap_originalBand,sourceRead_normalizedBand]
  exact placement_mixedBand b side p

/-- A uniform whole-disk constraint. It immediately rules out extending this
unchanged band formula over an entire foot containing the generator disk. -/
theorem placement_real_lower (b side : Bool) (p : Torus) :
    37/100≤(placement b side (annular p)).2.re := by
  have h:=abs_le.mp (base_im_bound p)
  change 37/100≤1/2+(base p).im/8
  linarith

def cocoreCenter : ActualParentKirbyBridge.Cocore :=
  (⟨0,by norm_num⟩,⟨0,by norm_num [GlobalSelfPlumbing.normalRadius]⟩)

theorem commonFootPhase_zero : commonFootPhase cocoreCenter.1=(-1:Circle) := by
  apply Subtype.ext
  rw [commonFootPhase_formula]
  apply Complex.ext <;> norm_num [cocoreCenter,footValue,footScale]

/-- The most direct extension of the annular formula already leaves the cut
interval at the center of the first WHOLE original foot. This is a failure
of this attempted formula, not a disproof of relative recognition. -/
theorem first_foot_time_obstruction (b : Bool) :
    (placement b false (readAnnular (axisRead (normalizedFoot b false cocoreCenter)))).1=
      -(3/4:ℝ) := by
  have hq:=commonFootPhase_zero
  have he : normalizedFoot b false cocoreCenter=((-1:ℂ),0) := by
    change ((commonFootPhase cocoreCenter.1:ℂ),(cocoreCenter.2:ℂ))=((-1:ℂ),0)
    rw [hq]
    rfl
  rw [he]
  norm_num [placement,place,readAnnular,axisRead,sideValue]

end Poincare4D.ClaspSimultaneousPlacement
