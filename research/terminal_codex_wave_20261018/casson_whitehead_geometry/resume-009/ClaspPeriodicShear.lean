import ClaspShearConsumer

/-! A second, endpoint-compatible construction. Unlike the full linearizing
cut shear, this actual map fixes both complete feet and descends through the
original fold. It is an ambient preprocessing, not the missing recognition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspRelativeCut DifferentialGeometry.Topology

def weight (t : unitInterval) : ℝ := min 1 (8*min (t:ℝ) (1-(t:ℝ)))
theorem weight_bounds (t : unitInterval) : 0≤weight t ∧ weight t≤1 := by
  have ht : 0≤(t:ℝ) ∧ (t:ℝ)≤1:=t.property
  exact ⟨le_min (by norm_num) (mul_nonneg (by norm_num) (le_min ht.1 (by linarith))),min_le_left _ _⟩

def retime (t : unitInterval) : unitInterval :=
  ⟨1/2+((t:ℝ)-1/2)*weight t,by
    have ht : 0≤(t:ℝ) ∧ (t:ℝ)≤1:=t.property
    have hw:=weight_bounds t
    constructor <;> nlinarith⟩

def middle : unitInterval := ⟨1/2,by norm_num⟩
@[simp] theorem retime_zero : retime 0=middle := by apply Subtype.ext; norm_num [retime,weight,middle]
@[simp] theorem retime_one : retime 1=middle := by apply Subtype.ext; norm_num [retime,weight,middle]

theorem continuous_retime : Continuous retime := by unfold retime weight; fun_prop

theorem retime_central (t : unitInterval) (hlo : 1/8≤(t:ℝ)) (hhi : (t:ℝ)≤7/8) : retime t=t := by
  have hw : weight t=1 := by
    rw [weight,min_eq_left]
    have hh : 1/8≤min (t:ℝ) (1-(t:ℝ)) := le_min hlo (by linarith)
    linarith
  apply Subtype.ext
  change 1/2+((t:ℝ)-1/2)*weight t=(t:ℝ)
  rw [hw]
  ring

theorem plane_middle (b : Bool) : plane b middle=Homeomorph.refl ℂ := by
  have hs : slope b middle=0 := by simp [slope,middle]
  have hr : raw (slope b middle)=Homeomorph.refl ℂ := by
    ext z
    simp [raw,hs]
  have hc := Homeomorph.radialCompactification_eq_refl_of_eq_refl
    (raw (slope b middle)) (raw_bound b middle) hr
  ext z
  rw [plane_apply,hc]
  exact frame.symm_apply_apply z

theorem sphereMap_middle (b : Bool) : sphereMap b middle=Homeomorph.refl Sphere := by
  apply Homeomorph.ext
  intro x
  change capChart.symm.conjugateMap (plane b middle) x=x
  by_cases hx : x∈capChart.symm.source
  · rw [capChart.symm.conjugateMap_of_mem _ hx,plane_middle]
    exact capChart.symm.left_inv hx
  · exact capChart.symm.conjugateMap_of_notMem _ hx

theorem bodyMap_middle (b : Bool) : bodyMap b middle=Homeomorph.refl RBody := by
  have he : closedBallHomeomorphExtension (sphereMap b middle)=Homeomorph.refl (closedBall (0:CocoreBall.E3) 1) := by
    rw [sphereMap_middle]
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (DifferentialGeometry.LocalDegree.sphereRadialExtension
      (toContinuousMap (Homeomorph.refl Sphere)) (x:CocoreBall.E3))=(x:CocoreBall.E3)
    by_cases hx : (x:CocoreBall.E3)=0
    · simp [hx]
    · rw [DifferentialGeometry.LocalDegree.sphereRadialExtension_apply_of_ne_zero _ hx]
      change ‖(x:CocoreBall.E3)‖ •
        (((homeomorphUnitSphereProd CocoreBall.E3) ⟨x,hx⟩).1:CocoreBall.E3)=_
      rw [homeomorphUnitSphereProd_apply_fst_coe,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  apply Homeomorph.ext
  intro p
  change (StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)).symm
    (closedBallHomeomorphExtension (sphereMap b middle)
      (StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num) p))=p
  rw [he]
  exact Homeomorph.symm_apply_apply _ p

/-- Fiberwise product construction used below with the already constructed
bodyMap. The abstraction prevents unfolding chosen cap maps during checking. -/
def retimedCut (f : unitInterval → RBody ≃ₜ RBody)
    (hf : Continuous (fun q : unitInterval × RBody => f q.1 q.2))
    (hi : Continuous (fun q : unitInterval × RBody => (f q.1).symm q.2)) :
    StandardSliceCut.CutSpace (1/2) ≃ₜ StandardSliceCut.CutSpace (1/2) where
  toFun q := (q.1,f (retime q.1) q.2)
  invFun q := (q.1,(f (retime q.1)).symm q.2)
  left_inv q := Prod.ext rfl ((f (retime q.1)).symm_apply_apply q.2)
  right_inv q := Prod.ext rfl ((f (retime q.1)).apply_symm_apply q.2)
  continuous_toFun := continuous_fst.prodMk
    (hf.comp ((continuous_retime.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (hi.comp ((continuous_retime.comp continuous_fst).prodMk continuous_snd))

def periodicCut (b : Bool) : StandardSliceCut.CutSpace (1/2) ≃ₜ StandardSliceCut.CutSpace (1/2) :=
  retimedCut (bodyMap b) (continuous_bodyMap b) (continuous_bodyMap_symm b)

theorem periodicCut_feet (b side : Bool) (p : RBody) :
    periodicCut b (StandardSliceCut.feet (1/2) side p)=StandardSliceCut.feet (1/2) side p := by
  apply Prod.ext
  · rfl
  · cases side
    · change bodyMap b (retime 0) p=p
      rw [retime_zero,bodyMap_middle]; rfl
    · change bodyMap b (retime 1) p=p
      rw [retime_one,bodyMap_middle]; rfl

theorem periodicCut_symm_feet (b side : Bool) (p : RBody) :
    (periodicCut b).symm (StandardSliceCut.feet (1/2) side p)=StandardSliceCut.feet (1/2) side p := by
  apply (periodicCut b).injective
  rw [Homeomorph.apply_symm_apply,periodicCut_feet]

theorem periodicCut_generator (b : Bool)
    (p : unitInterval × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    periodicCut b (actualGeneratorLift b p)=actualGeneratorLift b p := by
  apply Prod.ext
  · rfl
  · have hp : (actualGeneratorLift b p).2=domeBody (generatorDome b p.2) := by
      apply Subtype.ext
      exact StandardSliceCut.tubeBody_value _ _ _ _ p.2
    change bodyMap b (retime p.1) (actualGeneratorLift b p).2=(actualGeneratorLift b p).2
    rw [hp,bodyMap_domeBody]
    apply congrArg domeBody
    apply Subtype.ext
    exact plane_generator_fixed b (retime p.1) p.2

/-- The complete retained normal formula during the endpoint-compatible
straightening; this is an intermediate image, never the target definition. -/
def mixedNormal (b side : Bool) (p : Band side) : ℂ :=
  (1-weight (bandTime side p)) • tubeNormal b (orientedParameters (bandParameters side p))+
    weight (bandTime side p) • flatNormal b side p

theorem raw_retime (b : Bool) (t : unitInterval) (z : ℂ) :
    raw (slope b (retime t)) z=(1-weight t) • z+weight t • raw (slope b t) z := by
  apply Complex.ext <;> cases b <;> simp [raw,slope,retime,Complex.real_smul] <;> ring

theorem frame_mix (a : ℝ) (z w : ℂ) :
    frame ((1-a) • z+a • w)=(1-a) • frame z+a • frame w := by
  change (6:ℂ)*((1-a) • z+a • w-1/2)=(1-a) • ((6:ℂ)*(z-1/2))+a • ((6:ℂ)*(w-1/2))
  simp only [Complex.real_smul]
  push_cast
  ring

theorem raw_frame_retime_actual (b side : Bool) (p : Band side) :
    raw (slope b (retime (bandTime side p)))
      (frame (tubeNormal b (orientedParameters (bandParameters side p))))=
        frame (mixedNormal b side p) := by
  rw [raw_retime,raw_frame_actual,mixedNormal,frame_mix]

theorem mixed_frame_bound (b side : Bool) (p : Band side) : ‖frame (mixedNormal b side p)‖≤1 := by
  have hz:=actual_normal_bounds b (bandParameters side p)
  have hf:=flatNormal_bounds b side p
  have hw:=weight_bounds (bandTime side p)
  have h := (convex_closedBall (0:ℂ) 1)
    (mem_closedBall_zero_iff.mpr (frame_norm_le_of_bounds
      (tubeNormal b (orientedParameters (bandParameters side p))) hz.1 (hz.2.trans (by norm_num))))
    (mem_closedBall_zero_iff.mpr (frame_norm_le_of_bounds (flatNormal b side p) hf.1 hf.2))
    (show 0≤1-weight (bandTime side p) by linarith) hw.1 (by ring)
  rw [mixedNormal,frame_mix]
  exact mem_closedBall_zero_iff.mp h

theorem plane_retime_actual (b side : Bool) (p : Band side) :
    plane b (retime (bandTime side p)) (tubeNormal b (orientedParameters (bandParameters side p)))=
      mixedNormal b side p := by
  have hz:=actual_normal_bounds b (bandParameters side p)
  rw [plane_apply,(raw (slope b (retime (bandTime side p)))).radialCompactification_apply_of_norm_le
    (raw_bound b (retime (bandTime side p)))
    (frame_norm_le_of_bounds _ hz.1 (hz.2.trans (by norm_num)))
    (by rw [raw_frame_retime_actual]; exact mixed_frame_bound b side p),raw_frame_retime_actual]
  exact frame.symm_apply_apply _

def mixedDome (b side : Bool) (p : Band side) : Dome :=
  ⟨mixedNormal b side p,by
    rw [←plane_retime_actual]
    exact supported_preserves_dome _ (plane_support b (retime (bandTime side p))).1
      (actualDome b (bandParameters side p)).property⟩

def mixedBand (b side : Bool) (p : Band side) : StandardSliceCut.CutSpace (1/2) :=
  (bandTime side p,domeBody (mixedDome b side p))

/-- Complete image formula, including both endpoint disks and all normal rims. -/
theorem periodicCut_targetBand (b side : Bool) (p : Band side) :
    periodicCut b (targetBand b side p)=mixedBand b side p := by
  apply Prod.ext
  · rfl
  · change bodyMap b (retime (bandTime side p)) (targetBand b side p).2=_
    rw [targetBand_body,bodyMap_domeBody]
    apply congrArg domeBody
    apply Subtype.ext
    exact plane_retime_actual b side p

theorem periodicCut_central_band (b side : Bool) (p : Band side)
    (hlo : 1/8≤(bandTime side p:ℝ)) (hhi : (bandTime side p:ℝ)≤7/8) :
    periodicCut b (targetBand b side p)=straightBand b side p := by
  have hw : weight (bandTime side p)=1 := by
    rw [weight,min_eq_left]
    have hh : 1/8≤min (bandTime side p:ℝ) (1-(bandTime side p:ℝ)) := le_min hlo (by linarith)
    linarith
  rw [periodicCut_targetBand]
  apply Prod.ext
  · rfl
  · apply congrArg domeBody
    apply Subtype.ext
    change mixedNormal b side p=flatNormal b side p
    simp [mixedNormal,hw]

end Poincare4D.ClaspBandShear
