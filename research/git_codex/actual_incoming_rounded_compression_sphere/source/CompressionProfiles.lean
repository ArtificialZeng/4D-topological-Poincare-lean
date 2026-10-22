import CompressionClock

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionProfiles
open Set Metric Filter Topology
open scoped ContDiff

/-- The old cap coordinate has radius one at the original cap seam. -/
theorem capScale_seam : capScale*Real.sqrt (1-(1/2:ℝ)^2)=1 := by
  have hn:Real.sqrt (3:ℝ)≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show (1-(1/2:ℝ)^2)=3/4 by norm_num,Real.sqrt_div (by norm_num)]
  norm_num [capScale]

theorem compressionProfilesTarget_holds : compressionProfilesTarget := by
  intro ε δ hε _hsmall hδ hδπ
  let f:ℝ→ℝ:=fun h=>capScale*Real.sqrt (1-h^2)
  have hc:Continuous f := continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_id.pow 2)))
  have hO:IsOpen {h:ℝ | |f h-1|<ε/4} :=
    isOpen_lt ((hc.sub continuous_const).abs) continuous_const
  have hmem:(1/2:ℝ)∈{h:ℝ | |f h-1|<ε/4} := by
    change |capScale*Real.sqrt (1-(1/2:ℝ)^2)-1|<ε/4
    rw [capScale_seam,sub_self,abs_zero];positivity
  obtain ⟨η,hη,hsub⟩:=Metric.isOpen_iff.mp hO (1/2) hmem
  let q:=min η (1/4)/2
  have hq:0<q:=by dsimp [q];positivity
  have hqη:q<η:=by dsimp [q];have hh:=min_le_left η (1/4);linarith
  have hql:q≤1/8:=by dsimp [q];have hh:=min_le_right η (1/4);linarith
  let a₀:=1/2-q
  let b:=1/2-q/2
  have ha₀:0<a₀:=by dsimp [a₀];linarith
  have hb:0<b:=by dsimp [b];linarith
  have hbhalf:b<1/2:=by dsimp [b];linarith
  have ha₀b:a₀<b:=by dsimp [a₀,b];linarith
  have hmargin:∀ h:ℝ,a₀≤|h| → |h|≤b → |capScale*Real.sqrt (1-h^2)-1|<ε/4 := by
    intro h hlo hhi
    have ht:|h|∈ball (1/2:ℝ) η := by
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)]
      dsimp [a₀] at hlo
      linarith
    have hm:=hsub ht
    simpa only [mem_ofPred_eq,f,sq_abs] using hm
  let O:Set ℝ:={x | a₀<x ∧ phaseClock δ b (-x)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b x}
  have hOc:IsOpen O := (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt ((phaseClock_smooth δ b).continuous.comp continuous_neg) continuous_const).inter
      (isOpen_lt continuous_const (phaseClock_smooth δ b).continuous))
  have hbO:b∈O := by
    change a₀<b ∧ phaseClock δ b (-b)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b b
    rw [phaseClock_low δ hb le_rfl,phaseClock_high δ hb le_rfl]
    exact ⟨ha₀b,by linarith,by linarith⟩
  obtain ⟨ζ,hζ,hζO⟩:=Metric.isOpen_iff.mp hOc b hbO
  let a:=b-ζ/2
  have haO:a∈O := by
    apply hζO
    rw [mem_ball,Real.dist_eq]
    dsimp [a]
    rw [sub_sub_cancel_left,abs_neg,abs_of_pos (half_pos hζ)]
    exact half_lt_self hζ
  have ha₀a:a₀<a:=haO.1
  have hab:a<b:=by dsimp [a];linarith
  have ha:0<a:=ha₀.trans ha₀a
  refine ⟨a,b,ha,hab,hbhalf,phaseClock_smooth δ b,radialProfile_smooth hab hbhalf,
    radialProfile_pos hab hbhalf,(fun h hh=>phaseClock_low δ hb hh),
    (fun h hh=>phaseClock_high δ hb hh),
    (fun h hh=>phaseClock_deriv_pos hδπ hb hh),haO.2.1,haO.2.2,
    (fun h hh=>radialProfile_outer hab hh),(fun h hh=>radialProfile_inner hab hh),?_⟩
  intro h hh
  have hr:0<Real.sqrt (1-h^2):=radius_pos hbhalf hh
  by_cases hha:|h|≤a
  · rw [radialProfile_inner hab hha,inv_mul_cancel₀ hr.ne',sub_self,abs_zero]
    positivity
  · have hm:=hmargin h (by linarith [lt_of_not_ge hha]) hh
    obtain ⟨hc0,hc1⟩:=middleCutoff_bounds a b h
    have heq:radialProfile a b h*Real.sqrt (1-h^2)-1=
        (1-middleCutoff a b h)*(capScale*Real.sqrt (1-h^2)-1) := by
      unfold radialProfile
      calc ((1-middleCutoff a b h)*capScale+middleCutoff a b h*(Real.sqrt (1-h^2))⁻¹)*Real.sqrt (1-h^2)-1
          = (1-middleCutoff a b h)*(capScale*Real.sqrt (1-h^2))+
            middleCutoff a b h*((Real.sqrt (1-h^2))⁻¹*Real.sqrt (1-h^2))-1 := by ring
        _ = (1-middleCutoff a b h)*(capScale*Real.sqrt (1-h^2)-1) := by
          rw [inv_mul_cancel₀ hr.ne'];ring
    rw [heq,abs_mul,abs_of_nonneg (by linarith:0≤1-middleCutoff a b h)]
    calc (1-middleCutoff a b h)*|capScale*Real.sqrt (1-h^2)-1|
        ≤ 1*|capScale*Real.sqrt (1-h^2)-1| := by gcongr;linarith
      _ < ε/4 := by simpa using hm
end Poincare4D.ActualRoundedCompressionProfiles
#print axioms Poincare4D.ActualRoundedCompressionProfiles.compressionProfilesTarget_holds
