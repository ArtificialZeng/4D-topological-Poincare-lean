import OutsideSheetParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

 theorem chart_representative {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) (p : domain n b) :
    ∃ q : FiniteKinkPorts.Outside n,
      chart sign b c p = FiniteKinkPlumbing.outsideInclusion sign q ∧
      ((q.1:ℂ),(q.2:ℂ)) = physical n b c (raw p.val) :=
  ⟨representative n b c (parameters n b p),rfl,representative_physical n b c p⟩

theorem chart_boundary_iff {n : ℕ} (sign : Fin n → Bool) (b : Bool) (c : ℝ) (p : domain n b) :
    chart sign b c p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val = 0 := by
  change FiniteKinkPlumbing.outsideInclusion sign (representative n b c (parameters n b p)) ∈ _ ↔ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
  cases b
  · change ‖Complex.equivRealProdCLM.symm p.val.2.2‖ = _ ∨
      ‖(radialWindow normalRadius (normalRadius/2) (by norm_num) c (parameters n false p).1 : ℂ)‖ = _ ↔ _
    rw [norm_radialWindow]
    have hb : ‖Complex.equivRealProdCLM.symm p.val.2.2‖ < FiniteKinkPorts.outerRadius n := p.property.2.2.1
    change _ ∨ normalRadius-p.val.1.val = normalRadius ↔ _
    constructor
    · rintro (h|h) <;> linarith
    · intro h; exact Or.inr (by rw [h,sub_zero])
  · change ‖(radialWindow (FiniteKinkPorts.outerRadius n) 1
      (ActualFiniteOuterCornerPS.one_le_outerRadius n) c (parameters n true p).1 : ℂ)‖ = _ ∨
      ‖Complex.equivRealProdCLM.symm p.val.2.2‖ = _ ↔ _
    rw [norm_radialWindow]
    have hb : ‖Complex.equivRealProdCLM.symm p.val.2.2‖ < normalRadius := mem_ball_zero_iff.mp p.property.2.2
    change FiniteKinkPorts.outerRadius n-p.val.1.val = _ ∨ _ ↔ _
    constructor
    · rintro (h|h) <;> linarith
    · intro h; exact Or.inl (by rw [h,sub_zero])

theorem sheet_coverage {n : ℕ} (sign : Fin n → Bool) (b : Bool) (q : FiniteKinkPorts.Outside n)
    (hq : onSheet b q) : ∃ (c : ℝ) (p : domain n b),
      chart sign b c p = FiniteKinkPlumbing.outsideInclusion sign q ∧
      p.val.1.val = 0 ∧ p.val.2.1 = 0 := by
  cases b
  · obtain ⟨c,hc⟩ := exists_radiusWindow_center normalRadius (by norm_num)
      ⟨q.2.val,mem_sphere_zero_iff_norm.mpr hq.2⟩
    let s : Source n false := ((⟨0,le_rfl,by norm_num [width,normalRadius]⟩,zeroAngle),⟨q.1.val,hq.1⟩)
    refine ⟨c,(parameters n false).symm s,?_,rfl,rfl⟩
    change sourceChart sign false c (parameters n false ((parameters n false).symm s)) = _
    rw [Homeomorph.apply_symm_apply]
    apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
    refine Prod.ext (Subtype.ext rfl) ?_
    apply Subtype.ext
    have he := congrArg (fun z : sphere (0:ℂ) normalRadius => (z:ℂ)) hc
    rw [radiusWindow_zero] at he
    simpa only [representative,s,radialWindow,sub_zero,Prod.fst,Prod.snd,phaseWindow_coe,zeroAngle,add_zero,
      Prod.map,FiniteKinkAtlas.outerNewBase] using he
  · obtain ⟨c,hc⟩ := exists_radiusWindow_center (FiniteKinkPorts.outerRadius n)
      (FiniteKinkPorts.outerRadius_pos n) ⟨q.1.val,mem_sphere_zero_iff_norm.mpr hq.1⟩
    let s : Source n true := ((⟨0,le_rfl,by norm_num [width]⟩,zeroAngle),
      ⟨q.2.val,mem_ball_zero_iff.mpr hq.2⟩)
    refine ⟨c,(parameters n true).symm s,?_,rfl,rfl⟩
    change sourceChart sign true c (parameters n true ((parameters n true).symm s)) = _
    rw [Homeomorph.apply_symm_apply]
    apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
    refine Prod.ext ?_ (Subtype.ext rfl)
    apply Subtype.ext
    have he := congrArg (fun z : sphere (0:ℂ) (FiniteKinkPorts.outerRadius n) => (z:ℂ)) hc
    rw [radiusWindow_zero] at he
    simpa only [representative,s,FiniteKinkAtlas.outerNew,
      ActualFiniteOuterCornerPS.firstBase,radialWindow,sub_zero,Prod.fst,Prod.snd,phaseWindow_coe,zeroAngle,add_zero,
      Prod.map,FiniteKinkAtlas.outerNewBase] using he

end Poincare4D.ActualFiniteOutsideSheetPS
