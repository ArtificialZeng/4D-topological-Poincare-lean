import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCentralBoundaryRecognition
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorPlanarDiskExtension

/-! The actual planar contour is the ENTIRE frontier of the actual
filled ribbon disk. This does not rely on an annulus theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorFilledBandBoundary
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicOutside
open GeneratorOutsideCutQuad GeneratorOutsideFilledBand GeneratorOutsideBandInterior
open GeneratorHoleSquare GeneratorOutsideKeptRegion GeneratorLocalPortOutside
abbrev E2 := Schoenflies.Plane
variable {r : ℝ}

def longSquare : Rect 3≃ₜ(unitInterval×unitInterval) :=
  ((show Icc (0:ℝ) 3≃ₜunitInterval from {
    toFun := fun t=>⟨(t:ℝ)/3,by constructor <;> linarith [t.property.1,t.property.2]⟩
    invFun := fun t=>⟨3*(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
    left_inv := by intro t; apply Subtype.ext; dsimp; ring
    right_inv := by intro t; apply Subtype.ext; dsimp; ring
    continuous_toFun := by apply Continuous.subtype_mk; fun_prop
    continuous_invFun := by apply Continuous.subtype_mk; fun_prop }).prodCongr (Homeomorph.refl unitInterval))

def rectDisk : Rect 3≃ₜGeneratorPlanarDiskExtension.Disk :=
  longSquare.trans (GeneratorCapSquare.capSquare.symm.trans GeneratorCapSquare.diskCoordinates)

theorem isJordanCurve_band_frontier (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Schoenflies.IsJordanCurve (frontier (GeneratorOutsideCutQuad.repr '' filledBand hstrip)) := by
  let j := bandPlane hr0 hrpi hstrip∘rectDisk.symm
  have hj : IsClosedEmbedding j := (isClosedEmbedding_bandPlane hr0 hrpi hstrip).comp rectDisk.symm.isClosedEmbedding
  have hjr : range j=GeneratorOutsideCutQuad.repr '' filledBand hstrip := by
    rw [show j=bandPlane hr0 hrpi hstrip∘rectDisk.symm from rfl,range_comp,
      rectDisk.symm.surjective.range_eq,image_univ,range_bandPlane]
  rw [←hjr]
  exact GeneratorPlanarDiskExtension.isJordanCurve_frontier hj.isEmbedding

/-- No strictly interior transverse point of the band can equal ANY point
of a retained long hole arc. -/
theorem strip_open_ne_longArc (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (q : SmallStrip r) (hq : |(q.2:ℝ)|<r)
    (b : Bool) (t : unitInterval) : strip hstrip q≠longArc (r:=r) b t := by
  intro he
  let p : GeneratorOutsideRibbon.Source := (q.1,Set.inclusion (closedBall_subset_closedBall hstrip) q.2)
  have hd : dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center b)=portRadius := he ▸ norm_longArc b t
  have ht := GeneratorSeifertPhase.ribbon_meets_port_time p b hd
  have hq' : q=(if b then 1 else 0,q.2) := Prod.ext ht rfl
  rw [hq'] at he
  let a : ℝ := (if b then -(q.2:ℝ) else (q.2:ℝ))/2
  let c : ℝ := r/2+(2*Real.pi-r)*(t:ℝ)
  have hc0 : r/2≤c := by dsimp [c]; nlinarith [t.property.1,Real.pi_pos]
  have hc1 : c≤2*Real.pi-r/2 := by dsimp [c]; nlinarith [t.property.2,Real.pi_pos]
  have ha : a∈Ioo (-r/2) (r/2) := by
    obtain ⟨hq0,hq1⟩ := abs_lt.mp hq
    cases b <;> simp only [a,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith
  have hphase : Circle.exp a=Circle.exp c := by
    have hh : GlobalSelfPlumbing.center b+portRadius • (Complex.I*(Circle.exp a:Plane))=
        GlobalSelfPlumbing.center b+portRadius • (Complex.I*(Circle.exp c:Plane)) := by
      cases b <;> simpa only [strip,GeneratorOutsideRibbon.ribbon,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        Set.inclusion,Bool.false_eq_true,↓reduceIte,Icc.coe_zero,Icc.coe_one,gamma_zero,gamma_one,direction,
        longArc,GlobalSelfPlumbing.center,a,c] using he
    exact Subtype.ext (mul_left_cancel₀ Complex.I_ne_zero
      ((smul_right_injective Plane (by norm_num [portRadius] : portRadius≠0)) (add_left_cancel hh)))
  have heq := Circle.exp_injOn_Ioc (a:= -r/2) (b:=2*Real.pi-r/2) (by linarith)
    (⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩ : a∈Ioc _ _)
    (⟨by linarith, hc1⟩ : c∈Ioc _ _) hphase
  linarith [ha.2]

theorem longArc_mem_filledBand (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (t : unitInterval) :
    longArc (r:=r) b t∈filledBand hstrip := by
  refine Or.inr ⟨(b,⟨Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)):Plane),?_⟩),rfl⟩
  rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_I,Circle.norm_coe,mul_one]

theorem longArc_not_interior (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (t : unitInterval) :
    longArc (r:=r) b t∉interior (filledBand hstrip) := by
  intro hi
  have hz : longArc (r:=r) b t∈outsideBase := (outsideLongBase b r t).property
  obtain ⟨q,hq,he⟩ := (interior_filledBand_on_outside_iff hr0 hrpi hstrip ⟨_,hz⟩).mp hi
  exact strip_open_ne_longArc hr0 hrpi hstrip q hq b t he

theorem contour_subset_frontier (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    contour hr0 hrpi hstrip⊆frontier (GeneratorOutsideCutQuad.repr '' filledBand hstrip) := by
  rw [←GeneratorOutsideCutQuad.repr.image_frontier,contour_eq]
  have he (b : Bool) (t : unitInterval) : edgeCurve hr0 hstrip b t∈GeneratorOutsideCutQuad.repr '' frontier (filledBand hstrip) := by
    refine ⟨edge hr0 hstrip b t,⟨subset_closure (Or.inl (mem_range_self _)),?_⟩,rfl⟩
    intro hi
    have hu := (strip_interior_iff hr0 hrpi hstrip (t,GeneratorOutsideCutQuad.endNormal hr0 b)).mp hi
    cases b <;> simp [GeneratorOutsideCutQuad.endNormal,abs_of_pos hr0] at hu
  have hp (b : Bool) (t : unitInterval) : portCurve (r:=r) b t∈GeneratorOutsideCutQuad.repr '' frontier (filledBand hstrip) :=
    ⟨longArc b t,⟨subset_closure (longArc_mem_filledBand hstrip b t),longArc_not_interior hr0 hrpi hstrip b t⟩,rfl⟩
  rintro x ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
  · exact he false t
  · exact hp true t
  · exact he true t
  · exact hp false t

theorem contour_eq_frontier (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    contour hr0 hrpi hstrip=frontier (GeneratorOutsideCutQuad.repr '' filledBand hstrip) :=
  PlanarJordan.eq_of_isJordanCurve_of_subset (isJordanCurve_contour hr0 hrpi hstrip)
    (isJordanCurve_band_frontier hr0 hrpi hstrip) (contour_subset_frontier hr0 hrpi hstrip)

theorem filledBand_eq_closedRegion (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    GeneratorOutsideCutQuad.repr '' filledBand hstrip=closure (Schoenflies.inside (contour hr0 hrpi hstrip)) := by
  have hi : (interior (GeneratorOutsideCutQuad.repr '' filledBand hstrip)).Nonempty := by
    rw [←GeneratorOutsideCutQuad.repr.image_interior]
    let u : closedBall (0:ℝ) r := ⟨0,mem_closedBall_zero_iff.mpr (by simpa using hr0.le)⟩
    let t : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    refine ⟨GeneratorOutsideCutQuad.repr (strip hstrip (t,u)),?_⟩
    exact mem_image_of_mem _ ((strip_interior_iff hr0 hrpi hstrip (t,u)).mpr (by simpa [u] using hr0))
  have he := PlanarJordan.closure_inside_frontier_eq_of_isCompact
    ((isCompact_filledBand hstrip).image GeneratorOutsideCutQuad.repr.continuous)
    (isJordanCurve_band_frontier hr0 hrpi hstrip) hi
  rw [←contour_eq_frontier hr0 hrpi hstrip] at he
  exact he.symm
end Poincare4D.CoreFramedTubeBridge.GeneratorFilledBandBoundary
