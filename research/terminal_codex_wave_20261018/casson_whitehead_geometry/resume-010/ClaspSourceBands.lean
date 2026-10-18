import ClaspSourceAmbient

/-! Literal source-band, complete foot, and generator consumers of the one
constructed cross map, before the noncanonical dumbbell straightening. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspSourcePlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut

theorem ray_inv_coe (a : Shift) (q : Circle) :
    (ray a (q⁻¹):ℂ)=star (ray a q:ℂ) := by
  have he : ((q⁻¹:Circle):ℂ)-(a:ℝ)=star ((q:ℂ)-(a:ℝ)) := by
    rw [Circle.coe_inv_eq_conj]
    change (starRingEnd ℂ) (q:ℂ)-(a:ℝ)=(starRingEnd ℂ) ((q:ℂ)-(a:ℝ))
    rw [map_sub,Complex.conj_ofReal]
  change (‖((q⁻¹:Circle):ℂ)-(a:ℝ)‖⁻¹:ℝ) • (((q⁻¹:Circle):ℂ)-(a:ℝ))=
    star ((‖(q:ℂ)-(a:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(a:ℝ)))
  rw [he,norm_star,star_smul]
  rfl

theorem plane_ray_twist (b side : Bool) (q : Circle) :
    plane side (KinkyPlumbing.planeTwist b (ray (unitDisplacement side) q:ℂ))=
      KinkyPlumbing.planeTwist b (q:ℂ) := by
  cases b
  · exact plane_ray side q
  · change plane side (star (ray (unitDisplacement side) q:ℂ))=star (q:ℂ)
    rw [←ray_inv_coe,plane_ray,Circle.coe_inv_eq_conj]
    rfl

theorem source_direction_ray (side : Bool) (q : Circle) :
    (‖3*(q:ℂ)-GlobalSelfPlumbing.center side‖⁻¹:ℝ) •
      (3*(q:ℂ)-GlobalSelfPlumbing.center side)=(ray (unitDisplacement side) q:ℂ) := by
  have hc : GlobalSelfPlumbing.center side=3*((unitDisplacement side:ℝ):ℂ) := by
    cases side <;> norm_num [GlobalSelfPlumbing.center,unitDisplacement]
  have he : 3*(q:ℂ)-GlobalSelfPlumbing.center side=
      (3:ℝ) • ((q:ℂ)-(unitDisplacement side:ℝ)) := by
    rw [hc,Complex.real_smul]
    norm_num
    ring
  change _=(‖(q:ℂ)-(unitDisplacement side:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(unitDisplacement side:ℝ))
  rw [he,norm_smul,Real.norm_eq_abs,show |(3:ℝ)|=3 by norm_num,smul_smul]
  congr 1
  field_simp

theorem band_normal_small (v : Disk) : ‖(25/2:ℂ)*(v:ℂ)‖≤1/8 := by
  have hv:=mem_closedBall_zero_iff.mp v.property
  rw [norm_mul]
  norm_num [norm_div] at hv ⊢
  linarith

/-- The same actual ambient map removes the displaced port from BOTH whole
signed bands, preserving every original transverse parameter including rim. -/
theorem ambientCross_band (b side : Bool) (p : Band side) :
    ambientCross (sourceCrossBand b side p)=
      if side then KinkyPlumbing.signedSwap b ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ))
        else ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ)) := by
  have hn : ‖(25/2:ℂ)*(p.2:ℂ)‖≤1/4 := (band_normal_small p.2).trans (by norm_num)
  simp only [sourceCrossBand,source_direction_ray]
  cases side
  · apply Prod.ext
    · exact plane_ray false p.1.val
    · exact plane_small true _ hn
  · apply Prod.ext
    · exact plane_small false (KinkyPlumbing.planeTwist b ((25/2:ℂ)*(p.2:ℂ)))
        ((KinkyPlumbing.norm_planeTwist b _).trans_le hn)
    · exact plane_ray_twist b true p.1.val

theorem ambientCross_mem (r R : ℝ) (p : ℂ × ℂ) :
    ambientCross p ∈ KinkyPlumbing.closedCrossSet r R ↔ p ∈ KinkyPlumbing.closedCrossSet r R := by
  change (‖(ambientCross p).1‖≤R ∧ ‖(ambientCross p).2‖≤r) ∨
      (‖(ambientCross p).1‖≤r ∧ ‖(ambientCross p).2‖≤R) ↔ _
  rw [(ambientCross_norms p).1,(ambientCross_norms p).2]
  rfl

def extendedCross : CutParentCross.ExtendedCross ≃ₜ CutParentCross.ExtendedCross :=
  ambientCross.subtype (fun p => (ambientCross_mem GlobalSelfPlumbing.normalRadius 1 p).symm)

/-- The constructed ambient map on the SAME actual cut ball; the inverse is
obtained by conjugating the already proved explicit inverse, not by choice. -/
def ballMap : StandardFoldComparison.Ball4 ≃ₜ StandardFoldComparison.Ball4 :=
  ((ClosedCrossBall.homeomorph (by norm_num : (0:ℝ)<GlobalSelfPlumbing.normalRadius)
    (by norm_num : GlobalSelfPlumbing.normalRadius≤1)).symm.trans extendedCross).trans
      (ClosedCrossBall.homeomorph (by norm_num : (0:ℝ)<GlobalSelfPlumbing.normalRadius)
        (by norm_num : GlobalSelfPlumbing.normalRadius≤1))

def cutMap (b : Bool) : ActualParentKirbyBridge.CutSpace b ≃ₜ ActualParentKirbyBridge.CutSpace b :=
  ((CutParentCross.cutCrossHomeomorph b).trans extendedCross).trans
    (CutParentCross.cutCrossHomeomorph b).symm

theorem cutMap_cross (b : Bool) (x : ActualParentKirbyBridge.CutSpace b) :
    (CutParentCross.cutCrossHomeomorph b (cutMap b x):KinkyPlumbing.Ambient)=
      ambientCross (CutParentCross.cutCrossHomeomorph b x) := by
  change ((CutParentCross.cutCrossHomeomorph b)
    ((CutParentCross.cutCrossHomeomorph b).symm (extendedCross (CutParentCross.cutCrossHomeomorph b x))):KinkyPlumbing.Ambient)=_
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Whole source-band comparison through the actual original cut maps. -/
theorem cutMap_band (b side : Bool) (p : Band side) :
    (CutParentCross.cutCrossHomeomorph b (cutMap b (originalBand b side p)):KinkyPlumbing.Ambient)=
      if side then KinkyPlumbing.signedSwap b ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ))
        else ((p.1.val:ℂ),(25/2:ℂ)*(p.2:ℂ)) := by
  rw [cutMap_cross,originalBand_cross_coordinates,ambientCross_band]

theorem angular_inv (a : Shift) (q : Circle) : angular a (q⁻¹)=(angular a q)⁻¹ := by
  apply ray_injective a
  change ray a (unray a (q⁻¹))=ray a ((unray a q)⁻¹)
  rw [ray_unray]
  have h : ray a ((unray a q)⁻¹)=(ray a (unray a q))⁻¹ :=
    Subtype.ext ((ray_inv_coe a (unray a q)).trans
      (Circle.coe_inv_eq_conj (ray a (unray a q))).symm)
  rw [h,ray_unray]

theorem plane_circle_twist (b side : Bool) (q : Circle) :
    plane side (KinkyPlumbing.planeTwist b (q:ℂ))=
      KinkyPlumbing.planeTwist b (angular (unitDisplacement side) q:ℂ) := by
  cases b
  · exact plane_circle side q
  · change plane side (star (q:ℂ))=star (angular (unitDisplacement side) q:ℂ)
    have hi : star (q:ℂ)=(q⁻¹:Circle) := (Circle.coe_inv_eq_conj q).symm
    rw [hi,plane_circle,angular_inv,Circle.coe_inv_eq_conj]
    rfl

theorem ray_reflect (q : Circle) :
    ray (unitDisplacement true) (-(q⁻¹))=-(ray (unitDisplacement false) q)⁻¹ := by
  apply Subtype.ext
  have he : ((-(q⁻¹):Circle):ℂ)-(unitDisplacement true:ℝ)=
      -star ((q:ℂ)-(unitDisplacement false:ℝ)) := by
    simp only [Circle.coe_neg,Circle.coe_inv_eq_conj]
    change -(starRingEnd ℂ) (q:ℂ)-(unitDisplacement true:ℝ)=
      -(starRingEnd ℂ) ((q:ℂ)-(unitDisplacement false:ℝ))
    rw [map_sub,Complex.conj_ofReal]
    norm_num [unitDisplacement]
    ring
  change (‖((-(q⁻¹):Circle):ℂ)-(unitDisplacement true:ℝ)‖⁻¹:ℝ) •
    (((-(q⁻¹):Circle):ℂ)-(unitDisplacement true:ℝ))=_
  rw [he,norm_neg,norm_star]
  simp only [Circle.coe_neg,Circle.coe_inv_eq_conj]
  change _= -star ((‖(q:ℂ)-(unitDisplacement false:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(unitDisplacement false:ℝ)))
  rw [star_smul,smul_neg]
  rfl

theorem angular_reflect (q : Circle) :
    angular (unitDisplacement true) (-(q⁻¹))=-(angular (unitDisplacement false) q)⁻¹ := by
  apply ray_injective (unitDisplacement true)
  change ray (unitDisplacement true) (unray (unitDisplacement true) (-(q⁻¹)))=_
  rw [ray_unray,ray_reflect]
  change _=-(ray (unitDisplacement false) (unray (unitDisplacement false) q))⁻¹
  rw [ray_unray]

def footPhase (side : Bool) (y : Icc (-3:ℝ) 3) : Circle :=
  ⟨(4:ℝ) • (CutParentCocore.cocoreDirection side y:ℂ),
    mem_sphere_zero_iff_norm.mpr (CutParentCocore.norm_cocoreDirection_scaled side y)⟩

theorem footPhase_formula (side : Bool) (y : Icc (-3:ℝ) 3) :
    (footPhase side y:ℂ)=
      (‖ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center side‖⁻¹:ℝ) •
        (ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center side) := by
  change (4:ℝ) • (CutParentCocore.cocoreDirection side y:ℂ)=_
  rw [CutParentCocore.cocoreDirection_formula,smul_smul]
  congr 1
  norm_num [GlobalSelfPlumbing.portRadius,div_eq_mul_inv]
  ring

theorem footPhase_reflect (y : Icc (-3:ℝ) 3) : footPhase true y=-(footPhase false y)⁻¹ := by
  apply Subtype.ext
  rw [footPhase_formula]
  have he : ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center true=
      -star (ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center false) := by
    apply Complex.ext <;> simp [ActualParentKirbyBridge.imaginaryPoint,GlobalSelfPlumbing.center]
  rw [he,norm_neg,norm_star]
  simp only [Circle.coe_neg,Circle.coe_inv_eq_conj]
  change _= -star (footPhase false y:ℂ)
  rw [footPhase_formula,star_smul,smul_neg]
  rfl

/-- ONE common longitudinal function controls both complete foot images. -/
def commonFootPhase (y : Icc (-3:ℝ) 3) : Circle :=
  angular (unitDisplacement false) (footPhase false y)

def normalizedFoot (b side : Bool) (p : ActualParentKirbyBridge.Cocore) : ℂ × ℂ :=
  if side then KinkyPlumbing.signedSwap b (-star (commonFootPhase p.1:ℂ),(p.2:ℂ))
    else ((commonFootPhase p.1:ℂ),(p.2:ℂ))

/-- Both full feet, not just their end disks, use the same commonFootPhase
and the unchanged normal disk. The reflected sign is forced by the actual
original signedSwap, not independently chosen on either foot. -/
theorem cutMap_feet (b side : Bool) (p : ActualParentKirbyBridge.Cocore) :
    (CutParentCross.cutCrossHomeomorph b (cutMap b (ActualParentKirbyBridge.cutCocore b side p)):KinkyPlumbing.Ambient)=
      normalizedFoot b side p := by
  rw [cutMap_cross,CutParentCocore.cutCrossHomeomorph_cocore]
  have hn : ‖(p.2:ℂ)‖≤1/4 := (mem_closedBall_zero_iff.mp p.2.property).trans (by norm_num [GlobalSelfPlumbing.normalRadius])
  cases side
  · apply Prod.ext
    · exact plane_circle false (footPhase false p.1)
    · exact plane_small true (p.2:ℂ) hn
  · apply Prod.ext
    · exact plane_small false (KinkyPlumbing.planeTwist b (p.2:ℂ))
        ((KinkyPlumbing.norm_planeTwist b _).trans_le hn)
    · change plane true (KinkyPlumbing.planeTwist b (footPhase true p.1:ℂ))=_
      rw [plane_circle_twist,footPhase_reflect,angular_reflect]
      simp only [Circle.coe_neg,Circle.coe_inv_eq_conj]
      rfl

/-- The whole actual local plumbing region is fixed, including every local
port and both full local pieces of the generator cylinder. -/
theorem cutMap_local (b : Bool) (p : GlobalSelfPlumbing.LocalPatch b) :
    cutMap b (ActualParentKirbyBridge.cutLocal b p)=ActualParentKirbyBridge.cutLocal b p := by
  apply (CutParentCross.cutCrossHomeomorph b).injective
  apply Subtype.ext
  rw [cutMap_cross,CutParentCross.cutCrossHomeomorph_local]
  have hp: KinkyPlumbing.closedRealization b (by norm_num : GlobalSelfPlumbing.normalRadius≤GlobalSelfPlumbing.portRadius) p ∈
      KinkyPlumbing.closedCrossSet GlobalSelfPlumbing.normalRadius GlobalSelfPlumbing.portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph b _ p).property
  have hb : ‖(CutParentCross.localMap b p:KinkyPlumbing.Ambient).1‖≤1/4 ∧
      ‖(CutParentCross.localMap b p:KinkyPlumbing.Ambient).2‖≤1/4 := by
    rcases hp with h|h <;> constructor
    · exact h.1
    · exact h.2.trans (by norm_num [GlobalSelfPlumbing.normalRadius])
    · exact h.1.trans (by norm_num [GlobalSelfPlumbing.normalRadius])
    · exact h.2
  exact Prod.ext (plane_small false _ hb.1) (plane_small true _ hb.2)

theorem cutMap_local_generator (b : Bool) (t : unitInterval) (q : BoundaryPeriodicFamily.Transverse) :
    cutMap b (CutGeneratorLift.localLift b (t,q))=CutGeneratorLift.localLift b (t,q) :=
  cutMap_local b (CutGeneratorLift.localPatchPoint b t q)

end Poincare4D.ClaspSourcePlacement
