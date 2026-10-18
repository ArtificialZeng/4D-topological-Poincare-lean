import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionDisk

/-! An actual section of the entire local Hopf annulus lying inside the
removed real-normal generator strip. This supplies a single planar cut
chart on the whole remaining local piece, including the negative bend. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorAnnulusCut
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorCompression
variable {r : ℝ}

def clamp (r σ : ℝ) : ℝ := max (-r/2) (min (r/2) σ)

def sectionAngle (negative : Bool) (r σ : ℝ) : ℝ :=
  if negative then Real.pi-(Real.pi/r)*clamp r σ else Real.pi/2

theorem continuous_sectionAngle (negative : Bool) (r : ℝ) : Continuous (sectionAngle negative r) := by
  cases negative
  · change Continuous (fun _ : ℝ => Real.pi/2)
    exact continuous_const
  · change Continuous (fun σ : ℝ => Real.pi-(Real.pi/r)*max (-r/2) (min (r/2) σ))
    fun_prop

private theorem clamp_bounds (hr0 : 0<r) (σ : ℝ) : -r/2≤clamp r σ ∧ clamp r σ≤r/2 :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem sectionAngle_bounds (hr0 : 0<r) (σ : ℝ) :
    Real.pi/2≤ sectionAngle true r σ ∧ sectionAngle true r σ≤3*Real.pi/2 := by
  have hb := clamp_bounds hr0 σ
  have hdiv : 0<Real.pi/r := div_pos Real.pi_pos hr0
  have h1 := mul_le_mul_of_nonneg_left hb.1 hdiv.le
  have h2 := mul_le_mul_of_nonneg_left hb.2 hdiv.le
  have he : (Real.pi/r)*(r/2)=Real.pi/2 := by field_simp
  have he' : (Real.pi/r)*(-r/2)= -Real.pi/2 := by field_simp
  rw [he'] at h1
  rw [he] at h2
  dsimp [sectionAngle]
  constructor <;> linarith

theorem sectionAngle_upper (hr0 : 0<r) {σ : ℝ} (hσ : r/2≤σ) :
    sectionAngle true r σ=Real.pi/2 := by
  rw [sectionAngle,ite_eq_left rfl,clamp,min_eq_left hσ,max_eq_right (by linarith : -r/2≤r/2)]
  field_simp
  ring

theorem sectionAngle_lower (hr0 : 0<r) {σ : ℝ} (hσ : σ≤ -r/2) :
    sectionAngle true r σ=3*Real.pi/2 := by
  have hs : min (r/2) σ≤ -r/2 := (min_le_right _ _).trans hσ
  rw [sectionAngle,ite_eq_left rfl,clamp,max_eq_left hs]
  field_simp
  ring

theorem section_parameters (negative : Bool) (hr0 : 0<r) (σ : Icc (-gap) gap) :
    let q := (baseHomeomorph negative).symm ((σ:ℝ),sectionAngle negative r σ)
    q.1∈Icc (leftParameter negative) (rightParameter negative) ∧ |q.2|<r := by
  cases negative
  · change -(σ:ℝ)∈Icc (-gap) gap ∧ |2*(Real.pi/2)-Real.pi|<r
    refine ⟨⟨by linarith [σ.property.2],by linarith [σ.property.1]⟩,?_⟩
    rw [show 2*(Real.pi/2)-Real.pi=0 by ring,abs_zero]
    exact hr0
  · change (negativeBaseInverse ((σ:ℝ),sectionAngle true r σ)).1∈
        Icc (Real.pi/2-gap) (3*Real.pi/2+gap) ∧
        |(negativeBaseInverse ((σ:ℝ),sectionAngle true r σ)).2|<r
    by_cases hu : r/2≤(σ:ℝ)
    · rw [sectionAngle_upper hr0 hu]
      have hleft : Real.pi/2-(σ:ℝ)≤Real.pi/2 := by linarith
      dsimp only [negativeBaseInverse]
      rw [BoundaryLocalFlowbox.graph_left hleft]
      refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
        linarith [σ.property.1,σ.property.2,Real.pi_pos]
    · by_cases hl : (σ:ℝ)≤ -r/2
      · rw [sectionAngle_lower hr0 hl]
        have hright : 3*Real.pi/2≤3*Real.pi/2-(σ:ℝ) := by linarith
        dsimp only [negativeBaseInverse]
        rw [BoundaryLocalFlowbox.graph_right hright]
        refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
          linarith [σ.property.1,σ.property.2,Real.pi_pos]
      · have hσ0 : -r/2<(σ:ℝ) := lt_of_not_ge hl
        have hσ1 : (σ:ℝ)<r/2 := lt_of_not_ge hu
        have ha := sectionAngle_bounds hr0 (σ:ℝ)
        by_cases hleft : sectionAngle true r σ-(σ:ℝ)≤Real.pi/2
        · dsimp only [negativeBaseInverse]
          rw [BoundaryLocalFlowbox.graph_left hleft]
          refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
            linarith [σ.property.1,σ.property.2,Real.pi_pos,ha.1]
        · by_cases hright : 3*Real.pi/2≤ sectionAngle true r σ-(σ:ℝ)
          · dsimp only [negativeBaseInverse]
            rw [BoundaryLocalFlowbox.graph_right hright]
            refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
              linarith [σ.property.1,σ.property.2,Real.pi_pos,ha.2]
          · dsimp only [negativeBaseInverse]
            rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge hleft) (le_of_not_ge hright)]
            refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
              linarith [σ.property.1,σ.property.2]

def sectionPoint (negative : Bool) (r : ℝ) (σ : Icc (-gap) gap) : Annulus :=
  (σ,Circle.exp (sectionAngle negative r σ))

theorem continuous_section (negative : Bool) (r : ℝ) : Continuous (sectionPoint negative r) :=
  continuous_id.prodMk (Circle.exp.continuous.comp
    ((continuous_sectionAngle negative r).comp continuous_subtype_val))

private theorem exists_longitudinal (negative : Bool) (s : ℝ)
    (hs : s∈Icc (leftParameter negative) (rightParameter negative)) :
    ∃t : unitInterval,longitudinal negative t=s := by
  have h := sub_pos.mpr (left_lt_right negative)
  let t : unitInterval := ⟨(s-leftParameter negative)/(rightParameter negative-leftParameter negative),
    div_nonneg (sub_nonneg.mpr hs.1) h.le,
    (div_le_one h).mpr (by linarith [hs.2])⟩
  refine ⟨t,?_⟩
  rw [longitudinal,AffineMap.lineMap_apply_ring]
  dsimp only [t]
  field_simp
  ring

def annulusInclusion (negative : Bool) : C(Annulus,BoundarySpace negative) where
  toFun p := ⟨localInclusion negative (annulusMap negative p).val,
    (localInclusion_mem_iff negative _).mpr (annulusMap negative p).property.1⟩
  continuous_toFun := ((isClosedEmbedding_localInclusion negative).continuous.comp
    (continuous_subtype_val.comp (annulusMap negative).continuous)).subtype_mk _

/-- This entire section of the annulus is in the ACTUAL removed open
solid-torus trace. It is not a chosen abstract arc disjoint from the kept
source, and includes both port endpoints. -/
theorem section_mem_openTube (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (σ : Icc (-gap) gap) :
    annulusInclusion negative (sectionPoint negative r σ)∈range (openTube negative hr) := by
  let q := (baseHomeomorph negative).symm ((σ:ℝ),sectionAngle negative r σ)
  have hb : baseHomeomorph negative q=((σ:ℝ),sectionAngle negative r σ) :=
    (baseHomeomorph negative).apply_symm_apply _
  have hq := section_parameters negative hr0 σ
  change q.1∈Icc (leftParameter negative) (rightParameter negative) ∧ |q.2|<r at hq
  have hσ : (localCoordinates negative (q.1,q.2,0)).1=(σ:ℝ) := by
    change (baseHomeomorph negative q).1=(σ:ℝ)
    exact congrArg Prod.fst hb
  have hθ : (localCoordinates negative (q.1,q.2,0)).2.1=sectionAngle negative r σ := by
    change (baseHomeomorph negative q).2+epsilon negative*weight (baseHomeomorph negative q).1*0=_
    rw [hb]
    simp only [mul_zero,add_zero]
  have hs : (localCoordinates negative (q.1,q.2,0)).1∈Icc (-gap) gap := by rw [hσ]; exact σ.property
  have ha : ribbonCoordinates negative q.1 q.2 hs=sectionPoint negative r σ := by
    exact Prod.ext (Subtype.ext hσ) (congrArg Circle.exp hθ)
  have hread := annulusMap_ribbon negative q.1 q.2 hs
  rw [ha] at hread
  change (annulusMap negative (sectionPoint negative r σ)).val = _ at hread
  obtain ⟨t,ht⟩ := exists_longitudinal negative q.1 hq.1
  have hu : |q.2|<BoundaryPeriodicFamily.width := hq.2.trans
    (hr.trans (ExplicitProtectedTube.radius_lt_width negative))
  let a : BoundaryPeriodicFamily.Transverse := (⟨q.2,abs_lt.mp hu⟩,0)
  let w : ball (0:Plane) r := ⟨(q.2:Plane),mem_ball_zero_iff.mpr (by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hq.2)⟩
  refine ⟨((((t:ℝ)/2:ℝ):loopCircle),w),?_⟩
  apply Subtype.ext
  change (BoundaryPeriodicFamily.periodicFamily negative ((((t:ℝ)/2:ℝ):loopCircle),a):Space negative)=_
  rw [BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
  change localInclusion negative
    (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
      (physicalPoint (localCoordinates negative (longitudinal negative t,q.2,0)) _)).val =
    localInclusion negative (annulusMap negative (sectionPoint negative r σ)).val
  simpa only [ht] using congrArg (localInclusion negative) hread.symm


def localKeptSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : Set Annulus :=
  (annulusInclusion negative) ⁻¹' (range (openTube negative hr))ᶜ

abbrev LocalKept (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) := localKeptSet negative hr

instance instCompactLocalKept (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    CompactSpace (LocalKept negative hr) :=
  isCompact_iff_compactSpace.mp (((isOpenEmbedding_openTube negative hr).isOpen_range.isClosed_compl.preimage
    (annulusInclusion negative).continuous).isCompact)

def rotatedPhase (negative : Bool) (r : ℝ) (p : Annulus) : Circle :=
  Circle.exp (Real.pi-sectionAngle negative r p.1)*p.2

theorem continuous_rotatedPhase (negative : Bool) (r : ℝ) : Continuous (rotatedPhase negative r) :=
  (Circle.exp.continuous.comp (continuous_const.sub
    ((continuous_sectionAngle negative r).comp (continuous_subtype_val.comp continuous_fst)))).mul continuous_snd

private theorem rotatedPhase_arg_ne_pi (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : LocalKept negative hr) :
    Complex.arg (rotatedPhase negative r p.val : Plane)≠Real.pi := by
  intro h
  have he : rotatedPhase negative r p.val=Circle.exp Real.pi := by
    rw [←Circle.exp_arg (rotatedPhase negative r p.val),h]
  have he' : Circle.exp (Real.pi-sectionAngle negative r p.val.1)*
      Circle.exp (sectionAngle negative r p.val.1)=Circle.exp Real.pi := by
    rw [←Circle.exp_add]
    congr 1
    ring
  have hc : p.val.2=Circle.exp (sectionAngle negative r p.val.1) := mul_left_cancel (he.trans he'.symm)
  have hp : p.val=sectionPoint negative r p.val.1 := Prod.ext rfl hc
  exact p.property (hp ▸ section_mem_openTube negative hr0 hr p.val.1)

/-- A single continuous plane coordinate on the ENTIRE local kept piece.
The omitted cut is a section in the actual removed tube, including both
port endpoints; no principal-argument discontinuity is discarded. -/
def cutCoordinates (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative) :
    C(LocalKept negative hr,ℝ×ℝ) where
  toFun p := (p.val.1,Complex.arg (rotatedPhase negative r p.val : Plane))
  continuous_toFun := (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk (by
    apply Complex.continuousOn_arg.comp_continuous
      (continuous_subtype_val.comp ((continuous_rotatedPhase negative r).comp continuous_subtype_val))
    intro p
    exact Complex.mem_slitPlane_iff_arg.mpr
      ⟨rotatedPhase_arg_ne_pi negative hr0 hr p,Circle.coe_ne_zero _⟩)

theorem isClosedEmbedding_cutCoordinates (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : IsClosedEmbedding (cutCoordinates negative hr0 hr) := by
  apply (cutCoordinates negative hr0 hr).continuous.isClosedEmbedding
  intro p q he
  have hs : p.val.1=q.val.1 := Subtype.ext (congrArg Prod.fst he)
  have hc : rotatedPhase negative r p.val=rotatedPhase negative r q.val :=
    Circle.injective_arg (congrArg Prod.snd he)
  apply Subtype.ext
  refine Prod.ext hs ?_
  dsimp only [rotatedPhase] at hc
  rw [hs] at hc
  exact mul_left_cancel hc

def localKeptHomeomorph (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    LocalKept negative hr ≃ₜ range (cutCoordinates negative hr0 hr) :=
  (isClosedEmbedding_cutCoordinates negative hr0 hr).isEmbedding.toHomeomorph


def localStrip (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : unitInterval × closedBall (0:ℝ) r) : Annulus :=
  ribbonCoordinates negative (longitudinal negative p.1) p.2
    (sigma_mem_of_between negative _ _ 0 (longitudinal_mem negative p.1)
      ((show |(p.2:ℝ)|≤r from by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp p.2.property).trans_lt
        (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local))))

theorem continuous_localStrip (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Continuous (localStrip negative hr) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun p : unitInterval × closedBall (0:ℝ) r =>
      (localCoordinates negative (longitudinal negative p.1,(p.2:ℝ),0)).1)
    exact continuous_fst.comp ((localCoordinates negative).continuous.comp
      (((by unfold longitudinal; fun_prop : Continuous (fun p : unitInterval × closedBall (0:ℝ) r => longitudinal negative p.1))).prodMk
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)))
  · apply Circle.exp.continuous.comp
    change Continuous (fun p : unitInterval × closedBall (0:ℝ) r =>
      (localCoordinates negative (longitudinal negative p.1,(p.2:ℝ),0)).2.1)
    exact (continuous_fst.comp continuous_snd).comp ((localCoordinates negative).continuous.comp
      (((by unfold longitudinal; fun_prop : Continuous (fun p : unitInterval × closedBall (0:ℝ) r => longitudinal negative p.1))).prodMk
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)))

def realNormal {negative : Bool} (hr : r<ExplicitProtectedTube.radius negative)
    (u : closedBall (0:ℝ) r) : closedBall (0:Plane) (ExplicitProtectedTube.radius negative) :=
  ⟨(u:ℝ),mem_closedBall_zero_iff.mpr (by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (mem_closedBall_zero_iff.mp u.property).trans hr.le)⟩

theorem annulusInclusion_localStrip (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : unitInterval × closedBall (0:ℝ) r) :
    annulusInclusion negative (localStrip negative hr p)=ExplicitProtectedTube.tube negative
      (((((p.1:ℝ)/2:ℝ):loopCircle)),realNormal hr p.2) := by
  apply Subtype.ext
  have he := annulusMap_ribbon negative (longitudinal negative p.1) p.2
    ((localStrip negative hr p).1.property)
  change (annulusMap negative (localStrip negative hr p)).val = _ at he
  change localInclusion negative (annulusMap negative (localStrip negative hr p)).val =
    (BoundaryPeriodicFamily.periodicFamily negative
      (((((p.1:ℝ)/2:ℝ):loopCircle)),(⟨(p.2:ℝ),?_⟩,0)):Space negative)
  rw [BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
  exact congrArg (localInclusion negative) he

theorem isClosedEmbedding_localStrip (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsClosedEmbedding (localStrip negative hr) := by
  apply (continuous_localStrip negative hr).isClosedEmbedding
  intro p q he
  have ht := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective
    ((annulusInclusion_localStrip negative hr p).symm.trans
      ((congrArg (annulusInclusion negative) he).trans (annulusInclusion_localStrip negative hr q)))
  have hθ := congrArg Prod.fst ht
  have hθ' : (p.1:ℝ)/2=(q.1:ℝ)/2 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:= (1:ℝ)) (a:=0)
      ⟨by linarith [p.1.property.1],by linarith [p.1.property.2]⟩
      ⟨by linarith [q.1.property.1],by linarith [q.1.property.2]⟩).mp hθ
  refine Prod.ext (Subtype.ext (by linarith)) (Subtype.ext ?_)
  have hu := congrArg (fun a => (a.2:Plane).re) ht
  exact hu


theorem localStrip_sigma_gap_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : unitInterval × closedBall (0:ℝ) r) : (localStrip negative hr p).1.val=gap ↔ p.1=0 := by
  have hu : |(p.2:ℝ)|<gap :=
    (show |(p.2:ℝ)|≤r from by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp p.2.property).trans_lt
      (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local))
  have hs := longitudinal_mem negative p.1
  have hlen : 0<rightParameter negative-leftParameter negative := sub_pos.mpr (left_lt_right negative)
  have he : longitudinal negative p.1=leftParameter negative ↔ p.1=0 := by
    rw [longitudinal,AffineMap.lineMap_apply_ring]
    constructor
    · intro h
      apply Subtype.ext
      change (p.1:ℝ)=0
      nlinarith
    · rintro h
      rw [h]
      simp
  change (baseHomeomorph negative (longitudinal negative p.1,(p.2:ℝ))).1=gap ↔ p.1=0
  rw [←he]
  cases negative
  · change -longitudinal false p.1=gap ↔ longitudinal false p.1= -gap
    constructor <;> intro h <;> linarith
  · change (negativeBaseMap (longitudinal true p.1,(p.2:ℝ))).1=gap ↔
      longitudinal true p.1=Real.pi/2-gap
    by_cases hl : longitudinal true p.1+(p.2:ℝ)/2≤Real.pi/2
    · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_left hl]
      constructor <;> intro h <;> linarith
    · by_cases hh : 3*Real.pi/2≤longitudinal true p.1+(p.2:ℝ)/2
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_right hh]
        constructor <;> intro h <;> exfalso <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,gap_pos,Real.pi_pos]
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) (le_of_not_ge hh)]
        constructor <;> intro h <;> exfalso <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,gap_pos]

theorem localStrip_sigma_neg_gap_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : unitInterval × closedBall (0:ℝ) r) : (localStrip negative hr p).1.val= -gap ↔ p.1=1 := by
  have hu : |(p.2:ℝ)|<gap :=
    (show |(p.2:ℝ)|≤r from by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp p.2.property).trans_lt
      (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local))
  have hs := longitudinal_mem negative p.1
  have hlen : 0<rightParameter negative-leftParameter negative := sub_pos.mpr (left_lt_right negative)
  have he : longitudinal negative p.1=rightParameter negative ↔ p.1=1 := by
    rw [longitudinal,AffineMap.lineMap_apply_ring]
    constructor
    · intro h
      apply Subtype.ext
      change (p.1:ℝ)=1
      nlinarith
    · rintro h
      rw [h]
      simp
  change (baseHomeomorph negative (longitudinal negative p.1,(p.2:ℝ))).1= -gap ↔ p.1=1
  rw [←he]
  cases negative
  · change -longitudinal false p.1= -gap ↔ longitudinal false p.1=gap
    constructor <;> intro h <;> linarith
  · change (negativeBaseMap (longitudinal true p.1,(p.2:ℝ))).1= -gap ↔
      longitudinal true p.1=3*Real.pi/2+gap
    by_cases hl : longitudinal true p.1+(p.2:ℝ)/2≤Real.pi/2
    · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_left hl]
      constructor <;> intro h <;> exfalso <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,gap_pos,Real.pi_pos]
    · by_cases hh : 3*Real.pi/2≤longitudinal true p.1+(p.2:ℝ)/2
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_right hh]
        constructor <;> intro h <;> linarith
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) (le_of_not_ge hh)]
        constructor <;> intro h <;> exfalso <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,gap_pos]


theorem isClosedEmbedding_annulusInclusion (negative : Bool) :
    IsClosedEmbedding (annulusInclusion negative) := by
  apply (annulusInclusion negative).continuous.isClosedEmbedding
  intro p q h
  apply (isClosedEmbedding_annulusMap negative).injective
  apply Subtype.ext
  exact (isClosedEmbedding_localInclusion negative).injective (congrArg Subtype.val h)

def localKeptInclusion (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    C(LocalKept negative hr,KeptSurface negative hr) where
  toFun p := ⟨annulusInclusion negative p.val,
    Or.inl ((annulusMap negative p.val).property),p.property⟩
  continuous_toFun := ((annulusInclusion negative).continuous.comp continuous_subtype_val).subtype_mk _

def localSeam (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (b : Bool) (t : unitInterval) : LocalKept negative hr :=
  ⟨localStrip negative hr (t,⟨if b then r else -r,by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    cases b <;> simp [abs_of_pos hr0]⟩),by
    rintro ⟨q,hq⟩
    have he : (q.2:Plane)=((if b then r else -r:ℝ):Plane) := congrArg (fun a => (a.2:Plane))
      ((ExplicitProtectedTube.isClosedEmbedding_tube negative).injective
        (hq.trans (annulusInclusion_localStrip negative hr _)))
    have hn := mem_ball_zero_iff.mp q.2.property
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hn
    cases b <;> simp [abs_of_pos hr0] at hn⟩

theorem localKeptInclusion_localSeam (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    localKeptInclusion negative hr (localSeam negative hr0 hr b t)=
      keptAttach negative hr hr0 hstrip (b,(((t:ℝ)/2:ℝ):loopCircle)) := by
  apply Subtype.ext
  exact annulusInclusion_localStrip negative hr _


private theorem outsideFamily_local_witness (negative : Bool) (t : unitInterval)
    (a : BoundaryPeriodicFamily.Transverse)
    (hu : |(a.1:ℝ)|≤GeneratorOutsideRibbon.radius)
    (h : (BoundaryPeriodicFamily.outsideFamily negative (t,a):Space negative)∈range (localInclusion negative)) :
    ∃s : unitInterval,BoundaryPeriodicFamily.localFamily negative (s,a)=
      BoundaryPeriodicFamily.outsideFamily negative (t,a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨b,hb,hout⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      p (BoundaryPeriodicFamily.outsidePoint negative t a)).mp hp
  have hd : dist (BoundaryPeriodicOutside.gamma t a.1) (center b.1)=portRadius := by
    have he := congrArg (fun q : Outside => (q.1:Plane)) hout
    change center b.1+(b.2.1:Plane)=BoundaryPeriodicOutside.gamma t a.1 at he
    rw [←he,dist_eq_norm,add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.mp b.2.1.property
  let q : GeneratorOutsideRibbon.Source := (t,⟨a.1,mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hu)⟩)
  have ht := GeneratorSeifertPhase.ribbon_meets_port_time q b.1 hd
  change t=(if b.1 then 1 else 0) at ht
  cases hb : b.1
  · have ht0 : t=0 := by simpa [hb] using ht
    rw [ht0]
    exact ⟨0,BoundaryPeriodicFamily.faces_zero negative a⟩
  · have ht1 : t=1 := by simpa [hb] using ht
    rw [ht1]
    exact ⟨1,BoundaryPeriodicFamily.faces_one negative a⟩

/-- Every actual periodic point in the local block is a local-time point.
The outside arc can meet this block only at its two complete port faces. -/
theorem periodic_local_witness (negative : Bool) (z : loopCircle)
    (a : BoundaryPeriodicFamily.Transverse)
    (hu : |(a.1:ℝ)|≤GeneratorOutsideRibbon.radius)
    (h : (BoundaryPeriodicFamily.periodicFamily negative (z,a):Space negative)∈range (localInclusion negative)) :
    ∃s : unitInterval,BoundaryPeriodicFamily.localFamily negative (s,a)=
      BoundaryPeriodicFamily.periodicFamily negative (z,a) := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  by_cases ht : (t:ℝ)≤1/2
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_first negative t a ht]
    exact ⟨_,rfl⟩
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_second negative t a (lt_of_not_ge ht)] at h ⊢
    exact outsideFamily_local_witness negative _ a hu h


/-- The complete preimage of the actual removed tube on the whole local
annulus is the open real-normal band. In particular no outside-arc points
or port endpoints are silently omitted. -/
theorem annulus_mem_openTube_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (p : Annulus) :
    annulusInclusion negative p∈range (openTube negative hr) ↔
      ∃q : unitInterval × closedBall (0:ℝ) r, |(q.2:ℝ)|<r ∧ localStrip negative hr q=p := by
  constructor
  · rintro ⟨⟨z,w⟩,hw⟩
    have hn : ‖(w:Plane)‖<r := mem_ball_zero_iff.mp w.property
    have huw : |(w:Plane).re|<r := (Complex.abs_re_le_norm _).trans_lt hn
    have hwid : |(w:Plane).re|<BoundaryPeriodicFamily.width :=
      huw.trans (hr.trans (ExplicitProtectedTube.radius_lt_width negative))
    let a : BoundaryPeriodicFamily.Transverse := (⟨(w:Plane).re,abs_lt.mp hwid⟩,(w:Plane).im)
    have hw' : (BoundaryPeriodicFamily.periodicFamily negative (z,a):Space negative)=
        localInclusion negative (annulusMap negative p).val := congrArg Subtype.val hw
    have hu : |(a.1:ℝ)|≤GeneratorOutsideRibbon.radius := huw.le.trans hstrip
    have hvbound : |a.2|<1 := (Complex.abs_im_le_norm _).trans_lt (hn.trans
      (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans
        (BoundaryPeriodicFamily.width_lt_local.trans (by norm_num [gap,portRadius,normalRadius] : gap<1)))))
    have hv : a.2=0 :=
      (GeneratorSeifertSurface.periodicFamily_mem_surfaceSet_iff negative z a hu hvbound).mp
        (hw' ▸ (annulusMap negative p).property)
    obtain ⟨t,ht⟩ := periodic_local_witness negative z a hu ⟨_,hw'.symm⟩
    let q : unitInterval × closedBall (0:ℝ) r :=
      (t,⟨(w:Plane).re,mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using huw.le)⟩)
    refine ⟨q,huw,?_⟩
    apply (isClosedEmbedding_annulusInclusion negative).injective
    rw [annulusInclusion_localStrip]
    change BoundaryPeriodicFamily.periodicFamily negative
      (((((t:ℝ)/2:ℝ):loopCircle)),(⟨(w:Plane).re,?_⟩,0))=annulusInclusion negative p
    rw [BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
    have ha : (⟨(w:Plane).re,abs_lt.mp hwid⟩,0)=a := Prod.ext rfl hv.symm
    simpa only [ha] using ht.trans hw
  · rintro ⟨q,hq,rfl⟩
    let w : ball (0:Plane) r := ⟨((q.2:ℝ):Plane),mem_ball_zero_iff.mpr (by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hq)⟩
    refine ⟨((((q.1:ℝ)/2:ℝ):loopCircle),w),?_⟩
    exact (annulusInclusion_localStrip negative hr q).symm


def portSigma (b : Bool) : Icc (-gap) gap :=
  ⟨if b then -gap else gap,by cases b <;> simp <;> linarith [gap_pos]⟩

def portAngle (negative b : Bool) : ℝ :=
  if b && negative then 3*Real.pi/2 else Real.pi/2

theorem localStrip_zero_phase (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (u : closedBall (0:ℝ) r) :
    localStrip negative hr (0,u)=(portSigma false,Circle.exp (portAngle negative false+(u:ℝ)/2)) := by
  have hu : |(u:ℝ)|<gap :=
    (show |(u:ℝ)|≤r from by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp u.property).trans_lt
      (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local))
  have hs : longitudinal negative 0=leftParameter negative := by simp [longitudinal]
  apply Prod.ext
  · apply Subtype.ext
    change (baseHomeomorph negative (longitudinal negative 0,(u:ℝ))).1=_
    rw [hs,base_left negative u hu]
    rfl
  · change Circle.exp ((baseHomeomorph negative (longitudinal negative 0,(u:ℝ))).2+
        epsilon negative*weight (baseHomeomorph negative (longitudinal negative 0,(u:ℝ))).1*0)=_
    rw [hs,base_left negative u hu]
    simp [portAngle]

theorem localStrip_one_phase (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (u : closedBall (0:ℝ) r) :
    localStrip negative hr (1,u)=(portSigma true,Circle.exp (portAngle negative true+(u:ℝ)/2)) := by
  have hu : |(u:ℝ)|<gap :=
    (show |(u:ℝ)|≤r from by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp u.property).trans_lt
      (hr.trans ((ExplicitProtectedTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local))
  have hs : longitudinal negative 1=rightParameter negative := by simp [longitudinal]
  apply Prod.ext
  · apply Subtype.ext
    change (baseHomeomorph negative (longitudinal negative 1,(u:ℝ))).1=_
    rw [hs,base_right negative u hu]
    rfl
  · change Circle.exp ((baseHomeomorph negative (longitudinal negative 1,(u:ℝ))).2+
        epsilon negative*weight (baseHomeomorph negative (longitudinal negative 1,(u:ℝ))).1*0)=_
    rw [hs,base_right negative u hu]
    simp only [mul_zero,add_zero,portAngle,Bool.true_and]

def portLong (negative : Bool) (r : ℝ) (b : Bool) (t : unitInterval) : Annulus :=
  (portSigma b,Circle.exp (portAngle negative b+r/2+(2*Real.pi-r)*(t:ℝ)))

theorem continuous_portLong (negative : Bool) (r : ℝ) (b : Bool) : Continuous (portLong negative r b) :=
  continuous_const.prodMk (Circle.exp.continuous.comp (by fun_prop))

theorem portLong_mem_localKept (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) : portLong negative r b t∈localKeptSet negative hr := by
  intro h
  obtain ⟨q,hq,he⟩ := (annulus_mem_openTube_iff negative hr hstrip _).mp h
  have hs := congrArg (fun p : Annulus => (p.1:ℝ)) he
  have hend : q.1=(if b then 1 else 0) := by
    cases b
    · exact (localStrip_sigma_gap_iff negative hr q).mp hs
    · exact (localStrip_sigma_neg_gap_iff negative hr q).mp hs
  have hphase : Circle.exp (portAngle negative b+(q.2:ℝ)/2)=
      Circle.exp (portAngle negative b+r/2+(2*Real.pi-r)*(t:ℝ)) := by
    have he' := congrArg Prod.snd he
    cases b
    · have ht0 : q.1=0 := by simpa using hend
      have hq' : q=(0,q.2) := Prod.ext ht0 rfl
      rw [hq',localStrip_zero_phase] at he'
      exact he'
    · have ht1 : q.1=1 := by simpa using hend
      have hq' : q=(1,q.2) := Prod.ext ht1 rfl
      rw [hq',localStrip_one_phase] at he'
      exact he'
  have hrpi : r<Real.pi := hr.trans
    ((ExplicitProtectedTube.radius_lt_width negative).trans
      (BoundaryPeriodicFamily.width_lt_local.trans (by norm_num [gap,portRadius,normalRadius]; linarith [Real.two_le_pi] : gap<Real.pi)))
  have hpos : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  have ht0 : 0≤(2*Real.pi-r)*(t:ℝ) := mul_nonneg hpos.le t.property.1
  have ht1 : (2*Real.pi-r)*(t:ℝ)≤2*Real.pi-r := mul_le_of_le_one_right hpos.le t.property.2
  have heq := Circle.exp_injOn_Ioc (a:=portAngle negative b-r/2)
    (b:=portAngle negative b+2*Real.pi-r/2) (by ring_nf; exact le_rfl)
    (⟨by linarith [(abs_lt.mp hq).1],by linarith [(abs_lt.mp hq).2]⟩ :
      portAngle negative b+(q.2:ℝ)/2∈Ioc (portAngle negative b-r/2) (portAngle negative b+2*Real.pi-r/2))
    (⟨by linarith,by linarith⟩ :
      portAngle negative b+r/2+(2*Real.pi-r)*(t:ℝ)∈Ioc (portAngle negative b-r/2) (portAngle negative b+2*Real.pi-r/2)) hphase
  linarith [(abs_lt.mp hq).2]


theorem continuous_localSeam (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (b : Bool) :
    Continuous (localSeam negative hr0 hr b) :=
  ((continuous_localStrip negative hr).comp (continuous_id.prodMk continuous_const)).subtype_mk _

def localPortLong (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) : C(unitInterval,LocalKept negative hr) :=
  ⟨fun t=>⟨portLong negative r b t,portLong_mem_localKept negative hr0 hr hstrip b t⟩,
    (continuous_portLong negative r b).subtype_mk _⟩

theorem isClosedEmbedding_localSeam (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (b : Bool) :
    IsClosedEmbedding (localSeam negative hr0 hr b) := by
  apply (continuous_localSeam negative hr0 hr b).isClosedEmbedding
  intro p q h
  exact congrArg Prod.fst ((isClosedEmbedding_localStrip negative hr).injective (congrArg Subtype.val h))

theorem isClosedEmbedding_portLong (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (b : Bool) :
    IsClosedEmbedding (portLong negative r b) := by
  have hrpi : r<Real.pi := hr.trans
    ((ExplicitProtectedTube.radius_lt_width negative).trans
      (BoundaryPeriodicFamily.width_lt_local.trans (by norm_num [gap,portRadius,normalRadius]; linarith [Real.two_le_pi] : gap<Real.pi)))
  have hpos : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  apply (continuous_portLong negative r b).isClosedEmbedding
  intro p q he
  have hp0 := mul_nonneg hpos.le p.property.1
  have hp1 := mul_le_of_le_one_right hpos.le p.property.2
  have hq0 := mul_nonneg hpos.le q.property.1
  have hq1 := mul_le_of_le_one_right hpos.le q.property.2
  have heq := Circle.exp_injOn_Icc (a:=portAngle negative b+r/2)
    (b:=portAngle negative b+2*Real.pi-r/2) (by linarith)
    (⟨by linarith,by linarith⟩ :
      portAngle negative b+r/2+(2*Real.pi-r)*(p:ℝ)∈Icc _ _)
    (⟨by linarith,by linarith⟩ :
      portAngle negative b+r/2+(2*Real.pi-r)*(q:ℝ)∈Icc _ _) (congrArg Prod.snd he)
  apply Subtype.ext
  nlinarith

/-- The frontier RELATIVE to the whole compact annulus has exactly the two
retained real-normal seam arcs as possible points. Physical port edges
appear separately when this annulus is placed in the plane. -/
theorem frontier_localKept_subset_seams (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    frontier (localKeptSet negative hr) ⊆
      range (fun t=> (localSeam negative hr0 hr false t).val) ∪
        range (fun t=> (localSeam negative hr0 hr true t).val) := by
  have hc : IsClosed (localKeptSet negative hr) :=
    (isOpenEmbedding_openTube negative hr).isOpen_range.isClosed_compl.preimage (annulusInclusion negative).continuous
  have hband : (localKeptSet negative hr)ᶜ ⊆ range (localStrip negative hr) := by
    intro p hp
    have hp' : annulusInclusion negative p∈range (openTube negative hr) := by
      exact not_not.mp hp
    obtain ⟨q,_,hq⟩ := (annulus_mem_openTube_iff negative hr hstrip p).mp hp'
    exact ⟨q,hq⟩
  have hclosure := closure_minimal hband (isClosedEmbedding_localStrip negative hr).isClosed_range
  intro p hp
  have hpD : p∈localKeptSet negative hr := hc.closure_eq ▸ frontier_subset_closure hp
  have hpC : p∈closure (localKeptSet negative hr)ᶜ :=
    frontier_subset_closure ((frontier_compl (localKeptSet negative hr)).symm ▸ hp)
  obtain ⟨q,rfl⟩ := hclosure hpC
  have hle : |(q.2:ℝ)|≤r := by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp q.2.property
  have he : |(q.2:ℝ)|=r := le_antisymm hle (le_of_not_gt (fun hlt =>
    hpD ((annulus_mem_openTube_iff negative hr hstrip _).mpr ⟨q,hlt,rfl⟩)))
  by_cases hq0 : 0≤(q.2:ℝ)
  · have he' : (q.2:ℝ)=r := (abs_of_nonneg hq0) ▸ he
    right
    refine ⟨q.1,?_⟩
    change localStrip negative hr (q.1,_) = localStrip negative hr q
    congr 1
    exact Prod.ext rfl (Subtype.ext he'.symm)
  · have he' : (q.2:ℝ)= -r := by rw [abs_of_neg (lt_of_not_ge hq0)] at he; linarith
    left
    refine ⟨q.1,?_⟩
    change localStrip negative hr (q.1,_) = localStrip negative hr q
    congr 1
    exact Prod.ext rfl (Subtype.ext he'.symm)


theorem cutCoordinates_snd_mem (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : LocalKept negative hr) :
    (cutCoordinates negative hr0 hr p).2∈Ioo (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) (rotatedPhase_arg_ne_pi negative hr0 hr p)⟩

end Poincare4D.CoreFramedTubeBridge.GeneratorAnnulusCut
