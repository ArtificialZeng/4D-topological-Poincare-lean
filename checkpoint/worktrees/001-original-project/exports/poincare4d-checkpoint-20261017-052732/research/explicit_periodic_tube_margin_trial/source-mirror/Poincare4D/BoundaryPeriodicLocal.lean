import Poincare4D.BoundaryLocalFlowbox

/-! Actual local band coordinates with prescribed full port-face phases.
The ambient real coordinate changes are global homeomorphisms. Their
physical boundary map uses the actual closed crossing at the two ends. -/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.BoundaryPeriodicLocal

abbrev Coordinates := ℝ × ℝ × ℝ
def gap : ℝ := portRadius - normalRadius
theorem gap_pos : 0 < gap := by norm_num [gap, portRadius, normalRadius]

def negativeBaseMap (p : ℝ × ℝ) : ℝ × ℝ :=
  ((BoundaryLocalFlowbox.graph (p.1+p.2/2)-p.1+p.2/2)/2,
    (BoundaryLocalFlowbox.graph (p.1+p.2/2)+p.1+3*p.2/2)/2)

def negativeBaseInverse (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2-p.1-(p.2+p.1-BoundaryLocalFlowbox.graph (p.2-p.1))/2,
    p.2+p.1-BoundaryLocalFlowbox.graph (p.2-p.1))

def negativeBaseHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := negativeBaseMap
  invFun := negativeBaseInverse
  left_inv p := by
    have ht : (negativeBaseMap p).2-(negativeBaseMap p).1 = p.1+p.2/2 := by
      dsimp [negativeBaseMap]; ring
    apply Prod.ext <;> dsimp only [negativeBaseInverse] <;> rw [ht] <;>
      dsimp [negativeBaseMap] <;> ring
  right_inv p := by
    have ht : (negativeBaseInverse p).1+(negativeBaseInverse p).2/2 = p.2-p.1 := by
      dsimp [negativeBaseInverse]; ring
    apply Prod.ext <;> dsimp only [negativeBaseMap] <;> rw [ht] <;>
      dsimp [negativeBaseInverse] <;> ring
  continuous_toFun := by unfold negativeBaseMap; fun_prop
  continuous_invFun := by unfold negativeBaseInverse; fun_prop

def positiveBaseHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (-p.1, Real.pi/2+p.2/2)
  invFun p := (-p.1, 2*p.2-Real.pi)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def baseHomeomorph (negative : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  if negative then negativeBaseHomeomorph else positiveBaseHomeomorph

def liftedBaseHomeomorph (negative : Bool) : Coordinates ≃ₜ Coordinates where
  toFun p := ((baseHomeomorph negative (p.1,p.2.1)).1,
    (baseHomeomorph negative (p.1,p.2.1)).2,p.2.2)
  invFun p := (((baseHomeomorph negative).symm (p.1,p.2.1)).1,
    ((baseHomeomorph negative).symm (p.1,p.2.1)).2,p.2.2)
  left_inv p := by
    have h := (baseHomeomorph negative).symm_apply_apply (p.1,p.2.1)
    change (((baseHomeomorph negative).symm (baseHomeomorph negative (p.1,p.2.1))).1,
      ((baseHomeomorph negative).symm (baseHomeomorph negative (p.1,p.2.1))).2,p.2.2) = p
    rw [h]
  right_inv p := by
    have h := (baseHomeomorph negative).apply_symm_apply (p.1,p.2.1)
    change (((baseHomeomorph negative) ((baseHomeomorph negative).symm (p.1,p.2.1))).1,
      ((baseHomeomorph negative) ((baseHomeomorph negative).symm (p.1,p.2.1))).2,p.2.2) = p
    rw [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def epsilon (negative : Bool) : ℝ := if negative then -1 else 1
def phaseConstant (negative : Bool) : ℝ := if negative then 0 else Real.pi
def weight (σ : ℝ) : ℝ := min 1 (max 0 ((gap/2-σ)/gap))

@[fun_prop] theorem continuous_weight : Continuous weight := by unfold weight; fun_prop
@[simp] theorem weight_gap : weight gap = 0 := by norm_num [weight, gap, portRadius, normalRadius]
@[simp] theorem weight_neg_gap : weight (-gap) = 1 := by norm_num [weight, gap, portRadius, normalRadius]

def angleMap (negative : Bool) (p : Coordinates) : Coordinates :=
  (p.1,p.2.1+epsilon negative*weight p.1*p.2.2,
    -epsilon negative*p.2.1+phaseConstant negative+(1-weight p.1)*p.2.2)

def angleInverse (negative : Bool) (p : Coordinates) : Coordinates :=
  let v := p.2.2+epsilon negative*p.2.1-phaseConstant negative
  (p.1,p.2.1-epsilon negative*weight p.1*v,v)

def angleHomeomorph (negative : Bool) : Coordinates ≃ₜ Coordinates where
  toFun := angleMap negative
  invFun := angleInverse negative
  left_inv p := by
    cases negative <;> ext <;> dsimp [angleMap, angleInverse, epsilon, phaseConstant] <;> ring
  right_inv p := by
    cases negative <;> ext <;> dsimp [angleMap, angleInverse, epsilon, phaseConstant] <;> ring
  continuous_toFun := by unfold angleMap; fun_prop
  continuous_invFun := by unfold angleInverse; fun_prop

def localCoordinates (negative : Bool) : Coordinates ≃ₜ Coordinates :=
  (liftedBaseHomeomorph negative).trans (angleHomeomorph negative)

def leftParameter (negative : Bool) : ℝ := if negative then Real.pi/2-gap else -gap
def rightParameter (negative : Bool) : ℝ := if negative then 3*Real.pi/2+gap else gap

theorem base_left (negative : Bool) (u : ℝ) (hu : |u| < gap) :
    baseHomeomorph negative (leftParameter negative,u) = (gap,Real.pi/2+u/2) := by
  cases negative
  · ext <;> simp [baseHomeomorph, leftParameter, positiveBaseHomeomorph]
  · have ht : Real.pi/2-gap+u/2 ≤ Real.pi/2 := by
      have h := (abs_lt.mp hu).2
      linarith [gap_pos]
    change negativeBaseMap (Real.pi/2-gap,u) = _
    simp only [negativeBaseMap, BoundaryLocalFlowbox.graph_left ht]
    ext <;> ring

theorem base_right (negative : Bool) (u : ℝ) (hu : |u| < gap) :
    baseHomeomorph negative (rightParameter negative,u) =
      (-gap,(if negative then 3*Real.pi/2 else Real.pi/2)+u/2) := by
  cases negative
  · ext <;> simp [baseHomeomorph, rightParameter, positiveBaseHomeomorph]
  · have ht : 3*Real.pi/2 ≤ 3*Real.pi/2+gap+u/2 := by
      have h := (abs_lt.mp hu).1
      linarith [gap_pos]
    change negativeBaseMap (3*Real.pi/2+gap,u) = (-gap,3*Real.pi/2+u/2)
    simp only [negativeBaseMap, BoundaryLocalFlowbox.graph_right ht]
    ext <;> ring

theorem coordinates_left (negative : Bool) (u v : ℝ) (hu : |u| < gap) :
    localCoordinates negative (leftParameter negative,u,v) =
      (gap,Real.pi/2+u/2,Real.pi/2-epsilon negative*u/2+v) := by
  change angleMap negative
    ((baseHomeomorph negative (leftParameter negative,u)).1,
      (baseHomeomorph negative (leftParameter negative,u)).2,v) = _
  rw [base_left negative u hu]
  cases negative <;> ext <;> simp [angleMap, epsilon, phaseConstant] <;> ring

theorem coordinates_right (negative : Bool) (u v : ℝ) (hu : |u| < gap) :
    localCoordinates negative (rightParameter negative,u,v) =
      (-gap,(if negative then 3*Real.pi/2+u/2-v else Real.pi/2+u/2+v),
        (if negative then 3*Real.pi/2+u/2 else Real.pi/2-u/2)) := by
  change angleMap negative
    ((baseHomeomorph negative (rightParameter negative,u)).1,
      (baseHomeomorph negative (rightParameter negative,u)).2,v) = _
  rw [base_right negative u hu]
  cases negative <;> ext <;> simp [angleMap, epsilon, phaseConstant] <;> ring

def shiftedCoordinates (negative : Bool) (c d : ℝ) : Coordinates ≃ₜ Coordinates :=
  (localCoordinates negative).trans (BoundaryLocalFlowbox.angleShift c d)

def chartDomain (negative : Bool) (c d : ℝ) : Set Coordinates :=
  shiftedCoordinates negative c d ⁻¹' BoundaryLocalFlowbox.box

theorem isOpen_chartDomain (negative : Bool) (c d : ℝ) : IsOpen (chartDomain negative c d) :=
  BoundaryLocalFlowbox.isOpen_box.preimage (shiftedCoordinates negative c d).continuous

def chartCoordinates (negative : Bool) (c d : ℝ) :
    chartDomain negative c d ≃ₜ BoundaryLocalFlowbox.AngleCoordinates :=
  (((shiftedCoordinates negative c d).image (chartDomain negative c d)).trans
    (Homeomorph.setCongr ((shiftedCoordinates negative c d).image_preimage
      BoundaryLocalFlowbox.box))).trans BoundaryLocalFlowbox.boxCoordinates

@[simp] theorem chartCoordinates_sigma (negative : Bool) (c d : ℝ) (p : chartDomain negative c d) :
    ((chartCoordinates negative c d p).1 : ℝ) = (localCoordinates negative p).1 := rfl

@[simp] theorem chartCoordinates_first_angle (negative : Bool) (c d : ℝ)
    (p : chartDomain negative c d) :
    ((chartCoordinates negative c d p).2.1 : ℝ) = (localCoordinates negative p).2.1-c := rfl

@[simp] theorem chartCoordinates_second_angle (negative : Bool) (c d : ℝ)
    (p : chartDomain negative c d) :
    ((chartCoordinates negative c d p).2.2 : ℝ) = (localCoordinates negative p).2.2-d := rfl

theorem chartDomain_sigma (negative : Bool) (c d : ℝ) (p : chartDomain negative c d) :
    (localCoordinates negative p).1 ∈ Ioo (-gap) gap :=
  (chartCoordinates negative c d p).1.2

def boundaryChart (negative : Bool) (c d : ℝ) : chartDomain negative c d →
    GlobalPlumbingBoundaryDefs.BoundarySpace negative :=
  LocalPlumbingBoundary.boundaryChart negative ∘ BoundaryLocalFlowbox.angleChart c d ∘
    chartCoordinates negative c d

theorem isOpenEmbedding_boundaryChart (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (boundaryChart negative c d) :=
  (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart negative).comp
    ((BoundaryLocalFlowbox.isOpenEmbedding_angleChart c d).comp
      (chartCoordinates negative c d).isOpenEmbedding)

theorem closed_radii {σ : ℝ} (hσ : σ ∈ Icc (-gap) gap) :
    normalRadius ≤ LocalPlumbingBoundary.firstRadius normalRadius σ ∧
    normalRadius ≤ LocalPlumbingBoundary.secondRadius normalRadius σ ∧
    LocalPlumbingBoundary.firstRadius normalRadius σ ≤ portRadius ∧
    LocalPlumbingBoundary.secondRadius normalRadius σ ≤ portRadius ∧
    (LocalPlumbingBoundary.firstRadius normalRadius σ = normalRadius ∨
      LocalPlumbingBoundary.secondRadius normalRadius σ = normalRadius) := by
  have hg := gap_pos.le
  have h1 : max σ 0 ≤ gap := max_le hσ.2 hg
  have h2 : max (-σ) 0 ≤ gap := max_le (by linarith [hσ.1]) hg
  refine ⟨by dsimp [LocalPlumbingBoundary.firstRadius]; linarith [le_max_right σ 0],
    by dsimp [LocalPlumbingBoundary.secondRadius]; linarith [le_max_right (-σ) 0], ?_, ?_, ?_⟩
  · dsimp [LocalPlumbingBoundary.firstRadius]
    dsimp [gap] at h1
    linarith
  · dsimp [LocalPlumbingBoundary.secondRadius]
    dsimp [gap] at h2
    linarith
  · by_cases hs : 0 ≤ σ
    · right; simp [LocalPlumbingBoundary.secondRadius, max_eq_right (neg_nonpos.mpr hs)]
    · left; simp [LocalPlumbingBoundary.firstRadius, max_eq_right (le_of_not_ge hs)]

def polarMap (q : Coordinates) : Ambient :=
  (LocalPlumbingBoundary.firstRadius normalRadius q.1 • (Circle.exp q.2.1 : Plane),
    LocalPlumbingBoundary.secondRadius normalRadius q.1 • (Circle.exp q.2.2 : Plane))

@[fun_prop] theorem continuous_polarMap : Continuous polarMap := by
  unfold polarMap LocalPlumbingBoundary.firstRadius LocalPlumbingBoundary.secondRadius
  fun_prop

theorem polarMap_mem (q : Coordinates) (hq : q.1 ∈ Icc (-gap) gap) :
    polarMap q ∈ GlobalPlumbingBoundaryLoop.PhysicalBoundary := by
  have hb := closed_radii hq
  have h1 : ‖(polarMap q).1‖ = LocalPlumbingBoundary.firstRadius normalRadius q.1 := by
    rw [polarMap, norm_smul, Real.norm_eq_abs, abs_of_pos ((by norm_num : 0 < normalRadius).trans_le hb.1),
      Circle.norm_coe, mul_one]
  have h2 : ‖(polarMap q).2‖ = LocalPlumbingBoundary.secondRadius normalRadius q.1 := by
    rw [polarMap, norm_smul, Real.norm_eq_abs, abs_of_pos ((by norm_num : 0 < normalRadius).trans_le hb.2.1),
      Circle.norm_coe, mul_one]
  change ((‖(polarMap q).1‖ ≤ portRadius ∧ ‖(polarMap q).2‖ ≤ normalRadius) ∨
    (‖(polarMap q).1‖ ≤ normalRadius ∧ ‖(polarMap q).2‖ ≤ portRadius)) ∧
      normalRadius ≤ ‖(polarMap q).1‖ ∧ normalRadius ≤ ‖(polarMap q).2‖
  rw [h1,h2]
  refine ⟨?_,hb.1,hb.2.1⟩
  exact hb.2.2.2.2.elim (fun h => Or.inr ⟨h.le,hb.2.2.2.1⟩)
    (fun h => Or.inl ⟨hb.2.2.1,h.le⟩)

def physicalPoint (q : Coordinates) (hq : q.1 ∈ Icc (-gap) gap) :
    GlobalPlumbingBoundaryLoop.PhysicalBoundary := ⟨polarMap q,polarMap_mem q hq⟩

def closedBoundaryPoint (negative : Bool) (p : Coordinates)
    (hp : (localCoordinates negative p).1 ∈ Icc (-gap) gap) :
    GlobalPlumbingBoundaryDefs.BoundarySpace negative :=
  GlobalPlumbingBoundaryLoop.localBoundaryMap negative (physicalPoint (localCoordinates negative p) hp)

theorem boundaryChart_physical (negative : Bool) (c d : ℝ) (p : chartDomain negative c d) :
    ((LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
      (by norm_num : normalRadius < portRadius)
        (BoundaryLocalFlowbox.angleChart c d (chartCoordinates negative c d p)) :
          LocalPlumbingBoundary.lateralSet normalRadius portRadius) : Ambient) =
      polarMap (localCoordinates negative p) := by
  rw [LocalPlumbingBoundary.lateralHomeomorph_apply_coe]
  change (LocalPlumbingBoundary.firstRadius normalRadius ((chartCoordinates negative c d p).1:ℝ) •
      (BoundaryPhaseCoordinates.phaseWindow c (chartCoordinates negative c d p).2.1 : Plane),
    LocalPlumbingBoundary.secondRadius normalRadius ((chartCoordinates negative c d p).1:ℝ) •
      (BoundaryPhaseCoordinates.phaseWindow d (chartCoordinates negative c d p).2.2 : Plane)) = _
  rw [BoundaryPhaseCoordinates.phaseWindow_coe,BoundaryPhaseCoordinates.phaseWindow_coe,
    chartCoordinates_sigma,chartCoordinates_first_angle,chartCoordinates_second_angle]
  have h1 : c+((localCoordinates negative p).2.1-c) = (localCoordinates negative p).2.1 := by ring
  have h2 : d+((localCoordinates negative p).2.2-d) = (localCoordinates negative p).2.2 := by ring
  rw [h1,h2]
  rfl

/-- The open chart is the restriction of the same actual closed physical
boundary map, with all transverse coordinates retained. -/
theorem boundaryChart_eq_closedBoundaryPoint (negative : Bool) (c d : ℝ)
    (p : chartDomain negative c d)
    (hp : (localCoordinates negative p).1 ∈ Icc (-gap) gap) :
    boundaryChart negative c d p = closedBoundaryPoint negative p hp := by
  apply Subtype.ext
  apply congrArg (localInclusion negative)
  apply (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective)
  have h : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative p) hp)) = polarMap (localCoordinates negative p) :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (LocalPlumbingBoundary.lateralLocal negative
        (LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
          (by norm_num : normalRadius < portRadius)
            (BoundaryLocalFlowbox.angleChart c d (chartCoordinates negative c d p)))) =
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative (physicalPoint (localCoordinates negative p) hp))
  rw [LocalPlumbingBoundary.realization_lateralLocal,h]
  exact boundaryChart_physical negative c d p

theorem left_lt_right (negative : Bool) : leftParameter negative < rightParameter negative := by
  cases negative <;> dsimp [leftParameter,rightParameter] <;> linarith [gap_pos,Real.pi_pos]

def longitudinal (negative : Bool) (t : unitInterval) : ℝ :=
  AffineMap.lineMap (leftParameter negative) (rightParameter negative) (t : ℝ)

@[simp] theorem longitudinal_zero (negative : Bool) : longitudinal negative 0 = leftParameter negative := by
  simp [longitudinal]
@[simp] theorem longitudinal_one (negative : Bool) : longitudinal negative 1 = rightParameter negative := by
  simp [longitudinal]

theorem longitudinal_mem (negative : Bool) (t : unitInterval) :
    longitudinal negative t ∈ Icc (leftParameter negative) (rightParameter negative) :=
  (convex_Icc _ _).lineMap_mem ⟨le_rfl,(left_lt_right negative).le⟩
    ⟨(left_lt_right negative).le,le_rfl⟩ t.2

theorem sigma_mem_of_between (negative : Bool) (s u v : ℝ)
    (hs : s ∈ Icc (leftParameter negative) (rightParameter negative)) (hu : |u| < gap) :
    (localCoordinates negative (s,u,v)).1 ∈ Icc (-gap) gap := by
  change (baseHomeomorph negative (s,u)).1 ∈ Icc (-gap) gap
  have hu0 := (abs_lt.mp hu).1
  have hu1 := (abs_lt.mp hu).2
  cases negative
  · change -s ∈ Icc (-gap) gap
    change -gap ≤ s ∧ s ≤ gap at hs
    constructor <;> linarith [hs.1,hs.2]
  · change (negativeBaseMap (s,u)).1 ∈ Icc (-gap) gap
    change Real.pi/2-gap ≤ s ∧ s ≤ 3*Real.pi/2+gap at hs
    by_cases hl : s+u/2 ≤ Real.pi/2
    · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_left hl]
      constructor <;> linarith [hs.1,hs.2,gap_pos]
    · by_cases hr : s+u/2 ≤ 3*Real.pi/2
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) hr]
        constructor <;> linarith [gap_pos]
      · simp only [negativeBaseMap,BoundaryLocalFlowbox.graph_right (le_of_not_ge hr)]
        constructor <;> linarith [hs.1,hs.2,gap_pos]

abbrev Transverse := Ioo (-gap) gap × ℝ

def closedArcPoint (negative : Bool) (t : unitInterval) (q : Transverse) :
    GlobalPlumbingBoundaryDefs.BoundarySpace negative :=
  closedBoundaryPoint negative (longitudinal negative t,q.1,q.2)
    (sigma_mem_of_between negative _ _ _ (longitudinal_mem negative t) (abs_lt.mpr q.1.2))

theorem continuous_closedArcPoint (negative : Bool) :
    Continuous (fun p : unitInterval × Transverse => closedArcPoint negative p.1 p.2) := by
  have h : Continuous (fun p : unitInterval × Transverse =>
      (longitudinal negative p.1,(p.2.1 : ℝ),p.2.2)) := by
    unfold longitudinal
    fun_prop
  exact (GlobalPlumbingBoundaryLoop.continuous_localBoundaryMap negative).comp
    ((continuous_polarMap.comp ((localCoordinates negative).continuous.comp h)).subtype_mk _)

def baseAngle (side : Bool) (u : ℝ) : ℝ :=
  Real.pi/2 + if side then -u/2 else u/2

def normalAngle (negative side : Bool) (u v : ℝ) : ℝ :=
  Real.pi/2 + (if side then epsilon negative*u/2 else -epsilon negative*u/2) + v

def endPort (negative side : Bool) (u v : ℝ) : Torus :=
  (⟨portRadius • (Circle.exp (baseAngle side u) : Plane),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < portRadius),
        Circle.norm_coe,mul_one])⟩,
   ⟨normalRadius • (Circle.exp (normalAngle negative side u v) : Plane),
    mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < normalRadius),
        Circle.norm_coe,mul_one])⟩)

theorem endPort_normal_norm (negative side : Bool) (u v : ℝ) :
    ‖((endPort negative side u v).2 : Plane)‖ = normalRadius := by
  change ‖normalRadius • (Circle.exp _ : Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < normalRadius),
    Circle.norm_coe,mul_one]

theorem endPort_base_formula (negative side : Bool) (u v : ℝ) :
    ((endPort negative side u v).1 : Plane) =
      (Complex.I*(portRadius:ℂ)) * (Circle.exp (if side then -u/2 else u/2) : Plane) := by
  have hi : (Circle.exp (Real.pi/2) : Plane) = Complex.I := by
    simpa only [BoundaryPhaseCoordinates.phaseWindow_zero] using
      BoundaryPhaseCoordinates.phaseWindow_pi_div_two_zero
  change portRadius • (Circle.exp (Real.pi/2+_) : Plane) = _
  rw [Circle.exp_add,Circle.coe_mul,hi]
  simp only [Complex.real_smul]
  ring

theorem endPort_normal_formula (negative side : Bool) (u v : ℝ) :
    ((endPort negative side u v).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+
        (if side then epsilon negative*u/2 else -epsilon negative*u/2)+v) : Plane) := rfl

theorem polar_left (a b : ℝ) :
    polarMap (gap,a,b) = (portRadius • (Circle.exp a : Plane),normalRadius • (Circle.exp b : Plane)) := by
  norm_num [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
    gap,portRadius,normalRadius]

theorem polar_right (a b : ℝ) :
    polarMap (-gap,a,b) = (normalRadius • (Circle.exp a : Plane),portRadius • (Circle.exp b : Plane)) := by
  norm_num [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,
    gap,portRadius,normalRadius]

theorem physical_left (negative : Bool) (u v : ℝ) (hu : |u| < gap) :
    polarMap (localCoordinates negative (leftParameter negative,u,v)) =
      (((endPort negative false u v).1 : Plane),((endPort negative false u v).2 : Plane)) := by
  rw [coordinates_left negative u v hu,polar_left]
  have hn : normalAngle negative false u v = Real.pi/2-epsilon negative*u/2+v := by
    dsimp [normalAngle]; ring
  change (portRadius • (Circle.exp (Real.pi/2+u/2) : Plane),
    normalRadius • (Circle.exp (Real.pi/2-epsilon negative*u/2+v) : Plane)) =
    (portRadius • (Circle.exp (baseAngle false u) : Plane),
      normalRadius • (Circle.exp (normalAngle negative false u v) : Plane))
  rw [hn]
  rfl

theorem exp_two_pi_sub (a : ℝ) :
    (Circle.exp (2*Real.pi-a) : Plane) =
      KinkyPlumbing.planeTwist true (Circle.exp a : Plane) := by
  rw [show 2*Real.pi-a = -a+2*Real.pi by ring,Circle.exp_add_two_pi,
    Circle.exp_neg,Circle.coe_inv_eq_conj]
  rfl

theorem physical_right (negative : Bool) (u v : ℝ) (hu : |u| < gap) :
    polarMap (localCoordinates negative (rightParameter negative,u,v)) =
      KinkyPlumbing.signedSwap negative
        (((endPort negative true u v).1 : Plane),((endPort negative true u v).2 : Plane)) := by
  rw [coordinates_right negative u v hu,polar_right]
  cases negative
  · have hn : normalAngle false true u v = Real.pi/2+u/2+v := by dsimp [normalAngle,epsilon]; ring
    have hb : baseAngle true u = Real.pi/2-u/2 := by dsimp [baseAngle]; ring
    change (normalRadius • (Circle.exp (Real.pi/2+u/2+v) : Plane),
      portRadius • (Circle.exp (Real.pi/2-u/2) : Plane)) =
      (normalRadius • (Circle.exp (normalAngle false true u v) : Plane),
        portRadius • (Circle.exp (baseAngle true u) : Plane))
    rw [hn,hb]
  · have hn : normalAngle true true u v = Real.pi/2-u/2+v := by dsimp [normalAngle,epsilon]; ring
    have hb : baseAngle true u = Real.pi/2-u/2 := by dsimp [baseAngle]; ring
    change (normalRadius • (Circle.exp (3*Real.pi/2+u/2-v) : Plane),
      portRadius • (Circle.exp (3*Real.pi/2+u/2) : Plane)) =
      (KinkyPlumbing.planeTwist true (normalRadius • (Circle.exp (normalAngle true true u v) : Plane)),
       KinkyPlumbing.planeTwist true (portRadius • (Circle.exp (baseAngle true u) : Plane)))
    rw [hn,hb,(KinkyPlumbing.planeTwist true).map_smul,(KinkyPlumbing.planeTwist true).map_smul]
    rw [show 3*Real.pi/2+u/2-v = 2*Real.pi-(Real.pi/2-u/2+v) by ring,
      show 3*Real.pi/2+u/2 = 2*Real.pi-(Real.pi/2-u/2) by ring,
      exp_two_pi_sub,exp_two_pi_sub]

def portBoundaryPoint (negative side : Bool) (u v : ℝ) :
    GlobalPlumbingBoundaryDefs.BoundarySpace negative :=
  ⟨localInclusion negative (localPorts negative (side,endPort negative side u v)), by
    apply (GlobalPlumbingBoundaryDefs.localInclusion_mem_iff negative _).mpr
    change ¬ _ ∈ GlobalPlumbingInterior.localGood negative
    rw [GlobalPlumbingInterior.localGood_port]
    exact not_lt_of_ge (endPort_normal_norm negative side u v).ge⟩

theorem portBoundaryPoint_outside (negative side : Bool) (u v : ℝ) :
    (portBoundaryPoint negative side u v : Space negative) =
      outsideInclusion negative (outsidePort side (endPort negative side u v)) :=
  innerPort_coherence negative (side,endPort negative side u v)

theorem localBoundaryMap_port (negative side : Bool)
    (p : GlobalPlumbingBoundaryLoop.PhysicalBoundary) (u v : ℝ)
    (hp : (p:Ambient) = if side then KinkyPlumbing.signedSwap negative
      (((endPort negative side u v).1 : Plane),((endPort negative side u v).2 : Plane))
      else (((endPort negative side u v).1 : Plane),((endPort negative side u v).2 : Plane))) :
    GlobalPlumbingBoundaryLoop.localBoundaryMap negative p = portBoundaryPoint negative side u v := by
  apply Subtype.ext
  apply congrArg (localInclusion negative)
  apply (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).injective)
  have h : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative p) = (p:Ambient) :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
  change KinkyPlumbing.closedRealization negative (by norm_num) _ =
    KinkyPlumbing.closedRealization negative (by norm_num) _
  rw [h,GlobalPlumbingCore.localPorts_realization]
  exact hp

theorem closedArcPoint_zero (negative : Bool) (q : Transverse) :
    closedArcPoint negative 0 q = portBoundaryPoint negative false q.1 q.2 := by
  apply localBoundaryMap_port
  change polarMap (localCoordinates negative (longitudinal negative 0,(q.1:ℝ),q.2)) = _
  rw [longitudinal_zero,physical_left negative _ _ (abs_lt.mpr q.1.2)]
  rfl

theorem closedArcPoint_one (negative : Bool) (q : Transverse) :
    closedArcPoint negative 1 q = portBoundaryPoint negative true q.1 q.2 := by
  apply localBoundaryMap_port
  change polarMap (localCoordinates negative (longitudinal negative 1,(q.1:ℝ),q.2)) = _
  rw [longitudinal_one,physical_right negative _ _ (abs_lt.mpr q.1.2)]
  rfl

theorem closedArcPoint_zero_outside (negative : Bool) (q : Transverse) :
    (closedArcPoint negative 0 q : Space negative) =
      outsideInclusion negative (outsidePort false (endPort negative false q.1 q.2)) := by
  rw [closedArcPoint_zero]
  exact portBoundaryPoint_outside negative false q.1 q.2

theorem closedArcPoint_one_outside (negative : Bool) (q : Transverse) :
    (closedArcPoint negative 1 q : Space negative) =
      outsideInclusion negative (outsidePort true (endPort negative true q.1 q.2)) := by
  rw [closedArcPoint_one]
  exact portBoundaryPoint_outside negative true q.1 q.2

end Poincare4D.BoundaryPeriodicLocal
