import TerminalShadowSmoothTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowSmoothPieces
open Set Metric Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open ActualPeriodicBoundarySmoothPieces

def parameters (negative : Bool) (p : E) : Coordinates :=
  (AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter negative)
    (BoundaryPeriodicLocal.rightParameter negative) p.1,0,0)

theorem parameters_contDiff (negative : Bool) : ContDiff ℝ ∞ (parameters negative) := by
  unfold parameters
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

def domain (negative : Bool) (j : Piece) : Set E :=
  square ∩ parameters negative ⁻¹' cell negative j

theorem domain_compact (negative : Bool) (j : Piece) : IsCompact (domain negative j) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    ((cell_closed negative j).preimage (parameters_contDiff negative).continuous)

theorem domains_cover (negative : Bool) : (⋃ j, domain negative j) = square := by
  ext p
  simp only [mem_iUnion,domain,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨_,hp,_⟩; exact hp
  · intro hp
    have h : parameters negative p ∈ ⋃ j, cell negative j := by rw [cells_cover]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ⟨j,hp,hj⟩

def localFormula (negative : Bool) (p : E) : Ambient :=
  let q := BoundaryPeriodicLocal.localCoordinates negative (parameters negative p)
  ((p.2*normalRadius + (2-p.2)*max q.1 0) • (Circle.exp q.2.1 : Plane),
   (p.2*normalRadius + (2-p.2)*max (-q.1) 0) • (Circle.exp q.2.2 : Plane))

def localExtension (negative : Bool) (j : Piece) (p : E) : Ambient :=
  let q := parameters negative p
  ((p.2*normalRadius + (2-p.2)*(if j.2.2 then sigmaBranch negative j.1 q else 0)) •
      (Circle.exp (firstAngle negative j.1 j.2.1 q) : Plane),
   (p.2*normalRadius + (2-p.2)*(if j.2.2 then 0 else -sigmaBranch negative j.1 q)) •
      (Circle.exp (secondAngle negative j.1 j.2.1 q) : Plane))

theorem localExtension_contDiff (negative : Bool) (j : Piece) :
    ContDiff ℝ ∞ (localExtension negative j) := by
  have hs := (contDiff_sigmaBranch negative j.1).comp (parameters_contDiff negative)
  have hf := (contDiff_phase (contDiff_firstAngle negative j.1 j.2.1)).comp (parameters_contDiff negative)
  have hg := (contDiff_phase (contDiff_secondAngle negative j.1 j.2.1)).comp (parameters_contDiff negative)
  have ht : ContDiff ℝ ∞ (fun p : E => p.2*normalRadius) := by fun_prop
  have hu : ContDiff ℝ ∞ (fun p : E => 2-p.2) := by fun_prop
  change ContDiff ℝ ∞ (fun p => localExtension negative j p)
  cases hb : j.2.2
  · simpa only [localExtension,hb,Bool.false_eq_true,ite_false,mul_zero,add_zero,Pi.smul_apply',Pi.smul_def',Function.comp_def,Pi.neg_apply] using
      (ht.smul hf).prodMk ((ht.add (hu.mul hs.neg)).smul hg)
  · simpa only [localExtension,hb,ite_true,mul_zero,add_zero,Pi.smul_apply',Pi.smul_def',Function.comp_def,Pi.neg_apply] using
      ((ht.add (hu.mul hs)).smul hf).prodMk (ht.smul hg)

theorem localExtension_agrees (negative : Bool) (j : Piece) (p : E)
    (hp : p ∈ domain negative j) : localExtension negative j p = localFormula negative p := by
  have hc := hp.2
  rw [localFormula,localCoordinates_eq_branch negative j _ hc]
  have hs := hc.2
  cases hb : j.2.2
  · have h : sigmaBranch negative j.1 (parameters negative p) ≤ 0 := by
      simpa only [hb,Bool.false_eq_true,ite_false,mem_preimage,mem_Iic] using hs
    simp [localExtension,hb,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · have h : 0 ≤ sigmaBranch negative j.1 (parameters negative p) := by
      simpa only [hb,ite_true,mem_preimage,mem_Ici] using hs
    simp [localExtension,hb,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem localPhysicalRay_formula (negative : Bool) (s t : I) :
    localPhysicalRay negative s t = localFormula negative (s,t) := by
  let p : Coordinates := parameters negative (s,t)
  have hp : (BoundaryPeriodicLocal.localCoordinates negative p).1 ∈
      Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap :=
    BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
      (BoundaryPeriodicLocal.longitudinal_mem negative s) (by simpa using BoundaryPeriodicLocal.gap_pos)
  have he : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (TwoKinkGeneratorTubes.oldLocalCore negative s) = localPhysical negative p :=
    localRepresentative_realization negative p hp
  have ht : localPhysicalRay negative s t = LocalPlumbingRetraction.homotopyAmbient
      GlobalPlumbingRetraction.C (unitInterval.symm t,localPhysical negative p) := by
    change ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius))
      (GlobalPlumbingRetraction.localHomotopy negative
        (unitInterval.symm t,TwoKinkGeneratorTubes.oldLocalCore negative s)) : Ambient) = _
    rw [GlobalPlumbingRetraction.localHomotopy,Homeomorph.apply_symm_apply]
    change LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
      (unitInterval.symm t,KinkyPlumbing.closedRealization negative _
        (TwoKinkGeneratorTubes.oldLocalCore negative s)) = _
    rw [he]
  rw [ht,show GlobalPlumbingRetraction.C = 2 by norm_num [GlobalPlumbingRetraction.C,portRadius,normalRadius]]
  let q := BoundaryPeriodicLocal.localCoordinates negative p
  let u : Icc (-normalRadius) normalRadius := ⟨q.1,by
    have hg : BoundaryPeriodicLocal.gap = normalRadius := by norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
    simpa only [hg] using hp⟩
  let φ : LocalPlumbingBoundary.Phase := ⟨Circle.exp q.2.1,by simp⟩
  let ψ : LocalPlumbingBoundary.Phase := ⟨Circle.exp q.2.2,by simp⟩
  have h := LocalPlumbingInwardCollar.homotopy_boundary_formula
    (by norm_num : 0 < normalRadius) u (unitInterval.symm t) φ ψ
  change LocalPlumbingRetraction.homotopyAmbient 2
    (unitInterval.symm t,LocalPlumbingInwardCollar.boundaryAmbient normalRadius u φ ψ) = _
  rw [h]
  dsimp [LocalPlumbingInwardCollar.firstRadius,LocalPlumbingInwardCollar.secondRadius,
    LocalPlumbingInwardCollar.lowerRadius,localFormula,u,φ,ψ,q,p]
  simp only [sub_sub_cancel,show (1:ℝ)+(1-(t:ℝ)) = 2-(t:ℝ) by ring]

theorem localPieces (negative : Bool) : ∃ (D : Piece → Set E) (F : Piece → E → Ambient),
    (⋃ j, D j) = square ∧ (∀ j, IsCompact (D j) ∧ ContDiff ℝ ∞ (F j) ∧
      ∀ s t : I, ((s:ℝ),(t:ℝ)) ∈ D j → F j (s,t) = localPhysicalRay negative s t) := by
  refine ⟨domain negative,localExtension negative,domains_cover negative,?_⟩
  intro j
  exact ⟨domain_compact negative j,localExtension_contDiff negative j,
    fun s t h => (localExtension_agrees negative j _ h).trans (localPhysicalRay_formula negative s t).symm⟩
end Poincare4D.ActualTerminalShadowSmoothPieces
