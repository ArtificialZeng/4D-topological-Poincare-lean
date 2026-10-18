import Poincare4D.RadialBodyBall
import Poincare4D.SphereDiskExtension
import Poincare4D.FlatFaceSphereChart

/-! The genuine open spherical dome chart of the independent radial cap.
Its whole marked closed disk will be compared with a complete cylinder face. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardCapAttachment
open Set Metric Topology
open StandardDottedComplement

abbrev E3 := CocoreBall.E3
abbrev S2 := sphere (0:E3) 1
abbrev CapBoundary (ε:ℝ) := frontier (cap ε)

def domeDomain (ε:ℝ) : Set ℂ := {w | ε^2+‖w‖^2<1}

theorem isOpen_domeDomain (ε:ℝ) : IsOpen (domeDomain ε) := by
  exact isOpen_lt (continuous_const.add (continuous_norm.pow 2)) continuous_const

def upperBoundary (ε:ℝ) : Set (CapBoundary ε) := {p | ε<(p.val:E3) 0}

theorem isOpen_upperBoundary (ε:ℝ) : IsOpen (upperBoundary ε) := by
  exact isOpen_lt continuous_const (by fun_prop)

theorem frontier_cap_of_height {ε:ℝ} (x:E3) (hx:ε<x 0) :
    x∈frontier (cap ε) ↔ x∈sphere (0:E3) 1 := by
  let U:Set E3:={x | ε<x 0}
  have hU:IsOpen U:=isOpen_lt continuous_const (by fun_prop)
  have he:cap ε∩U=closedBall (0:E3) 1∩U := by
    ext y
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨⟨h.1,(show ε<y 0 from h.2).le⟩,h.2⟩
  have hf:frontier (cap ε)∩U=frontier (closedBall (0:E3) 1)∩U := by
    rw [←frontier_inter_open_inter hU,he,frontier_inter_open_inter hU]
  have hm:=Set.ext_iff.mp hf x
  have hxU:x∈U:=hx
  simpa only [mem_inter_iff,hxU,and_true,frontier_closedBall (0:E3) (by norm_num : (1:ℝ)≠0)] using hm

def domePoint (w:ℂ) : E3 := CocoreBall.linearCoordinates (Real.sqrt (1-‖w‖^2),w)

theorem norm_domePoint {ε:ℝ} {w:ℂ} (hw:w∈domeDomain ε) : ‖domePoint w‖=1 := by
  have hn:=CocoreBall.norm_linearCoordinates_sq (Real.sqrt (1-‖w‖^2),w)
  have hs:0≤1-‖w‖^2 := by have :=sq_nonneg ε; change ε^2+‖w‖^2<1 at hw; linarith
  rw [Real.sq_sqrt hs] at hn
  change ‖domePoint w‖^2=1-‖w‖^2+‖w‖^2 at hn
  nlinarith [norm_nonneg (domePoint w)]

theorem domePoint_height {ε:ℝ} (hε:0<ε) {w:ℂ} (hw:w∈domeDomain ε) :
    ε<(domePoint w) 0 := by
  change ε<Real.sqrt (1-‖w‖^2)
  apply (Real.lt_sqrt hε.le).mpr
  change ε^2+‖w‖^2<1 at hw
  linarith

def domeBoundary {ε:ℝ} (hε:0<ε) (w:domeDomain ε) : CapBoundary ε :=
  ⟨domePoint w,(frontier_cap_of_height _ (domePoint_height hε w.property)).mpr
    (mem_sphere_zero_iff_norm.mpr (norm_domePoint w.property))⟩

def domeUpper {ε:ℝ} (hε:0<ε) (w:domeDomain ε) : upperBoundary ε :=
  ⟨domeBoundary hε w,domePoint_height hε w.property⟩

def domeInverse {ε:ℝ} (hε:0<ε) (p:upperBoundary ε) : domeDomain ε :=
  ⟨(CocoreBall.linearCoordinates.symm (p.val.val:E3)).2,by
    let q:=CocoreBall.linearCoordinates.symm (p.val.val:E3)
    have hnorm:‖(p.val.val:E3)‖=1 := mem_sphere_zero_iff_norm.mp
      ((frontier_cap_of_height _ p.property).mp p.val.property)
    have hn:=CocoreBall.norm_linearCoordinates_sq q
    rw [Homeomorph.apply_symm_apply,hnorm] at hn
    have hfirst:q.1=(p.val.val:E3) 0 := rfl
    change ε^2+‖q.2‖^2<1
    have hp:ε<q.1:=hfirst ▸ p.property
    nlinarith⟩

def domeHomeomorph {ε:ℝ} (hε:0<ε) : domeDomain ε ≃ₜ upperBoundary ε where
  toFun:=domeUpper hε
  invFun:=domeInverse hε
  left_inv w:=by
    apply Subtype.ext
    rfl
  right_inv p:=by
    apply Subtype.ext
    apply Subtype.ext
    apply CocoreBall.linearCoordinates.symm.injective
    apply Prod.ext
    · let q:=CocoreBall.linearCoordinates.symm (p.val.val:E3)
      have hp:0<q.1:=hε.trans p.property
      have hn:=CocoreBall.norm_linearCoordinates_sq q
      have hnorm:‖(p.val.val:E3)‖=1 := mem_sphere_zero_iff_norm.mp
        ((frontier_cap_of_height _ p.property).mp p.val.property)
      rw [Homeomorph.apply_symm_apply,hnorm] at hn
      change Real.sqrt (1-‖q.2‖^2)=q.1
      have he:1-‖q.2‖^2=q.1^2 := by linarith
      rw [he,Real.sqrt_sq hp.le]
    · rfl
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun w:domeDomain ε=>CocoreBall.linearCoordinates
      (Real.sqrt (1-‖(w:ℂ)‖^2),(w:ℂ)))
    fun_prop
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (CocoreBall.linearCoordinates.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))


theorem capStraightening_frontier {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    capStraightening hε hε1 '' frontier (cap ε)=sphere (0:E3) 1 :=
  (exists_cap_straightening hε hε1).choose_spec.2.2

def frontierCoordinates {ε:ℝ} (hε:0<ε) (hε1:ε<1) : CapBoundary ε≃ₜS2 :=
  ((capStraightening hε hε1).image (frontier (cap ε))).trans
    (Homeomorph.setCongr (capStraightening_frontier hε hε1))

@[simp] theorem frontierCoordinates_value {ε:ℝ} (hε:0<ε) (hε1:ε<1)
    (p:CapBoundary ε) :
    (frontierCoordinates hε hε1 p:E3)=capStraightening hε hε1 (p:E3) := rfl

def planeCenter (ε:ℝ) : E3 := CocoreBall.linearCoordinates (ε,0)

theorem planeCenter_mem_frontier {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    planeCenter ε∈frontier (cap ε) := by
  rw [(isClosed_cap ε).frontier_eq]
  constructor
  · change planeCenter ε∈closedBall (0:E3) 1 ∧ ε≤ε
    refine ⟨?_,le_rfl⟩
    rw [mem_closedBall_zero_iff]
    have hn:=CocoreBall.norm_linearCoordinates_sq (ε,0)
    change ‖planeCenter ε‖^2=ε^2+‖(0:ℂ)‖^2 at hn
    norm_num at hn
    nlinarith [norm_nonneg (planeCenter ε)]
  · intro hi
    have hopen:IsOpen (CocoreBall.linearCoordinates ⁻¹' interior (cap ε)) :=
      isOpen_interior.preimage CocoreBall.linearCoordinates.continuous
    obtain ⟨a,ha,hsub⟩:=Metric.isOpen_iff.mp hopen (ε,0) hi
    have hnear:(ε-a/2,(0:ℂ))∈ball (ε,0) a := by
      rw [mem_ball,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),Real.dist_eq]
      have he:ε-a/2-ε=-(a/2):=by ring
      rw [he,abs_neg,abs_of_pos (half_pos ha)]
      linarith
    have hh:ε≤ε-a/2:=(interior_subset (hsub hnear)).2
    linarith

def pole {ε:ℝ} (hε:0<ε) (hε1:ε<1) : S2 :=
  frontierCoordinates hε hε1 ⟨planeCenter ε,planeCenter_mem_frontier hε hε1⟩

def domeSphere {ε:ℝ} (hε:0<ε) (hε1:ε<1) (w:domeDomain ε) : S2 :=
  frontierCoordinates hε hε1 (domeBoundary hε w)

theorem isOpenEmbedding_domeSphere {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    IsOpenEmbedding (domeSphere hε hε1) :=
  (frontierCoordinates hε hε1).isOpenEmbedding.comp
    ((isOpen_upperBoundary ε).isOpenEmbedding_subtypeVal.comp
      (domeHomeomorph hε).isOpenEmbedding)

theorem domeSphere_ne_pole {ε:ℝ} (hε:0<ε) (hε1:ε<1) (w:domeDomain ε) :
    domeSphere hε hε1 w≠pole hε hε1 := by
  intro h
  have he:=congrArg (fun p:CapBoundary ε=>(p:E3) 0)
    ((frontierCoordinates hε hε1).injective h)
  change (domePoint w) 0=ε at he
  exact (ne_of_gt (domePoint_height hε w.property)) he

def domeOpen (ε:ℝ) : TopologicalSpace.Opens ℂ := ⟨domeDomain ε,isOpen_domeDomain ε⟩

theorem domeOpen_nonempty {ε:ℝ} (hε:0<ε) (hε1:ε<1) : Nonempty (domeOpen ε) := by
  refine ⟨⟨0,?_⟩⟩
  change ε^2+‖(0:ℂ)‖^2<1
  have hs:ε^2<1:=by nlinarith
  simpa using hs

def complexChart {ε:ℝ} (hε:0<ε) (hε1:ε<1) : OpenPartialHomeomorph ℂ S2 := by
  letI:Nonempty (domeDomain ε):=domeOpen_nonempty hε hε1
  letI:Nonempty (domeOpen ε):=domeOpen_nonempty hε hε1
  exact ((domeOpen ε).openPartialHomeomorphSubtypeCoe (domeOpen_nonempty hε hε1)).symm.trans
    ((isOpenEmbedding_domeSphere hε hε1).toOpenPartialHomeomorph (domeSphere hε hε1))

theorem complexChart_source {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    (complexChart hε hε1).source=domeDomain ε := by
  let :Nonempty (domeDomain ε):=domeOpen_nonempty hε hε1
  let :Nonempty (domeOpen ε):=domeOpen_nonempty hε hε1
  let e:OpenPartialHomeomorph (domeDomain ε) ℂ:=
    (domeOpen ε).openPartialHomeomorphSubtypeCoe (domeOpen_nonempty hε hε1)
  change e.target ∩ e.symm ⁻¹' (univ:Set (domeDomain ε))=domeDomain ε
  rw [preimage_univ,inter_univ]
  exact (domeOpen ε).openPartialHomeomorphSubtypeCoe_target (domeOpen_nonempty hε hε1)

theorem complexChart_apply {ε:ℝ} (hε:0<ε) (hε1:ε<1) (w:domeDomain ε) :
    complexChart hε hε1 (w:ℂ)=domeSphere hε hε1 w := by
  let :Nonempty (domeDomain ε):=domeOpen_nonempty hε hε1
  let :Nonempty (domeOpen ε):=domeOpen_nonempty hε hε1
  let e:OpenPartialHomeomorph (domeDomain ε) ℂ:=
    (domeOpen ε).openPartialHomeomorphSubtypeCoe (domeOpen_nonempty hε hε1)
  have he:e.symm (w:ℂ)=w:=e.left_inv (mem_univ w)
  change ((isOpenEmbedding_domeSphere hε hε1).toOpenPartialHomeomorph
    (domeSphere hε hε1)) (e.symm (w:ℂ))=_
  rw [he]
  exact congr_fun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply
    (domeSphere hε hε1) (isOpenEmbedding_domeSphere hε hε1)) w

end Poincare4D.StandardCapAttachment
