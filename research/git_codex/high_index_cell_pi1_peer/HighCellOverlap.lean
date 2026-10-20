import DifferentialGeometry.Topology.VanKampen.CellAttachmentFundamentalGroup

noncomputable section
set_option autoImplicit false
open Set Metric Module
open scoped ContinuousMap

universe u
namespace Poincare4D.HighIndexCellPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.CellAttachment

/-- The actual old norm-one boundary, in every dimension, is the actual
unit sphere; no substitute sphere model is attached. -/
def cellBoundaryHomeomorphSphere (k : ℕ) :
    CellBoundary k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 where
  toFun := fun x => ⟨x,by simpa only [Metric.mem_sphere,dist_zero_right] using x.2⟩
  invFun := fun x => ⟨x,by simpa only [Metric.mem_sphere,dist_zero_right] using x.2⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val (fun x=>by
    simpa only [Metric.mem_sphere,dist_zero_right] using x.2)
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val (fun x=>by
    simpa only [Metric.mem_sphere,dist_zero_right] using x.2)

def northVector (k : ℕ) (hk : 3≤k) : EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single ⟨0,by omega⟩ 1

@[simp] theorem northVector_norm (k : ℕ) (hk : 3≤k) : ‖northVector k hk‖=1 := by
  simp [northVector]

theorem north_orthogonal_rank (k : ℕ) (hk : 3≤k) :
    1<Module.rank ℝ ((ℝ ∙ northVector k hk)ᗮ) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))=(k-1)+1) :=
    ⟨by simp; omega⟩
  have hnz : northVector k hk≠0 := by
    intro h
    have hn := northVector_norm k hk
    rw [h,norm_zero] at hn
    norm_num at hn
  have hfin : Module.finrank ℝ ((ℝ ∙ northVector k hk)ᗮ)=k-1 :=
    Submodule.finrank_orthogonal_span_singleton (n:=k-1) hnz
  rw [←Module.finrank_eq_rank',hfin]
  exact_mod_cast (show 1<k-1 by omega)

/-- SC of the ACTUAL attaching boundary is discharged from k>=3, not input. -/
theorem simplyConnected_cellBoundary (k : ℕ) (hk : 3≤k) :
    SimplyConnectedSpace (CellBoundary k) := by
  let _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one
      (northVector k hk) (northVector_norm k hk) (north_orthogonal_rank k hk)
  exact (cellBoundaryHomeomorphSphere k).toHomotopyEquiv.simplyConnectedSpace

def cellBoundaryNorth (k : ℕ) (hk : 3≤k) : CellBoundary k :=
  ⟨northVector k hk,northVector_norm k hk⟩

/-- The REAL overlap is the old shell, homeomorphic to the old boundary
cross the actual radial interval. Its SC is proved rather than assumed. -/
theorem simplyConnected_overlap {X : Type u} [TopologicalSpace X]
    (k : ℕ) (hk : 3≤k) (φ : CellBoundary k→X) :
    SimplyConnectedSpace ↑(outer k φ ∩ inner k φ) := by
  let _ : SimplyConnectedSpace (CellBoundary k) := simplyConnected_cellBoundary k hk
  let _ : ContractibleSpace shellInterval :=
    (convex_Ioo (1/3 : ℝ) (2/3 : ℝ)).contractibleSpace ⟨(1/2:ℝ),by norm_num⟩
  let e : ↑(outer k φ ∩ inner k φ) ≃ₕ CellBoundary k :=
    (overlapHomeomorphDomain k φ).symm.toHomotopyEquiv |>.trans
      (overlapDomainHomeomorphBoundaryInterval k φ).toHomotopyEquiv |>.trans
        (prodHomotopyEquivLeftOfContractible (CellBoundary k) shellInterval)
  exact e.simplyConnectedSpace

/-- Actual resident in the original overlap, using the original shell map. -/
def highOverlapBasepoint {X : Type u} [TopologicalSpace X]
    (k : ℕ) (hk : 3≤k) (φ : CellBoundary k→X) :
    ↑(outer k φ ∩ inner k φ) :=
  overlapHomeomorphDomain k φ
    (boundaryIntervalToOverlapDomain k φ (cellBoundaryNorth k hk,shellMidpoint))

end Poincare4D.HighIndexCellPi1
