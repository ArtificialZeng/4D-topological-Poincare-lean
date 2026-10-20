import ThickHandleRadialCover

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology

/-- Only a pure coordinate-domain template uses Unit. The actual handle
attaching map phi remains arbitrary and unchanged throughout. -/
abbrev CoreInner (k : ℕ) : Set (CellInterior k) :=
  CellAttachment.cellInteriorMap k (fun _=>()) ⁻¹' CellAttachment.inner k (fun _=>())

abbrev CoreOverlap (k : ℕ) : Set (CellInterior k) :=
  CellAttachment.overlapDomain k (fun _=>())

def splitInnerDomain {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    (interiorMap k l φ ⁻¹' inner k l φ) ≃ₜ (CoreInner k × ClosedCell l) where
  toFun d := (⟨d.1.1,d.2⟩,d.1.2)
  invFun d := ⟨(d.1.1,d.2),d.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun d=>d.2)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk
      (fun d=>d.1.2)

def innerHomeomorphBallProduct {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    inner k l φ ≃ₜ (ball (0 : EuclideanSpace ℝ (Fin k)) (2/3:ℝ) × ClosedCell l) :=
  (innerHomeomorphDomain k l φ).symm.trans
    ((splitInnerDomain k l φ).trans
      ((CellAttachment.innerDomainHomeomorphBall k (fun _=>())).prodCongr
        (Homeomorph.refl (ClosedCell l))))

def closedCellHomeomorphBall (l : ℕ) :
    ClosedCell l ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin l)) 1 :=
  Homeomorph.setCongr (by
    ext x
    change (‖x‖≤1) ↔ dist x 0≤1
    rw [dist_zero_right])

theorem contractible_closedCell (l : ℕ) : ContractibleSpace (ClosedCell l) := by
  let _ : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin l)) 1) :=
    Metric.contractibleSpace_closedBall (by norm_num)
  exact (closedCellHomeomorphBall l).contractibleSpace

theorem contractible_inner {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : ContractibleSpace (inner k l φ) := by
  let _ : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin k)) (2/3:ℝ)) :=
    Metric.contractibleSpace_ball (by norm_num)
  let _ : ContractibleSpace (ClosedCell l) := contractible_closedCell l
  exact (innerHomeomorphBallProduct k l φ).contractibleSpace

def splitOverlapDomain {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    (interiorMap k l φ ⁻¹' (outer k l φ ∩ inner k l φ)) ≃ₜ
      (CoreOverlap k × ClosedCell l) where
  toFun d := (⟨d.1.1,d.2⟩,d.1.2)
  invFun d := ⟨(d.1.1,d.2),d.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun d=>d.2)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk
      (fun d=>d.1.2)

def overlapHomeomorphShellProduct {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    ↑(outer k l φ ∩ inner k l φ) ≃ₜ
      ((CellBoundary k × CellAttachment.shellInterval) × ClosedCell l) :=
  (overlapHomeomorphDomain k l φ).symm.trans
    ((splitOverlapDomain k l φ).trans
      ((CellAttachment.overlapDomainHomeomorphBoundaryInterval k (fun _=>())).prodCongr
        (Homeomorph.refl (ClosedCell l))))

theorem simplyConnected_overlap {X : Type u} [TopologicalSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X) :
    SimplyConnectedSpace ↑(outer k l φ ∩ inner k l φ) := by
  let _ : SimplyConnectedSpace (CellBoundary k) :=
    Poincare4D.HighIndexCellPi1.simplyConnected_cellBoundary k hk
  let _ : ContractibleSpace CellAttachment.shellInterval :=
    (convex_Ioo (1/3:ℝ) (2/3:ℝ)).contractibleSpace ⟨(1/2:ℝ),by norm_num⟩
  let _ : ContractibleSpace (ClosedCell l) := contractible_closedCell l
  let e : ↑(outer k l φ ∩ inner k l φ) ≃ₕ CellBoundary k :=
    (overlapHomeomorphShellProduct k l φ).toHomotopyEquiv |>.trans
      (CellAttachment.prodHomotopyEquivLeftOfContractible
        (CellBoundary k × CellAttachment.shellInterval) (ClosedCell l)) |>.trans
      (CellAttachment.prodHomotopyEquivLeftOfContractible (CellBoundary k)
        CellAttachment.shellInterval)
  exact e.simplyConnectedSpace

def overlapBasepoint {X : Type u} [TopologicalSpace X]
    (k l : ℕ) (hk : 3≤k) (φ : Handle.AttachingRegion k l→X) :
    ↑(outer k l φ ∩ inner k l φ) :=
  (overlapHomeomorphShellProduct k l φ).symm
    ((Poincare4D.HighIndexCellPi1.cellBoundaryNorth k hk,CellAttachment.shellMidpoint),
      closedCellCenter l)

end Poincare4D.ThickHighHandlePi1
