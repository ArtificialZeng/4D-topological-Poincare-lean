import PlumbingPastingTranslated
import PlumbingPastingFinite
import NativeFullRankRoom
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

def branchCylinder (W : SupportedFamily d S P) (k : BranchLabel P) : Set Ambient :=
  {p | -branchCenter k+p.1∈ball (0:ℂ) (originalBranch W k).radius}
def branchSupport (W : SupportedFamily d S P) (k : BranchLabel P) : Set Ambient :=
  relativeSource (branchCenter k) ⁻¹' (closedPolydisk ((originalBranch W k).radius/2))

theorem branchCylinder_open (W : SupportedFamily d S P) (k : BranchLabel P) :
    IsOpen (branchCylinder W k) := isOpen_ball.preimage (by fun_prop)
theorem branchSupport_closed (W : SupportedFamily d S P) (k : BranchLabel P) :
    IsClosed (branchSupport W k) :=
  (isClosed_closedBall.prod isClosed_closedBall).preimage (relativeSource_smooth _).continuous
theorem branchSupport_sub (W : SupportedFamily d S P) (k : BranchLabel P) :
    branchSupport W k⊆branchCylinder W k := by
  intro p hp
  exact lt_of_le_of_lt hp.1 (half_lt_self (originalBranch W k).positive)

theorem branchCylinder_disjoint (W : SupportedFamily d S P) :
    Pairwise (fun k l=>Disjoint (branchCylinder W k) (branchCylinder W l)) := by
  have hsub : ∀ k (p : Ambient), p∈branchCylinder W k →
      p.1∈sourceClosedBall (branchCenter k) W.J.rooms.radius := by
    intro k p hp
    refine ⟨-branchCenter k+p.1,le_trans (le_of_lt hp) (originalBranch W k).bound,?_⟩
    abel
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro p hk hl
  exact Set.disjoint_left.mp (actual_branch_rooms_pairwise W.J hkl) (hsub k p hk) (hsub l p hl)

/-- The SINGLE map formed from every actual original branch. -/
def assembledH (W : SupportedFamily d S P) : Ambient → X :=
  finiteDisjointPaste W.J.free.H (fun k=>(originalBranch W k).H) (branchCylinder W)

structure AssembledFamily (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S) where
  W : SupportedFamily d S P
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ (assembledH W)
    (W.J.free.Omega ×ˢ ball (0:ℂ) W.J.free.rho)
  zero : ∀ z∈W.J.free.Omega, assembledH W (z,0)=d z
  rank : ∀ z∈W.J.free.Omega, Injective (mfderiv (IPlane.prod IPlane) JFour (assembledH W) (z,0))
  plateau : ∀ k u, u∈ball (0:ℂ) ((originalBranch W k).radius/4) →
    ∀ w∈ball (0:ℂ) ((originalBranch W k).radius/4),
      assembledH W (branchCenter k+u,w)=branchLocal W k (u,w)

def assemble_actual_family (W : SupportedFamily d S P) : AssembledFamily d S P := by
  letI := P.representatives_finite.fintype
  have hdis := branchCylinder_disjoint W
  refine {
    W := W
    smooth := finite_paste_smooth _ _ _ _ hdis _ (W.J.free.open_Omega.prod isOpen_ball)
      (branchCylinder_open W) (branchSupport_closed W) (branchSupport_sub W)
      (fun k=>(originalBranch W k).outside) W.J.free.smooth (fun k=>(originalBranch W k).smooth)
    zero := ?_
    rank := ?_
    plateau := ?_
  }
  · intro z hz
    unfold assembledH finiteDisjointPaste
    split_ifs with hex
    · exact (originalBranch W (Classical.choose hex)).zero z hz
    · exact W.J.free.zero z hz
  · exact finite_paste_rank_on_zero _ _ _ _ hdis W.J.free.Omega
      (branchCylinder_open W) (branchSupport_closed W) (branchSupport_sub W)
      (fun k=>(originalBranch W k).outside)
      (fun z hz=>W.J.free.rank (z,0) ⟨hz,mem_ball_self W.J.free.rho_pos⟩)
      (fun k z hz _=>(originalBranch W k).rank z hz)
  · intro k u hu w hw
    have hc : (branchCenter k+u,w)∈branchCylinder W k := by
      change -branchCenter k+(branchCenter k+u)∈ball (0:ℂ) (originalBranch W k).radius
      have he : -branchCenter k+(branchCenter k+u)=u := by abel
      rw [he]
      exact ball_subset_ball (by linarith [(originalBranch W k).positive]) hu
    exact (finite_paste_on_piece _ _ _ hdis hc).trans ((originalBranch W k).plateau u hu w hw)

end Poincare4D.ActualGlobalPlumbingPasting
