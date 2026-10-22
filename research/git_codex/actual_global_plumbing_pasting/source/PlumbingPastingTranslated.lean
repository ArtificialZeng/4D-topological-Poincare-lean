import PlumbingPastingAssemblyTarget
import PlumbingPastingFamily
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

variable {d : ℂ → X} {S : Set ℂ}

def relativeSource (x : ℂ) (p : Ambient) : Ambient := (-x+p.1,p.2)

theorem relativeSource_smooth (x : ℂ) :
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (relativeSource x) :=
  (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd

structure OriginalBranchPiece (F : FreeImmersion d S) (x : ℂ)
    (L : Ambient → X) (room : ℝ) where
  radius : ℝ
  positive : 0<radius
  bound : radius≤room
  H : Ambient → X
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (F.Omega ×ˢ ball (0:ℂ) F.rho)
  zero : ∀ z∈F.Omega, H (z,0)=d z
  rank : ∀ z∈F.Omega, Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0))
  outside : EqOn H F.H ((relativeSource x) ⁻¹' (closedPolydisk (radius/2)))ᶜ
  plateau : ∀ u∈ball (0:ℂ) (radius/4), ∀ w∈ball (0:ℂ) (radius/4), H (x+u,w)=L (u,w)

/-- Transport the actual supported native branch to the original source. -/
def SupportedBranchPiece.toOriginal (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    {r : ℝ} (Q : SupportedBranchPiece F x c B r) :
    OriginalBranchPiece F x (c.symm ∘ B.change.Lambda) r := by
  let shift := relativeSource x
  have hcancel : ∀ z : ℂ, x+(-x+z)=z := fun z=>by abel
  have hback : ∀ u : ℂ, -x+(x+u)=u := fun u=>by abel
  have hsm : ContMDiffOn (IPlane.prod IPlane) JFour ∞ (Q.H ∘ shift)
      (F.Omega ×ˢ ball (0:ℂ) F.rho) := by
    apply Q.smooth.comp (relativeSource_smooth x).contMDiffOn
    intro p hp
    change (x+(-x+p.1),p.2)∈F.Omega ×ˢ ball (0:ℂ) F.rho
    simpa only [hcancel] using hp
  refine {
    radius := Q.radius
    positive := Q.radius_pos
    bound := Q.radius_bound
    H := Q.H ∘ shift
    smooth := hsm
    zero := ?_
    rank := ?_
    outside := ?_
    plateau := ?_
  }
  · intro z hz
    simpa only [Function.comp_apply,shift,relativeSource,hcancel] using Q.zero (-x+z) (by simpa only [hcancel] using hz)
  · intro z hz
    have hu : x+(-x+z)∈F.Omega := by simpa only [hcancel] using hz
    have hq := supported_piece_native_rank F x c B Q (-x+z) hu
    have hp : (-x+z,0)∈(fun p : Ambient=>(x+p.1,p.2)) ⁻¹' (F.Omega ×ˢ ball (0:ℂ) F.rho) :=
      ⟨hu,mem_ball_self F.rho_pos⟩
    have hopen : IsOpen ((fun p : Ambient=>(x+p.1,p.2)) ⁻¹' (F.Omega ×ˢ ball (0:ℂ) F.rho)) :=
      (F.open_Omega.prod isOpen_ball).preimage (by fun_prop)
    have hc := ((Q.smooth.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (z,0) (source_translation_jet (-x) (z,0))
    intro a b hab
    apply hq
    have he := hc.mfderiv
    exact (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4)=>L a) he).symm.trans
      (hab.trans (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4)=>L b) he))
  · intro p hp
    have he := Q.outside hp
    simpa only [Function.comp_apply,shift,relativeSource,hcancel] using he
  · intro u hu w hw
    have he := Q.plateau (u,w) ⟨hu,hw⟩
    simpa only [Function.comp_apply,shift,relativeSource,hback] using he

def branchLocal {P : IsolatedDoublePointPacket d S} (W : SupportedFamily d S P)
    (k : BranchLabel P) : Ambient → X :=
  if k.2 then H1 (P.normal_form k.1) ∘ (W.J.right k.1).change.Lambda
  else H0 (P.normal_form k.1) ∘ (W.J.left k.1).change.Lambda

def originalBranch {P : IsolatedDoublePointPacket d S} (W : SupportedFamily d S P)
    (k : BranchLabel P) :
    OriginalBranchPiece W.J.free (branchCenter k) (branchLocal W k) W.J.rooms.radius := by
  rcases k with ⟨i,b⟩
  cases b
  · exact (W.left i).toOriginal W.J.free _ _ _
  · exact (W.right i).toOriginal W.J.free _ _ _

end Poincare4D.ActualGlobalPlumbingPasting
