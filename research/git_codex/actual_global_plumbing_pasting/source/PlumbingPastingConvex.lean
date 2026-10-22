import PlumbingPastingAxis
import ConvexJetControl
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
/-- Instantiate the independently produced compact-parameter convex-jet
supplier on a genuine C1 neighborhood. No global derivative-continuity
assumption and no desired interpolation-rank certificate are raw inputs. -/
theorem smooth_convex_derivative_room (f : Ambient → Ambient)
    (M : Ambient ≃L[ℝ] Ambient) (hf : ContDiffAt ℝ ∞ f 0)
    (hjet : fderiv ℝ f 0=M.toContinuousLinearMap) :
    ∃ ε : ℝ, 0<ε ∧ ∀ p∈openPolydisk ε, ∀ t∈Icc (0:ℝ) 1,
      ((1-t) • fderiv ℝ f p+t • M.toContinuousLinearMap).IsInvertible := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m:=1) (by simp) (by simp)
  obtain ⟨W,hWV,hWo,h0W⟩ := _root_.mem_nhds_iff.mp hV
  have hdf : ContinuousOn (fderiv ℝ f) W :=
    (hfV.mono hWV).continuousOn_fderiv_of_isOpen hWo (by norm_num)
  let z0 : W := ⟨0,h0W⟩
  let DF : W → (Ambient →L[ℝ] Ambient) := fun z=>fderiv ℝ f z.val
  let DG : W → (Ambient →L[ℝ] Ambient) := fun _=>M.toContinuousLinearMap
  have hDF : Continuous DF := hdf.comp_continuous continuous_subtype_val (fun z=>z.property)
  have hDG : Continuous DG := continuous_const
  have hFG : ∀ z∈({z0}:Set W), DF z=DG z := by
    intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    exact hjet
  have hI : ∀ z∈({z0}:Set W), (DF z).IsInvertible := by
    intro z hz
    rw [hFG z hz]
    exact ⟨M,rfl⟩
  obtain ⟨U,hU,h0U,hgood⟩ := ActualConvexJetControl.uniform_convex_jet_room
    DF DG {z0} hDF hDG isCompact_singleton hFG hI
  have hNo : IsOpen ((Subtype.val : W→Ambient) '' U) := hWo.isOpenMap_subtype_val U hU
  have h0N : (0:Ambient)∈(Subtype.val : W→Ambient) '' U :=
    ⟨z0,h0U (mem_singleton z0),rfl⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hNo.mem_nhds h0N)
  refine ⟨ε,hε,?_⟩
  intro p hp t ht
  have hpball : p∈ball (0:Ambient) ε := by
    change max (dist p.1 0) (dist p.2 0)<ε
    exact max_lt hp.1 hp.2
  obtain ⟨z,hz,rfl⟩ := hsub hpball
  exact hgood z hz t ht

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- The ACTUAL branch's computed native jet yields a uniform convex room for
all interpolation parameters, in its SAME original chart. -/
theorem actual_branch_uniform_convex_room (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ p∈openPolydisk ε, ∀ t∈Icc (0:ℝ) 1,
      ((1-t) • fderiv ℝ (fun q : Ambient=>c (F.H (x+q.1,q.2))) p+
        t • B.change.Lambda.toContinuousLinearMap).IsInvertible := by
  have hsm := actual_coordinate_smooth_at_axis F x 0 c
    (by simpa only [add_zero] using hx) (by simpa only [add_zero] using hs)
  have hjet := (actual_branch_coordinate_jet F x hx c B hs haxis).fderiv
  exact smooth_convex_derivative_room _ B.change.Lambda hsm hjet

end Poincare4D.ActualGlobalPlumbingPasting
