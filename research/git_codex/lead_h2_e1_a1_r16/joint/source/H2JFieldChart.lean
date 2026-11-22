import H2JInwardField
import A3RChartChamfer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Transport the same Euclidean constant velocity across any full
interior coordinate chart. Its derivatives are computed in that chart. -/
def chartVelocity (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (v : ShellE) : NativeField U :=
  fun x => mfderiv shellEuclidean nativeModel E.symm (E x) v

theorem chartVelocity_smooth (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (v : ShellE) : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,chartVelocity E v x⟩ : TangentBundle nativeModel (W U))) E.source := by
  let lift : ShellE → TangentBundle shellEuclidean ShellE := fun z => ⟨z,v⟩
  have hlift : ContMDiff shellEuclidean shellEuclidean.tangent ∞ lift := by
    have hpair : ContMDiff shellEuclidean shellEuclidean.tangent ∞
        (fun z : ShellE => (show ModelProd ShellE ShellE from (z,v))) := by
      rw [ModelWithCorners.tangent,← modelWithCornersSelf_prod]
      exact (contDiff_id.prodMk contDiff_const).contMDiff
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := shellEuclidean)).comp hpair
  intro x hx
  have hy : E x ∈ E.target := E.map_source hx
  have hs := E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hx)
  have ht : ContMDiffAt shellEuclidean.tangent nativeModel.tangent ∞
      (tangentMap shellEuclidean nativeModel E.symm) (lift (E x)) :=
    (E.symm.contMDiffOn.contMDiffAt (E.open_target.mem_nhds hy)).contMDiffAt_tangentMap (by simp)
  refine ((ht.comp x (hlift.contMDiffAt.comp x hs)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [E.open_source.mem_nhds hx] with y hy
  exact congrArg (fun u : W U => (⟨u,chartVelocity E v y⟩ : TangentBundle nativeModel (W U)))
    (E.left_inv hy).symm

theorem chartVelocity_read (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) (v : ShellE)
    {x : W U} (hx : x ∈ E.source) :
    mvfderiv nativeModel f x (chartVelocity E v x) = fderiv ℝ (f ∘ E.symm) (E x) v := by
  have hy : E x ∈ E.target := E.map_source hx
  have hcomp := mvfderiv_comp (E x) ((hf (E.symm (E x))).mdifferentiableAt (by simp))
    (E.symm.mdifferentiableAt (by simp) hy)
  have he : E.symm.toPartialEquiv (E x) = x := E.left_inv hx
  rw [mvfderiv_eq_fderiv,he] at hcomp
  exact (congrArg (fun L : ShellE →L[ℝ] ℝ => L v) hcomp).symm

/-- A chart reading a pair of affine depth coordinates gives the required
local smooth section for the partition of unity construction. -/
theorem localInward_affineChart {f g : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (c₁ c₂ : ℝ) (hread : ∀ y ∈ E.source, (f y,g y) = cornerDepths (E y) + (c₁,c₂)) :
    ∃ V : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) E.source ∧
      ∀ y ∈ E.source, V y ∈ inwardDirections f g y := by
  obtain ⟨v,hv⟩ := cornerDepths_surjective (1,1)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp cornerDepths
  let N := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp cornerDepths
  refine ⟨chartVelocity E v,chartVelocity_smooth E v,?_⟩
  intro y hy
  have hz : E y ∈ E.target := E.map_source hy
  have hl : f ∘ E.symm =ᶠ[𝓝 (E y)] fun z => L z + c₁ := by
    filter_upwards [E.open_target.mem_nhds hz] with z hzt
    have h := congrArg Prod.fst (hread (E.symm z) (E.map_target hzt))
    have he : E.toPartialEquiv (E.symm z) = z := E.right_inv hzt
    rw [he] at h
    exact h
  have hn : g ∘ E.symm =ᶠ[𝓝 (E y)] fun z => N z + c₂ := by
    filter_upwards [E.open_target.mem_nhds hz] with z hzt
    have h := congrArg Prod.snd (hread (E.symm z) (E.map_target hzt))
    have he : E.toPartialEquiv (E.symm z) = z := E.right_inv hzt
    rw [he] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [chartVelocity_read E hf v hy,hl.fderiv_eq,fderiv_add_const,L.fderiv]
    exact congrArg Prod.fst hv
  · rw [chartVelocity_read E hg v hy,hn.fderiv_eq,fderiv_add_const,N.fderiv]
    exact congrArg Prod.snd hv

end Poincare4D.H2J
