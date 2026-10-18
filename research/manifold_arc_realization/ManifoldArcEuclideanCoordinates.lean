import WholeManifoldArc
import WholeMatchedArc
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! Actual Euclidean coordinates and germ extensions for a manifold arc.
The inverse of an ambient chart is used only on its genuine open target.
No global target containment of an endpoint surface is required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open Poincare4D.CleanArcRealization

/-- The fixed real coordinate ordering preserves the complete arc parameter. -/
def arcSplitLinear : FourSpace ≃L[ℝ] ArcParameters :=
  ({ toFun := fun p => (p.1.re,![p.1.im,p.2.re,p.2.im])
     invFun := fun p => ((⟨p.1,p.2 0⟩:ℂ),(⟨p.2 1,p.2 2⟩:ℂ))
     left_inv := by intro p; apply Prod.ext <;> apply Complex.ext <;> rfl
     right_inv := by intro p; apply Prod.ext; rfl; funext i; fin_cases i <;> rfl
     map_add' := by intro p q; apply Prod.ext; rfl; funext i; fin_cases i <;> rfl
     map_smul' := by intro c p; apply Prod.ext; simp; funext i; fin_cases i <;> simp
   } : FourSpace ≃ₗ[ℝ] ArcParameters).toContinuousLinearEquiv

def arcSplit : Diffeomorph 𝓘(ℝ,FourSpace) ArcModel FourSpace ArcParameters ∞ where
  toEquiv := arcSplitLinear.toEquiv
  contMDiff_toFun := by
    have h := arcSplitLinear.contDiff.contMDiff (n := ∞)
    exact (contMDiff_prod_iff _).2 ((contMDiff_prod_module_iff _).1 h)
  contMDiff_invFun := by
    change ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,Fin 3 → ℝ)) 𝓘(ℝ,FourSpace) ∞ arcSplitLinear.symm
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact arcSplitLinear.symm.contDiff.contMDiff

theorem arcSplit_axis (t : ℝ) : arcSplit (axis t)=(t,0) := by
  change ((t:ℂ).re,![(t:ℂ).im,(0:ℂ).re,(0:ℂ).im])=(t,0)
  apply Prod.ext
  · simp
  · funext i; fin_cases i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The compact arc chart in the same complex coordinates as the actual
Euclidean endpoint-matching theorem. -/
theorem exists_whole_compact_complex_arc_chart [CompactSpace M]
    (hdim : Module.finrank ℝ E=4)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞,
      (∀ t : ℝ,A (axis t)=γ t) ∧
      (∀ t∈Icc (0:ℝ) 1,axis t∈A.source) := by
  obtain ⟨D,δ,hδ,haxis,hbox⟩ := exists_whole_compact_manifold_arc_chart hdim g γ hγ hreg hinj
  refine ⟨arcSplit.toPartialDiffeomorph.trans D,?_,?_⟩
  · intro t
    change D (arcSplit (axis t))=γ t
    rw [arcSplit_axis,haxis]
  · intro t ht
    change axis t∈Set.univ ∩ arcSplit ⁻¹' D.source
    exact ⟨mem_univ _,by simpa only [mem_preimage,arcSplit_axis] using hbox t ht 0 (by simp [hδ.le])⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- A genuine compact germ of a manifold map has a globally smooth Euclidean
coordinate extension; the reconstruction equality holds near the compact
set, rather than requiring the original whole map to lie in the chart. -/
theorem exists_chart_coordinate_extension
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {f : ℂ → M} (hf : ContMDiff 𝓘(ℝ,ℂ) I ∞ f)
    {K : Set ℂ} (hK : IsCompact K) (hKA : ∀ z∈K,f z∈A.target) :
    ∃ F : ℂ → FourSpace,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      F=ᶠ[𝓝ˢ K] (fun z => A.symm (f z)) ∧
      (fun z => A (F z))=ᶠ[𝓝ˢ K] f ∧
      ∀ᶠ z in 𝓝ˢ K,F z∈A.source := by
  let U := f ⁻¹' A.target
  have hU : IsOpen U := A.open_target.preimage hf.continuous
  have hKU : K⊆U := hKA
  have hs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,FourSpace) ∞ (fun z => A.symm (f z)) U :=
    A.symm.contMDiffOn.comp hf.contMDiffOn (fun _ hz => hz)
  obtain ⟨F,hF,hFc,hFe⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      hK hU hKU hs.contDiffOn
  have hUn : U∈𝓝ˢ K := hU.mem_nhdsSet.mpr hKU
  refine ⟨F,hF,hFc,hFe,?_,?_⟩
  · filter_upwards [hFe,hUn] with z hz hzU
    rw [hz]
    exact A.toPartialEquiv.right_inv hzU
  · filter_upwards [hFe,hUn] with z hz hzU
    rw [hz]
    exact A.toPartialEquiv.map_target hzU

end Poincare4D.ManifoldArcRealization
