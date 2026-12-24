import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3EuclideanChartTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The explicit Euclidean meridian can also be used in a selected
ambient manifold chart with convex source. A smooth compression into
that chart extends the maps globally without changing a neighborhood
of the actual compact full frame. This avoids requiring the original
chart map to be globally smooth into the manifold. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Smoothly compress into an open convex region, fixing the germ on a
specified compact subset of that region. -/
theorem exists_smooth_convex_compression_v3 {U T : Set Euc4}
    (hU : IsOpen U) (hConv : Convex ℝ U) (hT : IsCompact T)
    (hTU : T ⊆ U) {p : Euc4} (hp : p ∈ U) :
    ∃ f : Euc4 → Euc4, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ U) ∧
      (∀ x ∈ T, f =ᶠ[𝓝 x] id) := by
  obtain ⟨χ,hzero,hone,hRange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,Euc4)) hU.isClosed_compl hT.isClosed
    (disjoint_left.mpr fun x hx hTx => hx (hTU hTx)) (n := (⊤:ℕ∞))
  have hχ : ContDiff ℝ ∞ (χ : Euc4 → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  let f : Euc4 → Euc4 := fun x => χ x • x +(1-χ x) • p
  have hf_cd : ContDiff ℝ ∞ f :=
    (hχ.smul contDiff_id).add ((contDiff_const.sub hχ).smul contDiff_const)
  refine ⟨f,hf_cd,?_,?_⟩
  · intro x
    by_cases hx : x∈U
    · exact hConv hx hp (hRange x).1 (sub_nonneg.mpr (hRange x).2) (by ring)
    · have hz : ∀ᶠ y in 𝓝 x, χ y=0 := nhds_le_nhdsSet (show x∈Uᶜ from hx) hzero
      have h := hz.self_of_nhds
      simpa [f,h] using hp
  · intro x hx
    have h : ∀ᶠ y in 𝓝 x, χ y=1 := nhds_le_nhdsSet hx hone
    exact h.mono fun y hy => by simp [f,hy]

private theorem nvV3_fderiv_bij_diff
    {F : Euc4 → Euc4} {z : Euc4}
    (h : Function.Bijective (fderiv ℝ F z)) : DifferentiableAt ℝ F z := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at h
  have h' := h.1 (a₁ := (0:Euc4)) (a₂ := WithLp.toLp 2 ![(1:ℝ),0,0,0]) (by simp)
  have hCoord := congrArg (fun u : Euc4 => u 0) h'
  norm_num at hCoord

/-- Transport a full regular framed sphere through an actual injective
regular local chart on an arbitrary smooth 4-manifold, with no global
external-chart extension hypothesis. Compact support in the convex
open source allows the explicit smooth compression above, preserving
the source chart's entire germ at every framed point. -/
theorem exists_regular_sphere_manifold_transport_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (D : CInfFramedSphere Euc4 ∅) {U : Set Euc4} {K : Set M} {F : Euc4 → M}
    (hU : IsOpen U) (hConv : Convex ℝ U)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hReg : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hInj : InjOn F U) (hSub : range D.framing ⊆ U)
    (hClear : Disjoint (F '' range D.framing) K)
    (hDreg : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∃ D' : CInfFramedSphere M K,
      (∀ w v, D'.framing (w,v) = F (D.framing (w,v))) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (w,v)) ∘ sphereLocalFramedMap4D D' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hCompact : IsCompact (range D.framing) := isCompact_range D.framing.continuous
  let q₀ : SphereS2 × ClosedD2 := (⟨sphereS2HemispherePlus 0,sphereS2HemispherePlus_mem_sphere _⟩,
    ⟨0,mem_closedBall_self zero_le_one⟩)
  let p : Euc4 := D.framing q₀
  have hp : p ∈ U := hSub (mem_range_self q₀)
  obtain ⟨g,hg,hgU,hgFix⟩ := exists_smooth_convex_compression_v3 hU hConv hCompact hSub hp
  let F' := F ∘ g
  have hF' : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F' :=
    hF.comp_contMDiff hg.contMDiff hgU
  have hFr (q : SphereS2 × ClosedD2) : F' (D.framing q) = F (D.framing q) := by
    exact congrArg F ((hgFix _ (mem_range_self q)).self_of_nhds)
  let D' : CInfFramedSphere M K :=
    { framing := ⟨F' ∘ D.framing,hF'.continuous.comp D.framing.continuous⟩
      disjoint_K := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨q,rfl⟩ hK
        exact disjoint_left.mp hClear ⟨D.framing q,mem_range_self _,(hFr q).symm⟩ hK
      locally_injective := by
        intro q
        obtain ⟨V,hV,hVinj⟩ := D.locally_injective q
        refine ⟨V,hV,?_⟩
        intro x hx y hy heq
        apply hVinj hx hy
        apply hInj (hSub (mem_range_self x)) (hSub (mem_range_self y))
        exact (hFr x).symm.trans (heq.trans (hFr y))
      extMap := F' ∘ D.extMap
      contMDiff_extMap := hF'.comp D.contMDiff_extMap
      extMap_eq := fun w v => congrArg F' (D.extMap_eq w v) }
  refine ⟨D',fun w v => hFr (w,v),?_⟩
  intro w v
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)
  let L := sphereLocalFramedMap4D D w
  let e := chartAt Euc4 (F (D.framing (w,v)))
  have hEqL : L z = D.framing (w,v) := by
    dsimp only [L,z,sphereLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_sphereLocalCoord4D,D.extMap_eq]
  have hBijL : Function.Bijective (fderiv ℝ L z) := by
    simpa only [chartAt_self_eq,OpenPartialHomeomorph.refl_apply,id_comp,L,z] using hDreg w v
  have hDiffL := nvV3_fderiv_bij_diff hBijL
  have hGerm : (e ∘ F') =ᶠ[𝓝 (L z)] (e ∘ F) :=
    (hgFix _ (by rw [hEqL];exact mem_range_self _)).fun_comp (e ∘ F)
  have hBijF' : Function.Bijective (fderiv ℝ (e ∘ F') (L z)) := by
    rw [hGerm.fderiv_eq,hEqL]
    exact hReg _ (hSub (mem_range_self _))
  have hDiffF' := nvV3_fderiv_bij_diff hBijF'
  have hComp : Function.Bijective (fderiv ℝ ((e ∘ F') ∘ L) z) := by
    rw [fderiv_comp z hDiffF' hDiffL]
    exact hBijF'.comp hBijL
  have hFr' : D'.framing (w,v) = F (D.framing (w,v)) := hFr _
  rw [hFr']
  change Function.Bijective (fderiv ℝ ((e ∘ F') ∘ L) z)
  exact hComp

#print axioms exists_smooth_convex_compression_v3
#print axioms exists_regular_sphere_manifold_transport_v3
end Poincare4DModern.Core
