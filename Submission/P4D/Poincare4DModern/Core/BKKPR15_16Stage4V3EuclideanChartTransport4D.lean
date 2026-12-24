import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer a regular framed meridian sphere through a Euclidean local
chart, extending the chart smoothly only where its values are not used.
The full thickening, and not just the core, lies in the chart. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- An arbitrary smooth map on an open Euclidean chart can be made
globally smooth without changing its germ anywhere on a compact subset
of the chart. A smooth cutoff is identically one in a neighbourhood of
the subset, and identically zero in a neighbourhood of the complement. -/
theorem exists_smooth_chart_extension_v3 {U T : Set Euc4} {F : Euc4 → Euc4}
    (hU : IsOpen U) (hT : IsCompact T) (hTU : T ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ∃ F' : Euc4 → Euc4, ContDiff ℝ ∞ F' ∧ ∀ x ∈ T, F' =ᶠ[𝓝 x] F := by
  obtain ⟨f,hf0,hf1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,Euc4)) hU.isClosed_compl hT.isClosed
    (disjoint_left.mpr fun x hx hTx => hx (hTU hTx)) (n := (⊤ : ℕ∞))
  have hfcd : ContDiff ℝ ∞ (f : Euc4 → ℝ) :=
    contMDiff_iff_contDiff.mp f.contMDiff
  let F' : Euc4 → Euc4 := fun x => f x • F x
  refine ⟨F',contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hfcd.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hx))
    · have hz : ∀ᶠ y in 𝓝 x, f y = 0 := nhds_le_nhdsSet (show x ∈ Uᶜ from hx) hf0
      have hEq : F' =ᶠ[𝓝 x] fun _ => (0:Euc4) :=
        hz.mono fun y hy => by simp [F',hy]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  · intro x hx
    have ho : ∀ᶠ y in 𝓝 x, f y = 1 := nhds_le_nhdsSet hx hf1
    exact ho.mono fun y hy => by simp [F',hy]

/-- Genuine full-frame transport: the entire sphere lies in a regular
injective local chart. A compactly supported smoothing extension gives a
global external framing map. The derivative on the whole closed
framing is the product of the two bijective derivatives, and hence
smoothly regular including the seams of any prescribed patch. -/
theorem exists_regular_sphere_chart_transport_v3
    (D : CInfFramedSphere Euc4 ∅) {U K : Set Euc4} {F : Euc4 → Euc4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z))
    (hinj : InjOn F U) (hSub : range D.framing ⊆ U)
    (hClear : Disjoint (F '' range D.framing) K)
    (hDreg : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∃ D' : CInfFramedSphere Euc4 K,
      (∀ w v, D'.framing (w,v) = F (D.framing (w,v))) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (w,v)) ∘ sphereLocalFramedMap4D D' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hCompact : IsCompact (range D.framing) := isCompact_range D.framing.continuous
  obtain ⟨F',hF',hEq⟩ := exists_smooth_chart_extension_v3 hU hCompact hSub hF
  have hFr (p : SphereS2 × ClosedD2) : F' (D.framing p) = F (D.framing p) :=
    (hEq _ (mem_range_self p)).self_of_nhds
  let D' : CInfFramedSphere Euc4 K :=
    { framing := ⟨F' ∘ D.framing,hF'.continuous.comp D.framing.continuous⟩
      disjoint_K := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨p,rfl⟩ hp
        exact disjoint_left.mp hClear ⟨D.framing p,mem_range_self _,(hFr p).symm⟩ hp
      locally_injective := by
        intro p
        obtain ⟨V,hV,hVinj⟩ := D.locally_injective p
        refine ⟨V,hV,?_⟩
        intro x hx y hy heq
        apply hVinj hx hy
        apply hinj (hSub (mem_range_self x)) (hSub (mem_range_self y))
        exact (hFr x).symm.trans (heq.trans (hFr y))
      extMap := F' ∘ D.extMap
      contMDiff_extMap := hF'.contMDiff.comp D.contMDiff_extMap
      extMap_eq := fun w v => congrArg F' (D.extMap_eq w v) }
  refine ⟨D',fun w v => hFr (w,v),?_⟩
  intro w v
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)
  let L := sphereLocalFramedMap4D D w
  have hEqL : L z = D.framing (w,v) := by
    dsimp only [L,z,sphereLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_sphereLocalCoord4D,D.extMap_eq]
  have hBijL : Function.Bijective (fderiv ℝ L z) := by
    simpa only [chartAt_self_eq,OpenPartialHomeomorph.refl_apply,id_comp,L,z] using hDreg w v
  have hDifferentiable : DifferentiableAt ℝ L z := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hBijL
    have heq := hBijL.1 (a₁ := (0:Euc4)) (a₂ := WithLp.toLp 2 ![(1:ℝ),0,0,0]) (by simp)
    have hf := congrArg (fun u : Euc4 => u 0) heq
    norm_num at hf
  have hFd : Function.Bijective (fderiv ℝ F' (L z)) := by
    rw [hEqL,(hEq _ (mem_range_self (w,v))).fderiv_eq]
    exact hreg _ (hSub (mem_range_self (w,v)))
  have hComp : Function.Bijective (fderiv ℝ (F' ∘ L) z) := by
    rw [fderiv_comp z (hF'.differentiable (by simp) _) hDifferentiable]
    exact hFd.comp hBijL
  simpa only [chartAt_self_eq,OpenPartialHomeomorph.refl_apply,id_comp,
    z,L,sphereLocalFramedMap4D,D',Function.comp_def,id_eq] using hComp

#print axioms exists_smooth_chart_extension_v3
#print axioms exists_regular_sphere_chart_transport_v3

end Poincare4DModern.Core
