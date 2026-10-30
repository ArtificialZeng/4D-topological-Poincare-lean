import CompactChartAmbientCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCompactChartAmbientExtension
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

/-- Only the already proved joint smooth partial-chart extension theorem is
invoked here. No chart-frontier or smooth gluing argument is duplicated. -/
theorem compactChartAmbientExtensionTarget_holds : compactChartAmbientExtensionTarget := by
  intro X _ _ _ _ e Phi hPhi hPhiInv hPhi0 K hK hKs hFix U hKU
  have hPhiM : ContMDiff ((𝓘(ℝ,ℝ)).prod ICoord) ICoord ∞
      (fun q : ℝ × (ℂ × ℂ) => Phi q.1 q.2) := hPhi.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hPhiIM : ContMDiff ((𝓘(ℝ,ℝ)).prod ICoord) ICoord ∞
      (fun q : ℝ × (ℂ × ℂ) => (Phi q.1).symm q.2) := hPhiInv.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  obtain ⟨H,hH,hHI,hFormula,hImageCompact,hImageTarget,hOutside⟩ :=
    e.exists_diffeomorph_family_extension Phi hPhiM hPhiIM hK hKs
      (fun t p hp => (hFix t p hp).1)
  have hConj : ∀ t p,p∈e.source → H t (e p)=e (Phi t p) := by
    intro t p hp
    rw [(hFormula t (e p)).1]
    exact explicit_extension_conjugate e Phi t p hp
  refine ⟨{
    H := H
    joint_forward := hH
    joint_inverse := hHI
    initial := ?_
    coordinate_source := fun t => coordinate_preserves_carrier (Phi t).injective hKs
      (fun p hp => (hFix t p hp).1)
    coordinate_inverse_source := fun t => coordinate_preserves_carrier (Phi t).symm.injective hKs
      (fun p hp => (hFix t p hp).2)
    coordinate_K := fun t => coordinate_preserves_carrier (Phi t).injective (Subset.refl K)
      (fun p hp => (hFix t p hp).1)
    coordinate_inverse_K := fun t => coordinate_preserves_carrier (Phi t).symm.injective (Subset.refl K)
      (fun p hp => (hFix t p hp).2)
    chart_formula := fun t x => (hFormula t x).1
    inverse_chart_formula := fun t x => (hFormula t x).2
    conjugate := hConj
    conjugate_inverse := ?_
    fixed_coordinate := ?_
    support_compact := hImageCompact
    support_closed := hImageCompact.isClosed
    support_in_U := hKU
    outside_support := hOutside }⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hFormula 0 x).1]
    exact explicit_extension_initial e Phi hPhi0 x
  · intro t p hp
    rw [(hFormula t (e p)).2]
    exact explicit_extension_inverse_conjugate e Phi t p hp
  · intro t p hp hfixed
    rw [hConj t p hp,hfixed]

end Poincare4D.ActualCompactChartAmbientExtension
#print axioms Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds
