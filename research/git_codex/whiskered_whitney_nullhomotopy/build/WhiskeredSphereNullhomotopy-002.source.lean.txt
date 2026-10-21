import WhiskeredSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.WhiskeredWhitney
universe w
open CleanSphereArcs ActualWhitneyCircle

/-- Lift BOTH actual clean arcs through their original compact injective
sphere maps. Only after proving the full mapped paths equal the original arcs
do we use source simple connectivity and the actual label comparison. -/
theorem actual_clean_arcs_homotopic_of_labels {V : Type w}
    [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V))
    (hf : Injective f) (hg : Injective g) (W : SheetWhiskers f g) (A : CleanArcPair V)
    (hleft : ∀ t, A.left t ∈ range f) (hright : ∀ t, A.right t ∈ range g)
    (aₓ aᵧ bₓ bᵧ : SphereTwo)
    (hf₀ : f aₓ = A.left 0) (hf₁ : f aᵧ = A.left 1)
    (hg₀ : g bₓ = A.left 0) (hg₁ : g bᵧ = A.left 1)
    (pₓ : Path W.leftAnchor aₓ) (pᵧ : Path W.leftAnchor aᵧ)
    (qₓ : Path W.rightAnchor bₓ) (qᵧ : Path W.rightAnchor bᵧ)
    (he : whiskeredIntersectionLabel W (hf₀.trans hg₀.symm) pₓ qₓ =
      whiskeredIntersectionLabel W (hf₁.trans hg₁.symm) pᵧ qᵧ) :
    (cleanLeftPath A).Homotopic (cleanRightPath A) := by
  let _ : SimplyConnectedSpace SphereTwo := sphereTwo_source_simplyConnected
  let p := liftSheetPath f hf A.left hleft aₓ aᵧ hf₀ hf₁
  let q := liftSheetPath g hg A.right hright bₓ bᵧ
    (hg₀.trans A.start) (hg₁.trans A.finish)
  have h := mapped_source_paths_homotopic_of_labels f g W
    (hf₀.trans hg₀.symm) (hf₁.trans hg₁.symm) pₓ pᵧ qₓ qᵧ p q he
  have hp : (p.map f.continuous).cast hf₀.symm hf₁.symm = cleanLeftPath A := by
    apply Path.ext
    funext t
    exact liftSheetPath_map f hf A.left hleft aₓ aᵧ hf₀ hf₁ t
  have hq : ((q.map g.continuous).cast (hf₀.trans hg₀.symm) (hf₁.trans hg₁.symm)).cast
      hf₀.symm hf₁.symm = cleanRightPath A := by
    apply Path.ext
    funext t
    exact liftSheetPath_map g hg A.right hright bₓ bᵧ
      (hg₀.trans A.start) (hg₁.trans A.finish) t
  have hactual := h.pathCast hf₀.symm hf₁.symm
  rw [hp,hq] at hactual
  exact hactual

end Poincare4D.WhiskeredWhitney
