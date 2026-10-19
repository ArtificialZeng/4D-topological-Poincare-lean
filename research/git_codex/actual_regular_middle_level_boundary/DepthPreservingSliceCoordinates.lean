import ProductBoundaryTransversality
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts

/-! The public reference boundary-slice producer forgets its exact depth
readout. This bounded strengthening retains the two coordinate equations
already used in its proof, for the literal physical-end boundary consumer.
Proof follows reference HalfSpaceSliceCharts.exists_sliceChart_of_zero. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Manifold.RegularLevel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {d : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Pair-submersion coordinates preserve actual boundary depth, not only
membership in a halfspace. The ambient interior premise is applied to the
produced smooth extension, never to the original W boundary point. -/
theorem exists_depth_preserving_slice_coordinates
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    {Ψ : M → G} (hΨ : ContMDiff I 𝓘(ℝ,G) ∞ Ψ)
    {B : M → ℝ} (hB : ContMDiff I 𝓘(ℝ,ℝ) ∞ B)
    {x : M} (hx : I.IsInteriorPoint x) (hBx : B x = 0)
    (hreg : Surjective (mfderiv I 𝓘(ℝ,G × ℝ) (fun y => (Ψ y,B y)) x)) :
    ∃ Φ : PartialDiffeomorph I ((𝓡∂ (d+1)).prod 𝓘(ℝ,G)) M
      (EuclideanHalfSpace (d+1) × G) ∞,
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source,
        (Φ y).1.val 0 = B y+1 ∧ (Φ y).2 = Ψ y := by
  obtain ⟨θ, hxθ, hθ, hθ0⟩ := exists_interior_submersion_coordinates (hΨ.prodMk_space hB) hx hreg
  have hjd : Module.finrank ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (G × ℝ)) → ℝ) =
      Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self]
    omega
  let L : (Fin (Module.finrank ℝ E - Module.finrank ℝ (G × ℝ)) → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq hjd
  let C : (ℝ × (Fin d → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (Fin.consEquivL ℝ (fun _ : Fin (d + 1) => ℝ)).trans (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
  have hC : ∀ b v, C (b, v) 0 = b := fun b v => by simp [C]
  let A : ((G × ℝ) × (Fin (Module.finrank ℝ E - Module.finrank ℝ (G × ℝ)) → ℝ)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (d + 1)) × G) :=
    ((ContinuousLinearEquiv.prodAssoc ℝ G ℝ _).trans (ContinuousLinearEquiv.prodComm ℝ G _)).trans
      ((((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L).trans C).prodCongr
        (ContinuousLinearEquiv.refl ℝ G))
  let θ' := θ.trans (sliceAffine A ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1))),
    (0 : G))).toPartialDiffeomorph
  have hθ'1 : ∀ y, (θ' y).1 0 = (θ y).1.2 + 1 := by
    intro y
    change (C ((θ y).1.2, L (θ y).2) + EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin (d + 1))) 0 = _
    rw [PiLp.add_apply, hC]
    simp
  have hθ'2 : ∀ y, (θ' y).2 = (θ y).1.1 := fun y => add_zero _
  let Φ := θ'.trans (sliceHalfSpaceProd G)
  have hx1 : 0 < (θ' x).1 0 := by
    rw [hθ'1, hθ x hxθ, hBx]
    norm_num
  have hxΦ : x ∈ Φ.source := ⟨⟨hxθ, mem_univ _⟩, hx1⟩
  refine ⟨Φ, hxΦ, ?_⟩
  intro y hy
  have hyθ : y ∈ θ.source := hy.1.1
  refine ⟨?_,?_⟩
  · rw [(sliceHalfSpaceProd_trans_spec θ' hy).1, hθ'1,hθ y hyθ]
  · rw [(sliceHalfSpaceProd_trans_spec θ' hy).2,hθ'2,hθ y hyθ]

end Poincare4D.ActualRegularMiddleLevelBoundary
