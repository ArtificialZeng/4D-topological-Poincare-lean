import B2SOriginalRecenterKernel

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

private theorem recenter_ranges
    {E F L R : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup L] [Module ℝ L] [AddCommGroup R] [Module ℝ R]
    (dx : E →ₗ[ℝ] ℝ) (dy : F →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] F) (du : L →ₗ[ℝ] E) (dv : R →ₗ[ℝ] E)
    (h : du.range ⊔ dv.range = dx.ker)
    (e : dx.ker ≃ₗ[ℝ] dy.ker) (he : ∀ w, (e w : F) = A w) :
    (A.comp du).range ⊔ (A.comp dv).range = dy.ker := by
  have hu : du.range ≤ dx.ker := h ▸ le_sup_left
  have hv : dv.range ≤ dx.ker := h ▸ le_sup_right
  apply le_antisymm
  · apply sup_le
    · rintro z ⟨u, rfl⟩
      have hmem : du u ∈ dx.ker := hu ⟨u, rfl⟩
      rw [LinearMap.comp_apply, ← he ⟨du u, hmem⟩]
      exact (e ⟨du u, hmem⟩).2
    · rintro z ⟨v, rfl⟩
      have hmem : dv v ∈ dx.ker := hv ⟨v, rfl⟩
      rw [LinearMap.comp_apply, ← he ⟨dv v, hmem⟩]
      exact (e ⟨dv v, hmem⟩).2
  · intro z hz
    let w := e.symm ⟨z, hz⟩
    have hw : (w : E) ∈ du.range ⊔ dv.range := by
      rw [h]
      exact w.2
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hw
    refine Submodule.mem_sup.mpr ⟨A (du u), ⟨u, rfl⟩, A (dv v), ⟨v, rfl⟩, ?_⟩
    rw [← map_add, huv, ← he]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- The original incoming and outgoing plaque parameters remain transverse on
the requested original common level. -/
theorem recenter_transverse {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    LinearMap.range (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel
      (B.recenterPlaque s ∘ X.u) 0).toLinearMap ⊔
    LinearMap.range (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel
      (B.recenterPlaque s ∘ X.v) 0).toLinearMap =
    LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma (B.plaqueTime s))).toLinearMap := by
  obtain ⟨e, he⟩ := B.recenter_kernel_iso_exists hs
  have hu := mfderiv_comp 0
    ((B.recenterPlaque_smooth s).mdifferentiableAt (by simp) (x := X.u 0))
    (X.u_smooth.mdifferentiableAt (by simp))
  have hv := mfderiv_comp 0
    ((B.recenterPlaque_smooth s).mdifferentiableAt (by simp) (x := X.v 0))
    (X.v_smooth.mdifferentiableAt (by simp))
  let d : W U → TangentSpace nativeModel (X.gamma 0) →L[ℝ]
      TangentSpace nativeModel (B.recenterPlaque s (X.gamma 0)) :=
    fun x => mfderiv nativeModel nativeModel (B.recenterPlaque s) x
  change _ = (d (X.u 0)).comp _ at hu
  change _ = (d (X.v 0)).comp _ at hv
  rw [X.u_zero] at hu
  rw [X.v_zero] at hv
  have hu' : mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.u) 0 =
      (mfderiv nativeModel nativeModel (B.recenterPlaque s) (X.gamma 0)).comp
        (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel X.u 0) := by
    exact hu
  have hv' : mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel (B.recenterPlaque s ∘ X.v) 0 =
      (mfderiv nativeModel nativeModel (B.recenterPlaque s) (X.gamma 0)).comp
        (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel X.v 0) := by
    exact hv
  rw [hu', hv']
  exact recenter_ranges _ _ _ _ _ X.transverse e he

end OriginalCommonRegularTube
end Poincare4D.B2S
