import B2SNativeBirthHeight

noncomputable section
set_option autoImplicit false

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}

omit [T2Space P] in
/-- Obtain the height-product chart at the admitted native interior regular
point, retaining its center and literal first height coordinate. -/
theorem exists_native_regular_height_chart (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p) (hreg : ¬ IsCriticalPointAt nativeModel S.f p) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞,
      (0 : E5) ∈ e.source ∧ e 0 = p ∧ ∀ y ∈ e.source, S.f (e y) = S.f p + y 0 := by
  let A : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ := mfderiv nativeModel 𝓘(ℝ,ℝ) S.f p
  have hA : A ≠ 0 := hreg
  have hav : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hav
  have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f p) := by
    change Surjective A
    intro t
    refine ⟨(t / A v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let E := ℝ × (Fin 4 → ℝ)
  have hdim : Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) -
      Module.finrank ℝ ℝ = 4 := by simp [Euclidean4]
  have hc : ∃ θ : PartialDiffeomorph nativeModel 𝓘(ℝ,E) (W U) E ∞,
      p ∈ θ.source ∧ (∀ x ∈ θ.source, (θ x).1 = S.f x) ∧ (θ p).2 = 0 := by
    let n := Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) - Module.finrank ℝ ℝ
    have h := DifferentialGeometry.Manifold.RegularLevel.exists_interior_submersion_coordinates
      (I := nativeModel) S.smooth hint hsurj
    change ∃ θ : PartialDiffeomorph nativeModel 𝓘(ℝ,ℝ × (Fin n → ℝ))
        (W U) (ℝ × (Fin n → ℝ)) ∞,
        p ∈ θ.source ∧ (∀ x ∈ θ.source, (θ x).1 = S.f x) ∧ (θ p).2 = 0 at h
    have hn : n = 4 := hdim
    rw [hn] at h
    exact h
  obtain ⟨θ, hθ, hcoord, hcenter⟩ := hc
  let split : E5 ≃ₗ[ℝ] E :=
    { toEquiv := (Fin.consEquiv (fun _ : Fin 5 => ℝ)).symm
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  let splitDiff := split.toContinuousLinearEquiv.toDiffeomorph
  let translate : E ≃ₘ[ℝ] E :=
    { toEquiv := Equiv.addLeft ((S.f p, 0) : E)
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  let e := splitDiff.toPartialDiffeomorph.trans
    (translate.toPartialDiffeomorph.trans θ.symm)
  have h0 : translate (splitDiff 0) = θ p := by
    change (S.f p + 0, (0 : Fin 4 → ℝ) + 0) = θ p
    rw [add_zero, add_zero]
    exact Prod.ext (hcoord p hθ).symm hcenter.symm
  have h0t : translate (splitDiff 0) ∈ θ.target := h0 ▸ θ.map_source hθ
  refine ⟨e, ⟨mem_univ _, mem_univ _, h0t⟩, ?_, ?_⟩
  · change θ.symm (translate (splitDiff 0)) = p
    rw [h0]
    exact θ.left_inv hθ
  · intro y hy
    let z := translate (splitDiff y)
    have hz : z ∈ θ.target := hy.2.2
    calc
      S.f (e y) = (θ (θ.symm z)).1 := (hcoord (θ.symm z) (θ.map_target hz)).symm
      _ = z.1 := congrArg Prod.fst (θ.right_inv hz)
      _ = S.f p + y 0 := rfl

/-- Insert the original local birth at a genuine regular point of the
admitted native band of the same chunk. -/
theorem exists_native_birth_at_regular_point (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p)
    (hwhere : p ∈ interior Z.carrier \ closure D.N)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f p ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞,
      e 0 = p ∧ Nonempty (NativeBirthHeight S e a (S.f p) b) := by
  obtain ⟨e, he, h0, hs⟩ := exists_native_regular_height_chart S p hint hreg
  exact ⟨e, h0, exists_native_birth_height S e he (h0.symm ▸ hwhere) (h0.symm ▸ hreg)
    ha hab.1 hab.2 hb hs⟩

end Poincare4D.B2S
