import CappedTopDeformation

/-! Apply the stationary construction to the original homotopy four-sphere.
The same chosen U and literal W support the existing bottom proper equivalence
and the stronger, top-fixed deformation. No smoothing or product is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology DifferentialGeometry.Topology
open scoped ContinuousMap
universe u

/-- On the actual capped cobordism, the entire top face is fixed throughout
the proper deformation. The bottom proper equivalence is retained on exactly
the same W, together with its genuine closed chart-ball cap. -/
theorem exists_actual_top_strong_deformation
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ U : Set ({p}ᶜ : Set M), IsOpen U ∧ U.Nonempty ∧
      (∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧ b '' diskInterior 4 = U ∧
        ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
          φ.source = U ∧ φ.target = UnitCap Euclidean4) ∧
      (∃ (r : C(CappedCylinder U, ({p}ᶜ : Set M)))
        (L : (r.comp (bottom U)).Homotopy (ContinuousMap.id ({p}ᶜ : Set M)))
        (R : ((bottom U).comp r).Homotopy (ContinuousMap.id (CappedCylinder U))),
        IsProperMap (bottom U) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R) ∧
      (∃ (r : C(CappedCylinder U, U))
        (R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
          ((top U).comp r) (range (top U))),
        r.comp (top U) = ContinuousMap.id U ∧
        IsProperMap (top U) ∧ IsProperMap r ∧ IsProperMap R) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  obtain ⟨U, F, G, H, hU, hF, hG, hH, hFU, hGU, hHU, hfix, hGF, hFG,
      b, hb, hbU, φ, hφs, hφt⟩ := exists_actual_stationary_unitcap_control h p
  have hUn : U.Nonempty := by
    rw [← hbU]
    exact ⟨b (diskCenter 4), diskCenter 4, diskCenter_mem_diskInterior, rfl⟩
  exact ⟨U, hU, hUn, ⟨b, hb, hbU, φ, hφs, hφt⟩,
    capped_bottom_transfer hU F G H hF hG hH hFU hGU hHU,
    capped_top_strong_deformation hU F G H hF hG hH hFU hGU hHU hfix hGF hFG⟩

end Poincare4D.ProperCobordism
