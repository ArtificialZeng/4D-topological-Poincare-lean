import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CappedEndTransfer

noncomputable section

/-!
Actual topological proper-homotopy bridge in Freedman Corollary 1.2.
The REAL subspace W=(P×[0,1))∪(U×{1}) has both end inclusions proper
homotopy equivalences. U is constructed as the interior of a genuine closed
chart ball of the original puncture, with an actual open partial chart.

No smoothing of P or W, smooth proper h-cobordism, W product theorem,
Euclidean recognition, or original Poincare theorem is asserted here.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology DifferentialGeometry.Topology
open scoped ContinuousMap
universe u

/-- Exact agreement with Freedman's literal subset of P × [0,1]. -/
theorem capped_eq_union {X : Type u} [TopologicalSpace X] (U : Set X) :
    CappedCylinder U = ((univ : Set X) ×ˢ Set.Iio (1 : unitInterval)) ∪
      (U ×ˢ ({1} : Set unitInterval)) := by
  ext z
  constructor
  · rintro (ht | hx)
    · exact Or.inl ⟨mem_univ _,ht⟩
    · by_cases ht : z.2 < 1
      · exact Or.inl ⟨mem_univ _,ht⟩
      · exact Or.inr ⟨hx,le_antisymm z.2.property.2 (le_of_not_gt ht)⟩
  · rintro (⟨_,ht⟩ | ⟨hx,_⟩)
    · exact Or.inl ht
    · exact Or.inr hx

/-- Under only the original homotopy-four-sphere hypotheses, construct a
real open chart ball U in its actual puncture, the literal capped space,
and BOTH proper end-equivalences. Every inverse homotopy is proper as a
whole closed-time cylinder map. -/
theorem exists_actual_proper_capped_cobordism
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ U : Set ({p}ᶜ : Set M), IsOpen U ∧ U.Nonempty ∧
      (∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧ b '' diskInterior 4 = U ∧
        ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
          φ.source = U ∧ φ.target = UnitCap Euclidean4) ∧
      (∃ (r : C(CappedCylinder U,({p}ᶜ : Set M)))
        (L : (r.comp (bottom U)).Homotopy (ContinuousMap.id ({p}ᶜ : Set M)))
        (R : ((bottom U).comp r).Homotopy (ContinuousMap.id (CappedCylinder U))),
        IsProperMap (bottom U) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R) ∧
      (∃ (r : C(CappedCylinder U,U))
        (L : (r.comp (top U)).Homotopy (ContinuousMap.id U))
        (R : ((top U).comp r).Homotopy (ContinuousMap.id (CappedCylinder U))),
        IsProperMap (top U) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  obtain ⟨U,F,G,H,hU,hF,hG,hH,hFU,hGU,hHU,hGF,hFG,b,hb,hbU,φ,hφs,hφt⟩ :=
    exists_actual_unitcap_control h p
  have hUn : U.Nonempty := by
    rw [← hbU]
    exact ⟨b (diskCenter 4),diskCenter 4,diskCenter_mem_diskInterior,rfl⟩
  exact ⟨U,hU,hUn,⟨b,hb,hbU,φ,hφs,hφt⟩,
    capped_bottom_transfer hU F G H hF hG hH hFU hGU hHU,
    capped_top_transfer hU F G H hF hG hH hFU hGU hHU hGF hFG⟩

end Poincare4D.ProperCobordism
