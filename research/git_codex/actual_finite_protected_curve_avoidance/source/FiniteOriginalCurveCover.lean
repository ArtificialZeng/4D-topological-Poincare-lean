import CurveCoverPacket

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualProtectedCurveAvoidance
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

structure IndexedCurvePacket {m : ℕ} (d : ℂ → X) (c : Fin m → ℝ → ℂ) (U : Set ℂ) where
  curveIndex : Fin m
  center : CurvePair
  data : CurveCoverData d (c curveIndex) U center

/-- Cover ALL original curve coincidences before any master family or new
separation scale exists. Compactness, not finite curve fibres, supplies the
finite subcover. Both the curve label and all genuine packets are retained. -/
theorem exists_finite_original_curve_cover {m : ℕ}
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hprotected : InjOn d (S \ U))
    (c : Fin m → ℝ → ℂ) (hc : ∀ i,ContDiff ℝ ∞ (c i))
    (hcurve : ∀ i,MapsTo (c i) (Icc (0:ℝ) 1) (S \ U)) :
    ∃ (n : ℕ) (D : Fin n → IndexedCurvePacket d c U),
      (∀ j,(D j).center∈originalCurvePairs d (c (D j).curveIndex) S) ∧
      ∀ i,originalCurvePairs d (c i) S ⊆
        ⋃ j,{q | (D j).curveIndex=i ∧ q∈interior (D j).data.core} := by
  classical
  let Z (i : Fin m) := originalCurvePairs d (c i) S
  have hlocal (i : Fin m) (q : Z i) : Nonempty (CurveCoverData d (c i) U q) :=
    exists_curve_cover_data d hd (c i) (hc i).continuous S U hU hint (hcurve i) hprotected q q.property
  let oldData (i : Fin m) (q : Z i) := Classical.choice (hlocal i q)
  have hsub (i : Fin m) : ∃ t : Finset (Z i),
      Z i ⊆ ⋃ q∈t,interior (oldData i q).core := by
    apply (originalCurvePairs_compact d hd S hS himm hint (c i) (hc i).continuous).elim_finite_subcover
      (fun q : Z i=>interior (oldData i q).core) (fun _=>isOpen_interior)
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,(oldData i ⟨q,hq⟩).center_core⟩
  choose t ht using hsub
  let T := Σ i : Fin m,{q : Z i // q∈t i}
  let E : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let D : Fin (Fintype.card T) → IndexedCurvePacket d c U := fun j=>
    { curveIndex := (E.symm j).1
      center := (E.symm j).2.val.val
      data := oldData (E.symm j).1 (E.symm j).2.val }
  refine ⟨Fintype.card T,D,?_,?_⟩
  · intro j
    exact (E.symm j).2.val.property
  · intro i q hq
    obtain ⟨r,hr,hqcore⟩ := mem_iUnion₂.mp (ht i hq)
    refine mem_iUnion.mpr ⟨E ⟨i,⟨r,hr⟩⟩,?_⟩
    change (E.symm (E ⟨i,⟨r,hr⟩⟩)).1=i ∧
      q∈interior (oldData (E.symm (E ⟨i,⟨r,hr⟩⟩)).1 (E.symm (E ⟨i,⟨r,hr⟩⟩)).2.val).core
    rw [E.symm_apply_apply]
    exact ⟨rfl,hqcore⟩

end Poincare4D.ActualFiniteProtectedCurveAvoidance
