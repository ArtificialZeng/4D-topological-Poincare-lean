import B2CRegularEndsPairBandR3
import B2CReferenceAmbientBandR3
import B2CFiniteWindowR3

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open ActualNativeCriticalValueShift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- The exterior extension and end tangencies are chosen once, on the
reference prescription. Every subsequent state gets its own actual
adjacent window from these same data. -/
structure B2CReferenceRegularEndsBand (A : AdmissibleInputR3 D) where
  compact_band : IsCompact (D.base ⁻¹' Icc A.δ (1-A.δ))
  exterior_regular : ∀ x ∉ Z.carrier, D.base x ∈ Icc A.δ (1-A.δ) →
    ¬ IsCriticalPointAt nativeModel D.base x
  physical_marked : nativeModel.boundary (W U) ∩ Z.carrier ⊆ D.N
  bottom_regular : ∀ x : P, D.base (bottom (U : Set P) x) ∈ Icc A.δ (1-A.δ) →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y => D.base (bottom (U : Set P) y)) x
  top_regular : ∀ x : U, D.base (top (U : Set P) x) ∈ Icc A.δ (1-A.δ) →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U => D.base (top (U : Set P) y)) x
  tangent_neighborhood : Set (W U)
  tangent_open : IsOpen tangent_neighborhood
  collar_in : (closure D.N ∩ Z.carrier) ∩ D.base ⁻¹' Icc A.δ (1-A.δ) ⊆ tangent_neighborhood
  tangent_field : ∀ x ∈ tangent_neighborhood,
    x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
        (toNativeField D.Vref x) : ℝ) = 0

theorem regular_ends_pair_bands_of_reference {A : AdmissibleInputR3 D}
    (H : B2CReferenceRegularEndsBand A) : B2CRegularEndsPairBandSupply A := by
  intro S hinj p q hpq hadj
  let T := S.val
  have hCover (x : W U) (hx : T.f x ∈ Icc A.δ (1-A.δ)) :
      x ∈ Z.carrier ∪ D.base ⁻¹' Icc A.δ (1-A.δ) := by
    by_cases h : x ∈ Z.carrier
    · exact Or.inl h
    · right
      change D.base x ∈ Icc A.δ (1-A.δ)
      exact (state_reference_exterior_germ T h).eq_of_nhds ▸ hx
  have hc (x : W U) (hx : T.f x ∈ Icc A.δ (1-A.δ))
      (hm : IsCriticalPointAt nativeModel T.f x) : x ∈ Crit T := by
    refine ⟨?_,hm⟩
    by_contra h
    have he := state_reference_exterior_germ T h
    have hf : D.base x ∈ Icc A.δ (1-A.δ) := he.eq_of_nhds ▸ hx
    apply H.exterior_regular x h hf
    have hshape : LocalShiftShape (I := nativeModel) D.base T.f 0 x := Or.inl he
    exact (hshape.critical_iff D.smooth).mp hm
  have hF : {x | T.f x ∈ Icc A.δ (1-A.δ) ∧ IsCriticalPointAt nativeModel T.f x}.Finite :=
    T.critical.subset (fun x hx => hc x hx.1 hx.2)
  obtain ⟨a,b,ha,haP,hQb,hb,hreg,hpair⟩ := b2c_exists_finite_pair_substrip hF
    (fun x hx y hy h => hinj (hc x (Ioo_subset_Icc_self hx.1) hx.2)
      (hc y (Ioo_subset_Icc_self hy.1) hy.2) h)
    (S.property p hpq.1) (S.property q hpq.2.1) hpq.1.2 hpq.2.1.2
    (fun x hx h => hadj x (hc x (Ioo_subset_Icc_self hx) h))
  have hsub : Icc a b ⊆ Icc A.δ (1-A.δ) := Icc_subset_Icc ha.le hb.le
  have hK : IsCompact (T.f ⁻¹' Icc a b) := (Z.compact.union H.compact_band).of_isClosed_subset
    (isClosed_Icc.preimage T.smooth.continuous) (fun x hx => hCover x (hsub hx))
  have hPhys {x : W U}
      (h : x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
      x ∈ nativeModel.boundary (W U) := by
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact h
  have hHeight (x : W U) (hx : x ∈ nativeModel.boundary (W U)) : T.f x = D.base x := by
    by_cases hZ : x ∈ Z.carrier
    · exact T.fixed (H.physical_marked ⟨hx,hZ⟩)
    · exact (state_reference_exterior_germ T hZ).eq_of_nhds
  have hField (x : W U) (hx : x ∈ nativeModel.boundary (W U)) : T.V x = D.Vref x := by
    by_cases hZ : x ∈ Z.carrier
    · exact T.V_fixed x (H.physical_marked ⟨hx,hZ⟩)
    · obtain ⟨K,hK,_,hV⟩ := T.joint_support
      exact hV x (fun h => hZ (interior_subset (hK.2 h).1))
  have heB : (fun x : P => T.f (bottom (U : Set P) x)) = (fun x : P => D.base (bottom (U : Set P) x)) :=
    funext fun x => hHeight _ (hPhys (Or.inl (mem_range_self x)))
  have heT : (fun x : U => T.f (top (U : Set P) x)) = (fun x : U => D.base (top (U : Set P) x)) :=
    funext fun x => hHeight _ (hPhys (Or.inr (mem_range_self x)))
  refine ⟨⟨a,b,ha,hb,⟨haP,hpq.2.2.1.trans hQb⟩,⟨haP.trans hpq.2.2.1,hQb⟩,hK,?_,?_,
    H.tangent_neighborhood,H.tangent_open,?_,?_,?_⟩⟩
  · intro x hx
    rw [heB]
    exact H.bottom_regular x (hHeight _ (hPhys (Or.inl (mem_range_self x))) ▸ hsub hx)
  · intro x hx
    rw [heT]
    exact H.top_regular x (hHeight _ (hPhys (Or.inr (mem_range_self x))) ▸ hsub hx)
  · intro x hx
    apply H.collar_in
    refine ⟨hx.1,?_⟩
    change D.base x ∈ Icc A.δ (1-A.δ)
    exact b2c_band_height_eq_closed T hx.1.1 ▸ hsub hx.2
  · intro x hx hP
    have he : toNativeField T.V x = toNativeField D.Vref x :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hField x (hPhys hP))
    rw [he]
    exact H.tangent_field x hx hP
  · intro x hx hm
    have hxA := (fun h => (hreg x (Or.inl h)) hm : T.f x ≠ a)
    have hxB := (fun h => (hreg x (Or.inr h)) hm : T.f x ≠ b)
    exact hpair x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxA),lt_of_le_of_ne hx.2 hxB⟩ hm

def B2CReferenceAmbientBand.toRegularEnds {A : AdmissibleInputR3 D}
    (H : B2CReferenceAmbientBand A) : B2CReferenceRegularEndsBand A := by
  have hPhys {x : W U}
      (h : x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
      x ∈ nativeModel.boundary (W U) := by
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact h
  refine ⟨H.compact_band,H.exterior_regular,H.physical_marked,?_,?_,nativeModel.interior (W U),
    nativeModel.isOpen_interior (n := ∞) (by simp),?_,?_⟩
  · intro x hx
    exact (H.physical_off_band _ (hPhys (Or.inl (mem_range_self x))) hx).elim
  · intro x hx
    exact (H.physical_off_band _ (hPhys (Or.inr (mem_range_self x))) hx).elim
  · intro x hx
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    exact fun h => H.physical_off_band x h hx.2
  · intro x hx hP
    exact ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx (hPhys hP)).elim

theorem b2s2R3_of_reference_regular_ends_band [SigmaCompactSpace (W U)] {A : AdmissibleInputR3 D}
    (H : B2CReferenceRegularEndsBand A) : B2S2R3 A :=
  b2s2R3_of_regular_ends_pair_bands (regular_ends_pair_bands_of_reference H)

end Poincare4D.B2S
