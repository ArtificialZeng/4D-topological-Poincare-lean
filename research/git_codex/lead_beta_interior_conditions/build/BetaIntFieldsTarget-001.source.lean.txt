import BetaIntFromFields

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaInterior
open FiniteBranchingPlumbingTower PlacementContract ActualBetaDesign BetaLocalization
variable {T : LevelTree} {D : SBDefiningData T}

/-- Residual geometry on the original quotient. No recognition or approximation
conclusion is included. Whether `regular_negative` is redundant in the full
presentation is not settled in this package. -/
structure BetaInteriorGeometry (B : BetaPresentation D) : Prop where
  proper : IsProperMap B.q
  regular_negative : ∀ x, x ∈ B.negativeFace → ∀ z, B.q z = B.q x → z = x

/-- A useful stronger geometric supplier: exclude the negative face from support. -/
theorem geometry_of_support_separation (B : BetaPresentation D)
    (hp : IsProperMap B.q) (hs : Disjoint B.negativeFace B.support) :
    BetaInteriorGeometry B := by
  refine ⟨hp,?_⟩
  intro x hx z hz
  have hxs : x ∉ B.support := fun h => Set.disjoint_left.mp hs hx h
  exact (B.singleton_off_support hxs hz.symm).symm

/-- Boundary singleton fibres prevent an interior fibre from crossing the boundary. -/
theorem saturated_of_regular {X Y : Type*} {q : X → Y} {U : Set X}
    (hr : ∀ x, x ∉ U → ∀ z, q z = q x → z = x) : q ⁻¹' (q '' U) = U := by
  ext x
  constructor
  · rintro ⟨z,hz,hzx⟩
    by_contra hx
    exact hx (hr x hx z hzx ▸ hz)
  · intro hx
    exact ⟨x,hx,rfl⟩

variable (B : BetaPresentation D) {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X,Y))
    (model_eq : ∀ x, q x = realizedBetaMap B r (m x))

include model_eq in
theorem interior_proper (g : BetaInteriorGeometry B) : IsProperMap q := by
  have he : (q : X → Y) = r ∘ B.q ∘ m := funext model_eq
  rw [he]
  exact r.isProperMap.comp (g.proper.comp m.isProperMap)

include model_eq in
theorem interior_regular_complement (g : BetaInteriorGeometry B) :
    ∀ x, x ∉ m ⁻¹' B.Interior → ∀ z, q z = q x → z = x := by
  intro x hx z h
  have hneg : m x ∈ B.negativeFace := by simpa [BetaPresentation.Interior] using hx
  apply m.injective
  apply g.regular_negative (m x) hneg (m z)
  apply r.injective
  exact (model_eq z).symm.trans (h.trans (model_eq x))

include model_eq in
theorem interior_saturated (g : BetaInteriorGeometry B) :
    q ⁻¹' (q '' (m ⁻¹' B.Interior)) = m ⁻¹' B.Interior :=
  saturated_of_regular (interior_regular_complement B r m q model_eq g)

include model_eq in
theorem interior_open_target (g : BetaInteriorGeometry B) : IsOpen (q '' (m ⁻¹' B.Interior)) := by
  apply (interior_quotient B r m q model_eq).isCoinducing.isOpen_preimage.mp
  rw [interior_saturated B r m q model_eq g]
  exact interior_open_source B m

include model_eq in
theorem interiorConditions_of_geometry :
    BetaInteriorGeometry B → InteriorConditions q (m ⁻¹' B.Interior) := by
  intro g
  exact ⟨interior_proper B r m q model_eq g,
    interior_surjective B r m q model_eq, interior_open_source B m,
    interior_open_target B r m q model_eq g,
    interior_saturated B r m q model_eq g,
    interior_regular_complement B r m q model_eq g⟩

include model_eq in
/-- Necessity: the two residual fields add no strength beyond the six requested clauses. -/
theorem geometry_of_interiorConditions (hc : InteriorConditions q (m ⁻¹' B.Interior)) :
    BetaInteriorGeometry B := by
  constructor
  · have he : (B.q : D.Retained → B.Space) = r.symm ∘ q ∘ m.symm := by
      funext z
      apply r.injective
      simpa [realizedBetaMap] using (model_eq (m.symm z)).symm
    rw [he]
    exact r.symm.isProperMap.comp (hc.proper.comp m.symm.isProperMap)
  · intro x hx z h
    have hout : m.symm x ∉ m ⁻¹' B.Interior := by
      simpa [BetaPresentation.Interior] using hx
    have he : q (m.symm z) = q (m.symm x) := by
      rw [model_eq,model_eq]
      change r (B.q (m (m.symm z))) = r (B.q (m (m.symm x)))
      simp [h]
    have he' := hc.regular_complement (m.symm x) hout (m.symm z) he
    exact m.symm.injective he'

include model_eq in
theorem geometry_iff_interiorConditions :
    BetaInteriorGeometry B ↔ InteriorConditions q (m ⁻¹' B.Interior) :=
  ⟨interiorConditions_of_geometry B r m q model_eq,
    geometry_of_interiorConditions B r m q model_eq⟩

end Poincare4D.BetaInterior
