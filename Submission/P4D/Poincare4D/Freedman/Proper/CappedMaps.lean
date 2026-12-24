import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.StandardCapEnds

noncomputable section

/-! Actual cap-preserving maps lift to the literal W. Exact inverse-image
control at the deleted face is essential and is never replaced by ordinary
homotopy information. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpen_capped {U : Set X} (hU : IsOpen U) : IsOpen (CappedCylinder U) :=
  ((isOpen_Iio (a := (1 : unitInterval))).preimage continuous_snd).union (hU.preimage continuous_fst)

/-- Exact cap-preimage identity makes the map proper at the deleted face. -/
def capLift {U : Set X} {V : Set Y} (f : C(X, Y))
    (hf : ∀ x, x ∈ U ↔ f x ∈ V) : C(CappedCylinder U, CappedCylinder V) :=
  ⟨fun z => ⟨(f z.val.1, z.val.2), z.property.elim Or.inl (fun hx => Or.inr ((hf _).mp hx))⟩,
    ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- Properness is obtained by the exact pullback of compact preimages in
Y × I. This includes sequences approaching the missing top face. -/
theorem proper_capLift [T2Space Y] [LocallyCompactSpace Y]
    {U : Set X} {V : Set Y} (hV : IsOpen V) (f : C(X, Y))
    (hf : ∀ x, x ∈ U ↔ f x ∈ V) (hp : IsProperMap f) : IsProperMap (capLift f hf) := by
  let : LocallyCompactSpace (CappedCylinder V) := (isOpen_capped hV).locallyCompactSpace
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(capLift f hf).continuous, ?_⟩
  intro K hK
  apply Subtype.isCompact_iff.mpr
  have he : (Subtype.val : CappedCylinder U → X × unitInterval) ''
      ((capLift f hf) ⁻¹' K) =
      (Prod.map f id) ⁻¹' ((Subtype.val : CappedCylinder V → Y × unitInterval) '' K) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨capLift f hf w, hw, rfl⟩
    · rintro ⟨w, hw, he⟩
      have hz : z ∈ CappedCylinder U := by
        have hv : Prod.map f id z ∈ CappedCylinder V := he ▸ w.property
        exact hv.elim Or.inl (fun h => Or.inr ((hf z.1).mpr h))
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      have hw' : capLift f hf ⟨z, hz⟩ = w := Subtype.ext he.symm
      change (capLift f hf) ⟨z, hz⟩ ∈ K
      rw [hw']
      exact hw
  rw [he]
  exact (hp.prodMap isProperMap_id).isCompact_preimage (hK.image continuous_subtype_val)

/-- Families preserve the exact cap-preimage identity at every time. -/
def capFamily {U : Set X} (H : C(unitInterval × X, X))
    (hU : ∀ s x, x ∈ U ↔ H (s, x) ∈ U) :
    C(unitInterval × CappedCylinder U, CappedCylinder U) :=
  ⟨fun z => ⟨(H (z.1, z.2.val.1), z.2.val.2),
      z.2.property.elim Or.inl (fun hx => Or.inr ((hU z.1 _).mp hx))⟩,
    ((H.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- Uniform properness of the entire lifted family, rather than merely its
individual maps. The proof uses the full proper input H : I × X → X. -/
theorem proper_capFamily [T2Space X] [LocallyCompactSpace X]
    {U : Set X} (hUopen : IsOpen U) (H : C(unitInterval × X, X))
    (hU : ∀ s x, x ∈ U ↔ H (s, x) ∈ U) (hp : IsProperMap H) :
    IsProperMap (capFamily H hU) := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hUopen).locallyCompactSpace
  let J : unitInterval × (X × unitInterval) → X × unitInterval :=
    fun z => (H (z.1, z.2.1), z.2.2)
  have hJ : IsProperMap J := (hp.prodMap isProperMap_id).comp
    (Homeomorph.prodAssoc unitInterval X unitInterval).symm.isProperMap
  let i : unitInterval × CappedCylinder U → unitInterval × (X × unitInterval) :=
    Prod.map id Subtype.val
  have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(capFamily H hU).continuous, ?_⟩
  intro K hK
  apply hi.isCompact_iff.mpr
  have he : i '' ((capFamily H hU) ⁻¹' K) =
      J ⁻¹' ((Subtype.val : CappedCylinder U → X × unitInterval) '' K) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨capFamily H hU w, hw, rfl⟩
    · rintro ⟨w, hw, he⟩
      have hz : z.2 ∈ CappedCylinder U := by
        have hv : J z ∈ CappedCylinder U := he ▸ w.property
        exact hv.elim Or.inl (fun h => Or.inr ((hU z.1 z.2.1).mpr h))
      refine ⟨(z.1, ⟨z.2, hz⟩), ?_, rfl⟩
      have hw' : capFamily H hU (z.1, ⟨z.2, hz⟩) = w := Subtype.ext he.symm
      change capFamily H hU (z.1, ⟨z.2, hz⟩) ∈ K
      rw [hw']
      exact hw
  rw [he]
  exact hJ.isCompact_preimage (hK.image continuous_subtype_val)

/-- A homeomorphism of known cap pairs gives a homeomorphism of their
literal capped spaces. This is used for affine Euclidean normalization only. -/
def capCongr {U : Set X} {V : Set Y} (e : X ≃ₜ Y)
    (he : ∀ x, x ∈ U ↔ e x ∈ V) : CappedCylinder U ≃ₜ CappedCylinder V where
  toFun := capLift ⟨e, e.continuous⟩ he
  invFun := capLift ⟨e.symm, e.symm.continuous⟩ (fun y => by simpa using (he (e.symm y)).symm)
  left_inv z := Subtype.ext (Prod.ext (e.symm_apply_apply z.val.1) rfl)
  right_inv z := Subtype.ext (Prod.ext (e.apply_symm_apply z.val.1) rfl)
  continuous_toFun := (capLift ⟨e, e.continuous⟩ he).continuous
  continuous_invFun := (capLift ⟨e.symm, e.symm.continuous⟩ _).continuous

end Poincare4D.ProperCobordism
