import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Topology Function

namespace CompactIsotopyImage

variable {T E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual total family over an open Euclidean source is an open embedding.
This derives the subtype-source form from parametric invariance of domain. -/
theorem isOpenEmbedding_pair (U : TopologicalSpace.Opens E) (f : C(T × U, E))
    (hinj : ∀ t, Injective (fun x : U => f (t, x))) :
    IsOpenEmbedding (fun p : T × U => (p.1, f p)) := by
  classical
  let W : Set (T × E) := Prod.snd ⁻¹' (U : Set E)
  have hW : IsOpen W := U.isOpen.preimage continuous_snd
  let e : T × U ≃ₜ W :=
    { toFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun p => (p.val.1, ⟨p.val.2, p.property⟩)
      left_inv := by rintro ⟨t, x⟩; rfl
      right_inv := by rintro ⟨⟨t, x⟩, hx⟩; rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let g : T × E → T × E := fun p =>
    (p.1, if hx : p.2 ∈ U then f (p.1, ⟨p.2, hx⟩) else 0)
  have hg : ContinuousOn g W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : W.domRestrict g = fun p : W => (p.val.1, f (e.symm p)) := by
      funext p
      have hp : p.val.2 ∈ U := p.property
      change (p.val.1, if hx : p.val.2 ∈ U then f (p.val.1, ⟨p.val.2, hx⟩) else 0) =
        (p.val.1, f (p.val.1, ⟨p.val.2, p.property⟩))
      rw [dite_eq_left hp]
    rw [heq]
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (f.continuous.comp e.symm.continuous)
  have hgopen := PunctureSmoothing.Microbundle.isOpenEmbedding_restrict_of_fiberwise_injective
    hW hg (fun _ _ => rfl) (by
      intro t x hx y hy hxy
      have hxU : x ∈ U := hx
      have hyU : y ∈ U := hy
      have heq : f (t, ⟨x, hx⟩) = f (t, ⟨y, hy⟩) := by
        change (if h : x ∈ U then f (t, ⟨x, h⟩) else 0) =
          (if h : y ∈ U then f (t, ⟨y, h⟩) else 0) at hxy
        simpa only [dite_eq_left hxU, dite_eq_left hyU] using hxy
      exact congrArg Subtype.val (hinj t heq))
  simpa [Function.comp_def, Set.domRestrict, g, e] using hgopen.comp e.isOpenEmbedding

/-- For any ambient point, the set of parameters where it is in the actual
image is open. No range-equality hypothesis is needed. -/
theorem isOpen_mem_range (U : TopologicalSpace.Opens E) (f : C(T × U, E))
    (hinj : ∀ t, Injective (fun x : U => f (t, x))) (y : E) :
    IsOpen {t | y ∈ range (fun x : U => f (t, x))} := by
  have hopen := (isOpenEmbedding_pair U f hinj).isOpen_range
  have heq : {t | y ∈ range (fun x : U => f (t, x))} =
      (fun t : T => (t, y)) ⁻¹' range (fun p : T × U => (p.1, f p)) := by
    ext t
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(t, x), Prod.ext rfl hx⟩
    · rintro ⟨⟨t', x⟩, h⟩
      have ht : t' = t := congrArg Prod.fst h
      subst t'
      exact ⟨x, congrArg Prod.snd h⟩
  rw [heq]
  exact hopen.preimage (continuous_id.prodMk continuous_const)

/-- Compact support of a continuous injective family makes image membership
clopen in the parameter, even when that parameter is not compact or Hausdorff. -/
theorem isClopen_mem_range (U : TopologicalSpace.Opens E) (f : C(T × U, E))
    (hinj : ∀ t, Injective (fun x : U => f (t, x)))
    (t₀ : T) (K : Set U) (hK : IsCompact K)
    (hfixed : ∀ t x, x ∉ K → f (t, x) = f (t₀, x)) (y : E) :
    IsClopen {t | y ∈ range (fun x : U => f (t, x))} := by
  classical
  refine ⟨?_, isOpen_mem_range U f hinj y⟩
  by_cases hout : ∃ x : U, x ∉ K ∧ f (t₀, x) = y
  · obtain ⟨x, hxK, hxy⟩ := hout
    have heq : {t | y ∈ range (fun x : U => f (t, x))} = univ := by
      apply eq_univ_of_forall
      intro t
      exact ⟨x, (hfixed t x hxK).trans hxy⟩
    rw [heq]
    exact isClosed_univ
  · let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Set (T × K) := {p | f (p.1, p.2.val) = y}
    have hcont : Continuous (fun p : T × K => f (p.1, p.2.val)) :=
      f.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hA : IsClosed A := isClosed_singleton.preimage hcont
    have heq : {t | y ∈ range (fun x : U => f (t, x))} = Prod.fst '' A := by
      ext t
      constructor
      · rintro ⟨x, hxy⟩
        have hxK : x ∈ K := by
          by_contra hx
          exact hout ⟨x, hx, (hfixed t x hx).symm.trans hxy⟩
        exact ⟨(t, ⟨x, hxK⟩), hxy, rfl⟩
      · rintro ⟨⟨t', x⟩, hxy, ht⟩
        change t' = t at ht
        subst t'
        exact ⟨x.val, hxy⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace A hA

/-- A compactly supported injective continuous Euclidean family over a
preconnected parameter has exactly the same actual image at every parameter. -/
theorem range_eq_of_compactly_supported [PreconnectedSpace T]
    (U : TopologicalSpace.Opens E) (f : C(T × U, E))
    (hinj : ∀ t, Injective (fun x : U => f (t, x)))
    (t₀ : T) (K : Set U) (hK : IsCompact K)
    (hfixed : ∀ t x, x ∉ K → f (t, x) = f (t₀, x)) (t : T) :
    range (fun x : U => f (t, x)) = range (fun x : U => f (t₀, x)) := by
  ext y
  have hc := isClopen_mem_range U f hinj t₀ K hK hfixed y
  rcases isClopen_iff.mp hc with hempty | hall
  · change t ∈ {t | y ∈ range (fun x : U => f (t, x))} ↔
      t₀ ∈ {t | y ∈ range (fun x : U => f (t, x))}
    rw [hempty]
    exact Iff.rfl
  · change t ∈ {t | y ∈ range (fun x : U => f (t, x))} ↔
      t₀ ∈ {t | y ∈ range (fun x : U => f (t, x))}
    rw [hall]
    exact Iff.rfl

/-- The compactly supported Euclidean isotopy range theorem in the literal
unit-interval form needed by the finite compact-deformation consumer. -/
theorem range_eq_zero_of_compactly_supported
    (U : TopologicalSpace.Opens E) (f : C(unitInterval × U, E))
    (hinj : ∀ t, Injective (fun x : U => f (t, x)))
    (K : Set U) (hK : IsCompact K)
    (hfixed : ∀ t x, x ∉ K → f (t, x) = f (0, x)) (t : unitInterval) :
    range (fun x : U => f (t, x)) = range (fun x : U => f (0, x)) :=
  range_eq_of_compactly_supported U f hinj 0 K hK hfixed t

end CompactIsotopyImage
