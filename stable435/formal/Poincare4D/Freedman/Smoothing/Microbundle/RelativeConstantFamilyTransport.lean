import Poincare4D.Freedman.Smoothing.Microbundle.SupportedConstantFamilyRaise
import Poincare4D.Freedman.Smoothing.Microbundle.InitialFaceTransport
import Mathlib.Topology.UrysohnsLemma

/-! Actual two-stage relative transport. Absolute interval transport is already
proved; a distinguished prescribed stage and a complementary absolute stage
therefore suffice. Both cutoffs and every composite source are constructed. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T₀ T : Type*}
  [TopologicalSpace A] [TopologicalSpace T₀] [TopologicalSpace T]

section Topological

variable [TopologicalSpace E] [Zero E]

private theorem exists_complementary_raise_functions [NormalSpace A]
    (C : Set A) (hC : IsClosed C) (V : Opens A) (hCV : C ⊆ V) :
    ∃ (U : Set A) (l₀ l₁ : C(A, unitInterval)), IsOpen U ∧ C ⊆ U ∧ U ⊆ V ∧
      tsupport (fun a ↦ (l₀ a : ℝ)) ⊆ V ∧
      (∀ a ∈ U, l₀ a = 1 ∧ l₁ a = 0) ∧ ∀ a, max (l₀ a) (l₁ a) = 1 := by
  obtain ⟨W₁, hW₁, hCW₁, hW₁V⟩ := normal_exists_closure_subset hC V.isOpen hCV
  obtain ⟨W₂, hW₂, hW₁W₂, hW₂V⟩ :=
    normal_exists_closure_subset isClosed_closure V.isOpen hW₁V
  obtain ⟨W₀, hW₀, hCW₀, hW₀W₁⟩ := normal_exists_closure_subset hC hW₁ hCW₁
  obtain ⟨f₀, hf₀z, hf₀o, hf₀⟩ := exists_continuous_zero_one_of_isClosed
    hW₂.isClosed_compl isClosed_closure
    (disjoint_left.mpr (fun a ha hb ↦ ha (hW₁W₂ hb)))
  obtain ⟨f₁, hf₁z, hf₁o, hf₁⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure hW₁.isClosed_compl
    (disjoint_left.mpr (fun a ha hb ↦ hb (hW₀W₁ ha)))
  let l₀ : C(A, unitInterval) := ⟨fun a ↦ ⟨f₀ a, hf₀ a⟩, f₀.continuous.subtype_mk _⟩
  let l₁ : C(A, unitInterval) := ⟨fun a ↦ ⟨f₁ a, hf₁ a⟩, f₁.continuous.subtype_mk _⟩
  have hW₀V : W₀ ⊆ V := (subset_closure.trans hW₀W₁).trans
    (subset_closure.trans hW₁V)
  refine ⟨W₀, l₀, l₁, hW₀, hCW₀, hW₀V, ?_, ?_, ?_⟩
  · apply (closure_mono (show Function.support (fun a ↦ (l₀ a : ℝ)) ⊆ W₂ from ?_)).trans hW₂V
    intro a ha
    by_contra hn
    exact ha (hf₀z hn)
  · intro a ha
    exact ⟨Subtype.ext (hf₀o (subset_closure (hW₀W₁ (subset_closure ha)))),
      Subtype.ext (hf₁z (subset_closure ha))⟩
  · intro a
    by_cases ha : a ∈ W₁
    · have ho : l₀ a = 1 := Subtype.ext (hf₀o (subset_closure ha))
      rw [ho]
      exact max_eq_left (unitInterval.le_one _)
    · have ho : l₁ a = 1 := Subtype.ext (hf₁o ha)
      rw [ho]
      exact max_eq_right (unitInterval.le_one _)

private theorem local_raise_eq_one
    (η : Microbundle E (A × unitInterval) T) (lam : C(A, unitInterval))
    (V : Opens A) (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V)))
    (p : PullbackTotal η (intervalNeighbourhoodInclusion V))
    (hp : p ∈ (e.intervalRaiseLift (lam.comp ⟨Subtype.val, continuous_subtype_val⟩)).source)
    (hone : lam p.val.1.1.val = 1) :
    p ∈ (e.intervalRaiseLift (ContinuousMap.const V 1)).source ∧
      (e.intervalRaiseLift (lam.comp ⟨Subtype.val, continuous_subtype_val⟩)).toFun p =
        (e.intervalRaiseLift (ContinuousMap.const V 1)).toFun p := by
  have hb := e.symm.projection_eq p hp.1
  change (e.chart.symm p).val.1 = p.val.1 at hb
  have hk : constantFamilyRaise ξ (lam.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (e.chart.symm p) =
      constantFamilyRaise ξ (ContinuousMap.const V 1) (e.chart.symm p) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change max (e.chart.symm p).val.1.2 (lam (e.chart.symm p).val.1.1.val) =
          max (e.chart.symm p).val.1.2 1
        rw [hb, hone]
    · rfl
  refine ⟨⟨hp.1, ?_⟩, congrArg e.chart hk⟩
  change constantFamilyRaise ξ (ContinuousMap.const V 1) (e.chart.symm p) ∈ e.chart.source
  rw [← hk]
  exact hp.2

end Topological

section Euclidean

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_absolute_constant_family_equiv [T2Space A] [ParacompactSpace A]
    (η : Microbundle E (A × unitInterval) T) :
    Nonempty (GermEquiv
      (pullback (pullback η
        (⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩ : C(A, A × unitInterval)))
        (ContinuousMap.fst : C(A × unitInterval, A))) η) := by
  let i₀ : C(A, A × unitInterval) :=
    ⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩
  obtain ⟨g, _⟩ := exists_initialFace_transport η (ContinuousMap.id (A × unitInterval))
  let c := pullbackCompositionGermEquiv η i₀ (ContinuousMap.fst : C(A × unitInterval, A))
  exact ⟨c.trans (g.trans (pullbackIdentityGermEquiv η))⟩

/-- A prescribed constant-family equivalence is retained, after normalization
at time one, on an actually produced neighbourhood of C for the whole interval.
The other stage uses proved absolute transport and is identity there. No
spatially relative lift or support-separation data is supplied as an input. -/
theorem exists_relative_fixedOne_transport [T2Space A] [ParacompactSpace A]
    (η : Microbundle E (A × unitInterval) T)
    (C : Set A) (hC : IsClosed C) (V : Opens A) (hCV : C ⊆ V)
    (ξ : Microbundle E V T₀)
    (e : GermEquiv (pullback ξ (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V))) :
    ∃ R : BundleMapRepresentative η η (intervalRetraction A),
      (∀ z ∈ R.source, (η.projection z).2 = 1 → R.toFun z = z) ∧
      ∃ U : Set A, IsOpen U ∧ C ⊆ U ∧ ∃ hUV : U ⊆ V,
        ∀ z ∈ R.source, ∀ hz : (η.projection z).1 ∈ U,
          localFamilyPoint η V z (hUV hz) ∈
            (e.intervalRaiseLift (ContinuousMap.const V 1)).source ∧
          R.toFun z = ((e.intervalRaiseLift (ContinuousMap.const V 1)).toFun
            (localFamilyPoint η V z (hUV hz))).val.2 := by
  classical
  obtain ⟨U, l₀, l₁, hU, hCU, hUV, hsupp, hnear, hmax⟩ :=
    exists_complementary_raise_functions C hC V hCV
  obtain ⟨L, hLfix, hL⟩ := exists_supported_constantFamily_raise η l₀ V hsupp ξ e
  obtain ⟨eabs⟩ := exists_absolute_constant_family_equiv η
  let Q := (eabs.intervalRaiseLift l₁).comp L
  have hb (p : A × unitInterval) :
      (intervalRaise l₁).comp (intervalRaise l₀) p = intervalRetraction A p := by
    apply Prod.ext
    · rfl
    · change max (max p.2 (l₀ p.1)) (l₁ p.1) = 1
      rw [max_assoc, hmax]
      exact max_eq_right (unitInterval.le_one _)
  let R : BundleMapRepresentative η η (intervalRetraction A) :=
    { source := Q.source
      open_source := Q.open_source
      section_mem_source := Q.section_mem_source
      toFun := Q.toFun
      continuousOn_toFun := Q.continuousOn_toFun
      map_section := fun p ↦ (Q.map_section p).trans (congrArg η.sectionMap (hb p))
      projection_eq := fun z hz ↦ (Q.projection_eq z hz).trans (hb (η.projection z))
      fibre_injective := Q.fibre_injective }
  refine ⟨R, ?_, U, hU, hCU, hUV, ?_⟩
  · intro z hz ht
    have hlf : L.toFun z = z := hLfix z hz.1 (by rw [ht]; exact unitInterval.le_one _)
    change (eabs.intervalRaiseLift l₁).toFun (L.toFun z) = z
    rw [hlf]
    exact eabs.intervalRaiseLift_eq_self l₁ (hlf ▸ hz.2)
      (by rw [ht]; exact unitInterval.le_one _)
  · intro z hz hUz
    have hzero : l₁ (η.projection (L.toFun z)).1 = 0 := by
      rw [L.projection_eq z hz.1]
      exact (hnear _ hUz).2
    have habs : (eabs.intervalRaiseLift l₁).toFun (L.toFun z) = L.toFun z :=
      eabs.intervalRaiseLift_eq_self l₁ hz.2 (by rw [hzero]; exact unitInterval.nonneg _)
    have hK : (η.projection z).1 ∈ tsupport (fun a ↦ (l₀ a : ℝ)) := by
      apply subset_closure
      change (l₀ (η.projection z).1 : ℝ) ≠ 0
      rw [(hnear _ hUz).1]
      exact one_ne_zero
    obtain ⟨hloc, hval⟩ := hL z hz.1 hK
    obtain ⟨hone, heq⟩ := local_raise_eq_one η l₀ V ξ e
      (localFamilyPoint η V z (hUV hUz)) hloc (hnear _ hUz).1
    exact ⟨hone, habs.trans (hval.trans (congrArg (fun p ↦ p.val.2) heq))⟩

end Euclidean
end PunctureSmoothing.Microbundle
