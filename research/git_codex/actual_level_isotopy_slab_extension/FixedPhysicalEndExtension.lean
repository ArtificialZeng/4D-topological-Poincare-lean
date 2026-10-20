import ChangedOriginalAttachment

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment RegularLevelTransport ProperCobordism NativeComparisonTransport
open CountableMorseSupplier ActualIsolatedCriticalValueGap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  {C : ProductCollar g a b hab} (E : CollarAttachment g a b hab C)
  (I : CompactLevelIsotopy (level g b)) (Q : Set X)

/-- Pointwise fixing of the actual upper trace extends to pointwise fixing of
the ENTIRE original sublevel trace, using the real product trace formula. -/
theorem sublevelExtension_fixed_trace
    (hQ : ∀q,(C.homeo q).val∈Q↔q.1.val∈Q)
    (hI : ∀τ x,x.val∈Q→I.maps τ x=x)
    (z : SublevelSpace g b) (hz : z.val∈Q) : sublevelExtension E I z=z := by
  obtain ⟨w,rfl⟩ := E.homeo.surjective z
  obtain ⟨r,rfl⟩ := Quot.exists_rep w
  cases r with
  | inl q=>
    change (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val∈Q at hz
    rw [E.collar_value] at hz
    have hbase := (hQ q).mp hz
    have href : (upperReference C q.1).val∈Q :=
      (hQ (q.1,⟨b,hab,le_rfl⟩)).mpr hbase
    have hq : collarIsotopyHomeomorph C I q=q := by
      apply Prod.ext
      · change (upperReference C).symm (I.maps (collarTime q.2.val) (upperReference C q.1))=q.1
        rw [hI _ _ href,Homeomorph.symm_apply_apply]
      · rfl
    change sublevelExtension E I (E.homeo (adjunctionCell (face g a b hab) (attaching g a) q))=_
    rw [sublevelExtension_source,collarSourceHomeomorph_collar,hq]
    rfl
  | inr x=>exact sublevelExtension_lower E I x

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)

/-- The genuine physical-end fixed isotopy supplies a same-original-data
extension which fixes BOTH whole physical ends pointwise in BOTH directions.
No sublevel extension or collar/product is a premise. -/
theorem exists_original_morse_sublevel_extension_fixing_ends
    (f₀ : P→ℝ) (f₁ : U→ℝ) (D : OriginalMorseData U g f₀ f₁)
    (hlt : a<b)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (I : CompactLevelIsotopy (level g b))
    (hIB : ∀τ x,x.val∈range (bottom (U:Set P))→I.maps τ x=x)
    (hIT : ∀τ x,x.val∈range (top (U:Set P))→I.maps τ x=x) :
    ∃E : NativeSublevelIsotopyExtension U g a b I,
      (∀z,z.val∈range (bottom (U:Set P))→E.homeo z=z) ∧
      (∀z,z.val∈range (top (U:Set P))→E.homeo z=z) ∧
      (∀z,z.val∈range (bottom (U:Set P))→E.homeo.symm z=z) ∧
      (∀z,z.val∈range (top (U:Set P))→E.homeo.symm z=z) := by
  obtain ⟨C⟩ := exists_actual_regular_collar_attachment U g a b f₀ f₁ D.smooth D.sublevels
    (congrFun (original_bottom_restriction_eq D)) (congrFun (original_top_restriction_eq D))
    hlt hreg hBreg hTreg
  let E : NativeSublevelIsotopyExtension U g a b I := {
    toSublevelIsotopyExtension := sublevelExtensionData C.realization I hlt
    bottom_iff := sublevelExtension_trace_iff C.realization I _ C.bottom_collar
      (fun τ x=>I.preserves_set_of_fixed {x |x.val∈range (bottom (U:Set P))} hIB τ x)
    top_iff := sublevelExtension_trace_iff C.realization I _ C.top_collar
      (fun τ x=>I.preserves_set_of_fixed {x |x.val∈range (top (U:Set P))} hIT τ x) }
  have hB : ∀z,z.val∈range (bottom (U:Set P))→E.homeo z=z :=
    sublevelExtension_fixed_trace C.realization I _ C.bottom_collar hIB
  have hT : ∀z,z.val∈range (top (U:Set P))→E.homeo z=z :=
    sublevelExtension_fixed_trace C.realization I _ C.top_collar hIT
  refine ⟨E,hB,hT,?_,?_⟩
  · intro z hz
    apply E.homeo.injective
    rw [Homeomorph.apply_symm_apply,hB z hz]
  · intro z hz
    apply E.homeo.injective
    rw [Homeomorph.apply_symm_apply,hT z hz]

end Poincare4D.ActualLevelIsotopySlabExtension
