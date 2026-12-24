import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Finite closed-cover pasting of actual bundle-map representatives. The
domains are genuine open section neighborhoods. Compatibility is required only
as an open germ on each closed overlap, and every input source is retained. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace PunctureSmoothing.Microbundle.HornSpatial

variable {E A Q T T' ι : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace Q] [TopologicalSpace T]
  [TopologicalSpace T'] [Finite ι]

/-- A finite closed cover and genuine pairwise germ agreement suffice to
produce one actual representative, agreeing in both source and value with
every supplied representative. No global base map or glued map is assumed. -/
theorem glue_finite_closed_representatives (ξ : Microbundle E A T)
    (η : Microbundle E Q T') (C : ι → Set A)
    (hC : ∀ j, IsClosed (C j)) (hcover : ⋃ j, C j = univ)
    (f : ∀ j, C(C j,Q))
    (R : ∀ j, BundleMapRepresentative
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C j,A))) η (f j))
    (O : ι → ι → Set T) (hO : ∀ j k, IsOpen (O j k))
    (hsO : ∀ j k a, a ∈ C j → a ∈ C k → ξ.sectionMap a ∈ O j k)
    (hcompat : ∀ j k x (hj : ξ.projection x ∈ C j) (hk : ξ.projection x ∈ C k),
      x ∈ O j k →
      (R j).toFun (closedRestrictionPoint ξ (C j) x hj) =
        (R k).toFun (closedRestrictionPoint ξ (C k) x hk)) :
    ∃ (g : C(A,Q)) (S : BundleMapRepresentative ξ η g),
      ∀ j x, x ∈ S.source → ∀ hj : ξ.projection x ∈ C j,
        closedRestrictionPoint ξ (C j) x hj ∈ (R j).source ∧
        S.toFun x = (R j).toFun (closedRestrictionPoint ξ (C j) x hj) := by
  classical
  have hbase (j k : ι) (a : A) (hj : a ∈ C j) (hk : a ∈ C k) :
      f j ⟨a,hj⟩ = f k ⟨a,hk⟩ := by
    have he := hcompat j k (ξ.sectionMap a)
      (by rw [ξ.projection_section];exact hj)
      (by rw [ξ.projection_section];exact hk) (hsO j k a hj hk)
    rw [closedRestrictionPoint_section,closedRestrictionPoint_section,
      (R j).map_section,(R k).map_section] at he
    simpa only [η.projection_section] using congrArg η.projection he
  let b : ∀ j, C j → Q := fun j => f j
  let g : A → Q := Set.liftCover C b hbase hcover
  have hgval (j : ι) (a : A) (ha : a ∈ C j) : g a = f j ⟨a,ha⟩ :=
    Set.liftCover_of_mem (S := C) (f := b) (hf := hbase) (hS := hcover) ha
  have hgc : Continuous g := (locallyFinite_of_finite C).continuous hcover hC (fun j => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f j).continuous.congr (fun a => (hgval j a.val a.property).symm))
  let gC : C(A,Q) := ⟨g,hgc⟩
  let S (j : ι) := retargetRepresentativeBase (R j)
    (gC.comp ⟨Subtype.val,continuous_subtype_val⟩)
    (fun a => (hgval j a.val a.property).symm)
  choose V F hV hsV hF hsF hval hproj hinj using
    fun j => exists_closed_restriction_values ξ η gC (C j) (S j)
  have heq : ∀ j k x, ξ.projection x ∈ C j → ξ.projection x ∈ C k →
      x ∈ V j → x ∈ V k → x ∈ O j k → F j x = F k x := by
    intro j k x hj hk hvj hvk hOjk
    exact (hval j x hj hvj).2.trans
      ((hcompat j k x hj hk hOjk).trans (hval k x hk hvk).2.symm)
  obtain ⟨G,hG⟩ := BundleMapRepresentative.exists_pasting ξ η gC C hC
    (locallyFinite_of_finite C) hcover V hV hsV O hO hsO F hF hsF hproj hinj heq
  obtain ⟨J,hJ,hsJ,hJV,_⟩ := MicrobundleHomotopy.exists_common_section_neighborhood
    ξ.projection ξ.sectionMap ξ.projection.continuous ξ.projection_section C hC
    (locallyFinite_of_finite C) V hV hsV (fun _ _ => univ)
    (fun _ _ => isOpen_univ) (fun _ _ _ _ _ => mem_univ _)
  let G' := G.restrict (G.source ∩ J) (G.open_source.inter hJ) inter_subset_left
    (fun a => ⟨G.section_mem_source a,hsJ a⟩)
  refine ⟨gC,G',?_⟩
  intro j x hx hj
  obtain ⟨hmem,hvalue⟩ := hval j x hj (hJV j x hx.2 hj)
  exact ⟨hmem,(hG j x hx.1 hj).trans hvalue⟩

end PunctureSmoothing.Microbundle.HornSpatial

#print axioms PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
