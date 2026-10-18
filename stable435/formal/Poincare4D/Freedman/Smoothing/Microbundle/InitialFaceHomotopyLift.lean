import Poincare4D.Freedman.Smoothing.Microbundle.InitialFaceTransport

/-! Actual map-homotopy lifting, preserving a representative on a genuine open
neighbourhood of its entire initial section. This is not the full relative-X
version of Lees' Theorem A. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology
open scoped ContinuousMap

section Topological

variable {E A T : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace T]

/-- The actual inclusion of a representative total space in its constant-in-time
pullback, at time zero. It uses the original projection, not a chosen chart. -/
def initialTotalMap (ξ : Microbundle E A T) :
    C(T, PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A))) :=
  ⟨fun x ↦ ⟨((ξ.projection x, 0), x), rfl⟩,
    ((ξ.projection.continuous.prodMk continuous_const).prodMk continuous_id).subtype_mk _⟩

end Topological

variable {E A B T T' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace T']

/-- Lift a genuine base-map homotopy from a given microbundle-map representative.
The actual lifted representative fixes its entire initial map germ on an open
neighbourhood U containing the whole section. No lift, endpoint-compatible germ
equivalence, or common representative neighbourhood is an input. -/
theorem exists_initialFace_homotopyLift [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E A T) (η : Microbundle E B T')
    (H : C(A × unitInterval, B)) (f₀ : C(A, B))
    (h₀ : ∀ a, H (a, 0) = f₀ a) (F₀ : BundleMapRepresentative ξ η f₀) :
    ∃ F : BundleMapRepresentative
        (pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η H,
      (∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2) ∧
      ∃ U : Set T, IsOpen U ∧ (∀ a, ξ.sectionMap a ∈ U) ∧ U ⊆ F₀.source ∧
        ∀ x ∈ U, initialTotalMap ξ x ∈ F.source ∧
          F.toFun (initialTotalMap ξ x) = F₀.toFun x := by
  let pr : C(A × unitInterval, A) := ContinuousMap.fst
  let Δ := pullback ξ pr
  let Ξ := pullback η H
  obtain ⟨e, he⟩ := exists_initialFace_transport η H
  let F₀I : BundleMapRepresentative Δ (pullback η (initialFamily H))
      (ContinuousMap.id (A × unitInterval)) :=
    F₀.pullback pr (initialFamily H) (fun p ↦ (h₀ p.1).symm)
  let R : BundleMapRepresentative Δ Ξ (ContinuousMap.id (A × unitInterval)) :=
    e.toBundleMapRepresentative.comp F₀I
  let F : BundleMapRepresentative Δ η H :=
    { source := R.source
      open_source := R.open_source
      section_mem_source := R.section_mem_source
      toFun := fun z ↦ (R.toFun z).val.2
      continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn.comp
        R.continuousOn_toFun (fun _ _ ↦ mem_univ _)
      map_section := fun p ↦
        congrArg (fun z : PullbackTotal η H ↦ z.val.2) (R.map_section p)
      projection_eq := fun z hz ↦ (R.toFun z).property.symm.trans
        (congrArg H (R.projection_eq z hz))
      fibre_injective := fun p ↦ by
        intro z hz w hw heq
        apply R.fibre_injective p hz hw
        apply Subtype.ext
        apply Prod.ext
        · exact (R.projection_eq z hz.1).trans
            ((show z.val.1 = p from hz.2).trans
              ((show w.val.1 = p from hw.2).symm.trans (R.projection_eq w hw.1).symm))
        · exact heq }
  have hface : ∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2 := by
    intro z hz ht
    have hz₀ : z.val.2 ∈ F₀.source := hz.1
    have htz : (F₀I.toFun z).val.1.2 = 0 :=
      (congrArg Prod.snd (F₀I.projection_eq z hz.1)).trans ht
    exact (he (F₀I.toFun z) hz.2 htz).trans
      (congrArg Prod.snd (F₀.pullback_apply pr (initialFamily H)
        (fun p ↦ (h₀ p.1).symm) z hz₀))
  let U : Set T := F₀.source ∩ initialTotalMap ξ ⁻¹' F.source
  have hU : IsOpen U := F₀.open_source.inter (F.open_source.preimage (initialTotalMap ξ).continuous)
  have hsU (a : A) : ξ.sectionMap a ∈ U := by
    have hi : initialTotalMap ξ (ξ.sectionMap a) = Δ.sectionMap (a, 0) := by
      apply Subtype.ext
      change ((ξ.projection (ξ.sectionMap a), (0 : unitInterval)), ξ.sectionMap a) =
        ((a, 0), ξ.sectionMap a)
      rw [ξ.projection_section]
    refine ⟨F₀.section_mem_source a, ?_⟩
    change initialTotalMap ξ (ξ.sectionMap a) ∈ F.source
    rw [hi]
    exact F.section_mem_source (a, 0)
  refine ⟨F, hface, U, hU, hsU, inter_subset_left, ?_⟩
  intro x hx
  exact ⟨hx.2, hface (initialTotalMap ξ x) hx.2 rfl⟩

end PunctureSmoothing.Microbundle
