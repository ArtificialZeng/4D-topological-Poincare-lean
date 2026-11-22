import H2FReadoutsR3
import H2FHuntB3R3
import H2FHuntLabelsR3
import H2R5SanityR21

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open B2S

/-- This is the actual omitted slot from the hunt's test labels. -/
private theorem hunt_slot4_inherits :
    InheritsSpec5R3 HuntR3.degenerateDiagram106Labels 4 := by
  refine ⟨by decide,?_⟩
  rintro ⟨j,hj⟩
  fin_cases j <;> norm_num [HuntR3.degenerateDiagram106Labels] at hj

theorem not_old_degenerateLabels_admissible_R3 :
    ¬ LabelsAdmissible HuntR3.degenerateDiagram106Labels := by
  intro h
  exact (h 0 4 hunt_slot4_inherits).1 (HuntR3.degenerate_labels_inherited_empty 0 4).1

section Tests
open H2R5.Sanity
open TriadContractR5.Cylinder (P)

/-- A synthetic parser fixture only. It supplies no printed label data. -/
private def testLabels : Diagram106Labels :=
  { HuntR3.degenerateDiagram106Labels with
    inheritedSourceBar := fun _ _ => [()]
    inheritedTargetBar := fun _ _ => [()] }

private theorem testLabels_admissible : LabelsAdmissible testLabels := by
  intro i s hs
  simp [testLabels]

theorem labels_admissible_nonempty_R3 : ∃ labels : Diagram106Labels, LabelsAdmissible labels :=
  ⟨testLabels,testLabels_admissible⟩

private def testFootprint : Set (W (⊤ : Opens P)) :=
  collar.map '' (slabCarved.base ×ˢ {⟨0, by norm_num⟩})

private theorem testFootprint_nonempty : testFootprint.Nonempty := by
  let p : P := productChunk.triad.resident
  refine ⟨collar.map (Sum.inl p, ⟨0, by norm_num⟩), ?_⟩
  exact ⟨(Sum.inl p, ⟨0, by norm_num⟩), ⟨⟨p,rfl⟩,rfl⟩, rfl⟩

/-- NON-VACUOUS at index zero. Read the exact new E2 footprint clause on
the actual carved quarter slab in the accepted compact collar model. -/
theorem e2_footprint0_carved_model_R3 :
    ∃ (labels : Diagram106Labels) (region : List labels.Vertex → Set (W (⊤ : Opens P))),
      LabelsAdmissible labels ∧
      E2FootprintAtR3 collar labels region 0 (fun _ => slabTriad) (fun _ => slabCarved) ∧
      (region (labels.footprintBar 0 0)).Nonempty := by
  refine ⟨testLabels,fun _ => testFootprint,testLabels_admissible,?_,testFootprint_nonempty⟩
  exact fun _ => ⟨rfl,fun _ => testFootprint_nonempty⟩

end Tests

section Actual
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

theorem not_old_gapped_windows_consecutive_R3 (gap : w.finish 0 < w.first 1) :
    ¬ H6ConsecutiveWindows w :=
  fun adj => (ne_of_lt gap) (adj 0)

theorem not_old_degenerate_frame_R3 :
    ¬ H2LeavesAtR3 L S push HuntR3.degenerateDiagram106Labels := by
  rintro ⟨_,h,_⟩
  exact not_old_degenerateLabels_admissible_R3 h.labelsAdmissible

/-- Unlike R2, erasing a labelled slab at zero fails the actual R3 check. -/
theorem not_old_erase_labelled_slab0_R3 (D : LegacySlabsR3 S labels) (s : Fin 6)
    (hs : labels.footprintBar 0 s ≠ []) (hempty : (D.slabs 0 s).carrier = ∅) :
    ¬ E2IncidenceR3 D := by
  intro h
  obtain ⟨x,hx⟩ := (h.2.2.1 0 s).2 hs
  have hm : x ∈ D.footprint 0 s := by
    unfold LegacySlabsR3.footprint
    rw [(h.2.2.1 0 s).1]
    exact hx
  rw [LegacySlabsR3.footprint] at hm
  obtain ⟨a,ha,rfl⟩ := hm
  have hb : S.collar.map (a.1,(D.carved 0 s).lo) ∈ (D.slabs 0 s).carrier := by
    rw [(D.carved 0 s).carrier_eq]
    exact ⟨(a.1,(D.carved 0 s).lo),⟨ha.1,⟨le_rfl,(D.carved 0 s).lo_lt.le⟩⟩,rfl⟩
  exact (show (D.slabs 0 s).carrier.Nonempty from ⟨_,hb⟩).ne_empty hempty

private theorem two_centres_injective (C : CanonicalPresentationR5 U) :
    Injective (fun j => C.final (C.twoCenter j)) := by
  intro j k h
  have h' := C.final_embedding.injective h
  unfold CanonicalPresentationR5.twoCenter at h'
  exact congrArg Prod.fst (C.triad.filtration.twoLayer.cells_embedding.injective
    (C.triad.filtration.threeLayer.inclusion_embedding.injective h'))

private theorem three_centres_injective (C : CanonicalPresentationR5 U) :
    Injective (fun j => C.final (C.threeCenter j)) := by
  intro j k h
  have h' := C.final_embedding.injective h
  unfold CanonicalPresentationR5.threeCenter at h'
  exact congrArg Prod.fst (C.triad.filtration.threeLayer.cells_embedding.injective h')

/-- The exact negative result at an intersecting pair of matched traces,
using the reproduced R2 bound and injectivity of the marked centres. -/
theorem not_old_b3_R2_at_intersecting_traces {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} (M : MorsePresentationR2 S)
    {p r q : Crit S} (hp : Index S p = 2) (hq : Index S q = 3)
    (hpr : S.f p < S.f r) (hrq : S.f r < S.f q)
    (j : Fin M.core.canonical.triad.filtration.two)
    (k : Fin M.core.canonical.triad.filtration.three)
    (hj : M.core.canonical.final (M.core.canonical.twoCenter j) = p.val)
    (hk : M.core.canonical.final (M.core.canonical.threeCenter k) = q.val)
    (meet : (M.core.canonical.twoTrace j ∩ M.core.canonical.threeTrace k).Nonempty) :
    ¬ (B3aTargetR2 M ∧ B3bTargetR2 M) := by
  rintro ⟨ha,hb⟩
  obtain ⟨j',k',hj',hk',hd⟩ := HuntR3.b3a_b3b_forces_disjoint_traces ha hb hp hq hpr hrq
  have he := two_centres_injective M.core.canonical (hj.trans hj'.symm)
  have hf := three_centres_injective M.core.canonical (hk.trans hk'.symm)
  obtain ⟨x,hx,hy⟩ := meet
  exact Set.disjoint_left.mp hd (he ▸ hx) (hf ▸ hy)

end Actual
end Poincare4D.H2F
