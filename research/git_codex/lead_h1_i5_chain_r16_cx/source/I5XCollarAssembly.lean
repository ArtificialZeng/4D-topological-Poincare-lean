import I5XCollarSeedFinish
import I5XCollarActual
import I5XPlanarClosure

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Pairwise separation of finitely many compact reads, within a common open
control set. The proof builds independent pairwise separating neighborhoods. -/
theorem finite_separated_open_reads {A : Type*} [TopologicalSpace A] [T2Space A] {k : ℕ}
    (K : Fin k → Set A) (hK : ∀ i, IsCompact (K i))
    (hJ : Pairwise fun i j => Disjoint (K i) (K j))
    {O : Set A} (hO : IsOpen O) (hsub : ∀ i, K i ⊆ O) :
    ∃ V : Fin k → Set A, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ i, V i ⊆ O) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) := by
  have hh (i j : Fin k) :
      ∃ W Z : Set A, IsOpen W ∧ IsOpen Z ∧ K i ⊆ W ∧ K j ⊆ Z ∧
        (i ≠ j → Disjoint W Z) := by
    by_cases hij : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hn => (hn hij).elim⟩
    · obtain ⟨W,Z,hW,hZ,hWK,hZK,hWZ⟩ := SeparatedNhds.of_isCompact_isCompact
        (hK i) (hK j) (hJ hij)
      exact ⟨W,Z,hW,hZ,hWK,hZK,fun _ => hWZ⟩
  choose W Z hW hZ hWK hZK hWZ using hh
  let V (i : Fin k) := O ∩ ⋂ j, W i j ∩ Z j i
  refine ⟨V,fun i => hO.inter (isOpen_iInter_of_finite fun j => (hW i j).inter (hZ j i)),
    ?_,fun _ => inter_subset_left,?_⟩
  · intro i x hx
    exact ⟨hsub i hx,mem_iInter.mpr fun j => ⟨hWK i j hx,hZK j i hx⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp (hWZ i j hij) ((mem_iInter.mp hxi.2 j).1) ((mem_iInter.mp hxj.2 i).2)

def I5MarkedRegularCircle.frontierRead {X B : Set (W U)} (C : I5MarkedRegularCircle X B) :
    C(CollarCircle,frontier X) :=
  ⟨fun q => ⟨C.circle.map (collarCircleToSphere q).val,
    C.circle.in_frontier (mem_image_of_mem _ (collarCircleToSphere q).property)⟩,
    (C.circle.smooth.continuous.comp (continuous_subtype_val.comp
      collarCircleToSphere.continuous)).subtype_mk _⟩

theorem I5MarkedRegularCircle.frontierRead_turn {X B : Set (W U)}
    (C : I5MarkedRegularCircle X B) (t : unitInterval) :
    C.frontierRead (collarTurn t) = C.circle.loop t := by
  apply Subtype.ext
  change C.circle.map (collarCircleToSphere (collarTurn t)).val = C.circle.map (I5C.circlePoint t)
  rw [collarCircleToSphere_turn]

private theorem retag_based_marked_family {X B : Set (W U)} {k : ℕ}
    {base base' : Fin k → frontier X}
    {loop : ∀ i, Path (base i) (base i)} {loop' : ∀ i, Path (base' i) (base' i)}
    (hb : base = base') (hloop : ∀ i t, loop i t = loop' i t)
    (hgen : I5C.GeneratesPi1Normal base loop)
    (hnull : ∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∈ B ∩ interiorStratum U) :
    I5C.GeneratesPi1Normal base' loop' ∧
    ∀ i, ∃ F : ((loop' i).map continuous_subtype_val).Homotopy (Path.refl (base' i).val),
      ∀ z, F z ∈ B ∩ interiorStratum U := by
  subst base'
  have he : loop = loop' := funext fun i => Path.ext (funext (hloop i))
  subst loop'
  exact ⟨hgen,hnull⟩

private theorem pairwise_mark_relabel {X B : Set (W U)} {k : ℕ}
    (C : Fin k → I5MarkedRegularCircle X B)
    (hgen : I5C.GeneratesPi1Normal (fun i => (C i).frontierRead (collarTurn 0))
      (fun i => readCollarLoop (C i).frontierRead))
    (hnull : ∀ i, ∃ F : (ambientCollarLoop (C i).frontierRead).Homotopy
      (Path.refl ((C i).frontierRead (collarTurn 0)).val),
        ∀ z, F z ∈ B ∩ interiorStratum U) :
    I5C.GeneratesPi1Normal (fun i => (C i).circle.base) (fun i => (C i).circle.loop) ∧
    ∀ i, ∃ F : (((C i).circle.loop).map continuous_subtype_val).Homotopy
      (Path.refl (C i).circle.base.val), ∀ z, F z ∈ B ∩ interiorStratum U := by
  exact retag_based_marked_family
    (funext fun i => ((C i).frontierRead_turn 0).trans (C i).circle.loop.source)
    (fun i t => (C i).frontierRead_turn t) hgen hnull

/-- The residual approximation task on the already interior generator
family. Its homotopies stay in the prescribed band and all resulting
circles have injective tangential differential and disjoint images. -/
def I5InteriorMarkedCircleApproximationLeaf (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (k : ℕ) (f : Fin k → C(CollarCircle,frontier X)),
      I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) →
      (∀ i q, (f i q).val ∈ B ∩ interiorStratum U) →
      (∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
        ∀ z, F z ∈ B ∩ interiorStratum U) →
      ∃ C : Fin k → I5MarkedRegularCircle X B,
        Pairwise (fun i j => Disjoint ((C i).circle.map '' sphere 0 1)
          ((C j).circle.map '' sphere 0 1)) ∧
        ∀ i, ∃ H : (f i).Homotopy (C i).frontierRead, ∀ z, (H z).val ∈ B

theorem collared_generators_of_marked_frontier_circles {X B : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B) {k : ℕ}
    (C : Fin k → I5MarkedRegularCircle X B)
    (hJ : Pairwise fun i j => Disjoint ((C i).circle.map '' sphere 0 1)
      ((C j).circle.map '' sphere 0 1))
    (hg : I5C.GeneratesPi1Normal (fun i => (C i).circle.base) (fun i => (C i).circle.loop))
    (hF : ∀ i, ∃ F : ((C i).circle.loop.map continuous_subtype_val).Homotopy
      (Path.refl (C i).circle.base.val), ∀ z, F z ∈ B ∩ interiorStratum U) :
    Nonempty (DGP.I5CollaredGenerators N B k) := by
  let K := fun i : Fin k => (C i).circle.map '' sphere (0 : Disk 2) 1
  obtain ⟨V,hV,hKV,hVsub,hVdisj⟩ := finite_separated_open_reads K
    (fun i => (isCompact_sphere _ _).image (C i).circle.smooth.continuous)
    hJ (hB.inter DGP.interior_open)
    (fun i => subset_inter (C i).circle.in_band (C i).circle.in_interior)
  choose F hNull using hF
  choose Q hQsub hQbd hQsm hQrad using fun i =>
    marked_circle_seed_with_radial N (C i) (hV i) (hVsub i) (hKV i) (F i) (hNull i)
  exact ⟨{
    collar := Q
    disjoint := fun i j hij => (hVdisj hij).mono (hQsub i) (hQsub j)
    generator := fun i => (C i).circle
    generates := hg
    boundary := hQbd
    extend_smooth := hQsm
    radial := hQrad }⟩

theorem i5GeneratorCollarLeaf_of_interiorMarkedCircleApproximation
    (h : I5InteriorMarkedCircleApproximationLeaf U) : DGP.I5GeneratorCollarLeaf U := by
  intro X N _ B hB k base loops hgen hnull
  obtain ⟨f,hf,hfi,hfn⟩ := prepare_collar_circle_input N hB base loops hgen hnull
  obtain ⟨C,hJ,hH⟩ := h X N B hB k f hf hfi hfn
  choose H hHB using hH
  have hNew := collar_normal_generators_of_free_homotopy _ _ H hf
  have hNull (i : Fin k) :
      ∃ F : (ambientCollarLoop (C i).frontierRead).Homotopy
        (Path.refl ((C i).frontierRead (collarTurn 0)).val),
          ∀ z, F z ∈ B ∩ interiorStratum U := by
    obtain ⟨F,hF⟩ := hfn i
    exact collar_null_after_free_track hB (H i) (hHB i) F (fun z => (hF z).1)
      (fun q => (C i).circle.in_interior (mem_image_of_mem _ (collarCircleToSphere q).property))
  obtain ⟨hg,hF⟩ := pairwise_mark_relabel C hNew hNull
  exact collared_generators_of_marked_frontier_circles N hB C hJ hg hF

end Poincare4D.H1.Handle.I5X
