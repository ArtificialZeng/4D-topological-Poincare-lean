import H2FStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open CompactTriadInterface (zeroDisk)
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace CoreData

variable {Z : RelTriad U} (M : CoreData Z)

private def markedTube {A : Type} [TopologicalSpace A]
    (f : C(A, M.canonical.triad.filtration.middleFaces.upper))
    (h : ∀ a, M.canonical.middleMap (f a).val ∈ M.opening.middleLevel) :
    C(A, M.opening.middleLevel) :=
  ⟨fun a => ⟨M.canonical.middleMap (f a).val, h a⟩,
    (M.canonical.middleMap.continuous.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩

private theorem markedTube_embedding {A : Type} [TopologicalSpace A]
    (f : C(A, M.canonical.triad.filtration.middleFaces.upper))
    (hf : IsClosedEmbedding f)
    (h : ∀ a, M.canonical.middleMap (f a).val ∈ M.opening.middleLevel) :
    IsClosedEmbedding (M.markedTube f h) := by
  apply IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
  exact M.canonical.middleMap_embedding.comp
    ((M.canonical.triad.filtration.middleFaces.upper_closed.isClosedEmbedding_subtypeVal).comp hf)

private def ascendingTube (j : Fin M.canonical.triad.filtration.two) :
    C(CompactTriadInterface.Sphere2 × Disk 2, M.opening.middleLevel) :=
  M.markedTube (M.canonical.triad.marks.ascending j) (M.opening.ascendingTube_mem_middleLevel j)

private def descendingTube (j : Fin M.canonical.triad.filtration.three) :
    C(CompactTriadInterface.Sphere2 × Disk 2, M.opening.middleLevel) :=
  M.markedTube (M.canonical.triad.marks.descending j) (M.opening.descendingTube_mem_middleLevel j)

private def sphereSection : C(CompactTriadInterface.Sphere2, CompactTriadInterface.Sphere2 × Disk 2) :=
  ⟨fun s => (s, zeroDisk 2), continuous_id.prodMk continuous_const⟩

private theorem sphereSection_embedding : IsClosedEmbedding sphereSection :=
  sphereSection.continuous.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)

private theorem middle_compact : IsCompact M.opening.middleLevel := by
  let C := M.canonical
  letI : CompactSpace C.spaces.X := C.triad.compact
  letI : CompactSpace C.spaces.B := C.triad.filtration.threeLayer.inclusion_embedding.compactSpace
  have h := C.triad.filtration.middleFaces.upper_closed.isCompact.image
    C.triad.filtration.threeLayer.inclusion.continuous
  exact h.image (M.opening.push.continuous.comp (continuous_const.prodMk continuous_id))

/-- E3 sphere presentation. Both core spheres and their tubes have the actual
transported middle as codomain and use the original marked values. -/
def relative23 : Relative23 Z where
  two := M.canonical.triad.filtration.two
  three := M.canonical.triad.filtration.three
  middle := M.opening.middleLevel
  middle_in := M.opening.middleLevel_subset
  middle_compact := M.middle_compact
  smooth := M.middle
  ascending j := (M.ascendingTube j).comp sphereSection
  descending k := (M.descendingTube k).comp sphereSection
  ascending_emb j := (M.markedTube_embedding _ (M.canonical.triad.marks.ascending_embedding j) _).comp
    sphereSection_embedding
  descending_emb k := (M.markedTube_embedding _ (M.canonical.triad.marks.descending_embedding k) _).comp
    sphereSection_embedding
  ascending_tube := M.ascendingTube
  descending_tube := M.descendingTube
  ascending_tube_emb j := M.markedTube_embedding _ (M.canonical.triad.marks.ascending_embedding j) _
  descending_tube_emb k := M.markedTube_embedding _ (M.canonical.triad.marks.descending_embedding k) _
  ascending_core j s a ha := by
    have h : a = zeroDisk 2 := Subtype.ext ha
    subst a
    rfl
  descending_core k s a ha := by
    have h : a = zeroDisk 2 := Subtype.ext ha
    subst a
    rfl
  boundary := M.canonical.triad.boundary

/-- E3 export. Reindexing is identity because the legacy labels were obtained
from the same canonical marked handles. -/
def exportR21 (h : SmoothRealizationR5 M.canonical) : PresentationExportR21 M.relative23 where
  canonical := M.canonical
  smooth := h
  equivalence := M.opening
  d := Equiv.refl _
  a := Equiv.refl _
  middle_eq := rfl
  ascending_eq _ _ := rfl
  descending_eq _ _ := rfl
  ascending_tube_eq _ _ _ := rfl
  descending_tube_eq _ _ _ := rfl
  incidence_eq := rfl

end CoreData

variable {Y B : RelTriad U} {C : CanonicalPresentationR5 U}

/-- The accepted integer kernel computation chooses elementary operations;
their realization on the actual handles remains C2. -/
theorem kernelChange_exists (C : CanonicalPresentationR5 U) : Nonempty (KernelChange C) := by
  obtain ⟨ops, rank, hr, ⟨inv, hi, hri⟩, hk⟩ :=
    H2.C2Algebra.kernelBasisTarget_holds _ _ (incidenceMatrix C)
  exact ⟨⟨ops, rank, hr, inv, hi, hri, hk⟩⟩

/-- C2's labelled kernel columns give the zero map required by Spec 3. -/
theorem c2_boundary_zero {K : SlidBody Y B C} (h : C2Target K) :
    K.core.relative23.boundary = 0 := by
  obtain ⟨_, _, _, _, hslid, _, _, _, _, hB, _, _⟩ := h
  let A := incidenceMatrix C
  let V := H2.C2Algebra.colOpsMatrix K.change.ops
  have hcolumn (a : Fin C.triad.filtration.three) (ha : a.val < K.change.rank) :
      ∀ j, (A * V) j a = 0 := by
    have hker := (K.change.kernel (V.mulVec (Pi.single a 1))).2
      ⟨Pi.single a 1, fun j hj => Pi.single_eq_of_ne
        (show j ≠ a from fun eq => (not_lt_of_ge hj) (eq ▸ ha)) 1, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hker
    exact fun j => congrFun hker j
  have hsingle : ∀ k, K.core.relative23.boundary (Pi.single k 1) = 0 := by
    intro k
    funext j
    change incidenceMatrix K.core.canonical j k = 0
    calc
      _ = incidenceMatrix K.slid.canonical (K.two j) (K.retained k) := hB j k
      _ = (A * V) (K.slidTwo (K.two j)) (K.slidThree (K.retained k)) :=
        hslid (K.two j) (K.retained k)
      _ = 0 := by
        apply hcolumn
        simp [SlidBody.retained]
  apply LinearMap.ext
  intro z
  have hz : z = ∑ k, z k • (Pi.single k 1 : Fin K.core.relative23.three → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change K.core.relative23.boundary z = 0
  rw [hz, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hsingle, smul_zero]

theorem c2_face_pi1 {K : SlidBody Y B C} (h : C2Target K) :
    Pi1Iso B.lower B.carrier B.lower_in ∧ Pi1Iso B.upper B.carrier B.upper_in := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hl, hu⟩ := h
  exact ⟨hl, hu⟩

end Poincare4D.H2F
