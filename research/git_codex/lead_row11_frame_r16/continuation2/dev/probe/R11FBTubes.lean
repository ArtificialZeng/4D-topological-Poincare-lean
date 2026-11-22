import R11FOpenTube

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge
open DifferentialGeometry.Topology (Disk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed)

private theorem first_to_last (i : ℕ) : C.h3.toR3.T.N i 1 ⊆ C.h3.toR3.T.N i 7 := by
  let T := C.h3.toR3.T
  calc
    T.N i 1 ⊆ T.N i 2 := T.Nnested i 1
    _ ⊆ T.N i 3 := T.Nnested i 2
    _ ⊆ T.N i 4 := T.Nnested i 3
    _ ⊆ T.N i 5 := T.Nnested i 4
    _ ⊆ T.N i 6 := T.Nnested i 5
    _ ⊆ T.N i 7 := T.Nnested i 6

/-- The exact H2 normal tube around the selected B ascender is open along
its core in the literal enlarged level. -/
def canonicalB_open_ascending (i : ℕ) (j : C.BIndex i) : OpenSheetTube (C.bA i j) := by
  let Pk := C.h3.toR3
  let b := C.bSystem i
  let p := C.bPair i j
  let B := C.blueprint.core.raw.Bhandles (i+1)
  let S := Pk.T.N (i+1) 7
  letI : ChartedSpace (EuclideanHalfSpace 4) S := (Pk.T.Nsmooth (i+1) 7).charts
  let f := B.ascending_tube p.j
  let e : C(B.middle,S) := inc _ _ (Pk.T.Bmiddle_in (i+1))
  have hE : IsEmbedding e := by
    apply IsEmbedding.of_comp (g := (Subtype.val : S → W U)) e.continuous continuous_subtype_val
    change IsEmbedding (Subtype.val : B.middle → W U)
    exact IsEmbedding.subtypeVal
  refine openSheetTubeOfClosedTube (e.comp f) (hE.comp (B.ascending_tube_emb p.j).isEmbedding) ?_
  intro s
  change e (B.ascending_tube p.j (s,includeNormal zeroOpenNormal)) = b.a p.j s
  rw [B.ascending_core _ _ _ rfl]
  exact Subtype.ext (b.a_eq p.j s).symm

/-- The exact raw descending tube is transported by the same time-one
Casson homeomorphism as the selected descending sphere. -/
def canonicalB_open_descending (i : ℕ) (j : C.BIndex i) : OpenSheetTube (C.bD i j) := by
  let Pk := C.h3.toR3
  let b := C.bSystem i
  let p := C.bPair i j
  let B := C.blueprint.core.raw.Bhandles (i+1)
  let S := Pk.T.N (i+1) 7
  letI : ChartedSpace (EuclideanHalfSpace 4) S := (Pk.T.Nsmooth (i+1) 7).charts
  have hm : B.middle ⊆ Pk.T.N (i+1) 1 := by
    rw [← Pk.T.Nfirst (i+1)]
    exact Pk.T.Nnested (i+1) 0
  let f := B.descending_tube p.k
  let g := fun x : B.middle => (b.casson.map 1) x.val
  have hg : ∀ x : B.middle, g x ∈ S := fun x =>
    first_to_last C (i+1) ((le_of_eq (b.casson_level 1)) ⟨x.val,hm x.property,rfl⟩)
  let e : C(B.middle,S) :=
    ⟨fun x => ⟨g x,hg x⟩,((b.casson.map 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hEg : IsEmbedding ((Subtype.val : S → W U) ∘ e) :=
    (b.casson.map 1).isEmbedding.comp IsEmbedding.subtypeVal
  have hE : IsEmbedding e := IsEmbedding.of_comp e.continuous continuous_subtype_val hEg
  refine openSheetTubeOfClosedTube (e.comp f) (hE.comp (B.descending_tube_emb p.k).isEmbedding) ?_
  intro s
  change e (B.descending_tube p.k (s,includeNormal zeroOpenNormal)) = b.d p.k s
  rw [B.descending_core _ _ _ rfl]
  exact Subtype.ext (b.d_eq p.k s).symm

end Poincare4D.R11F
