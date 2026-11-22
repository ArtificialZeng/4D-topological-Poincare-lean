import R11FEdgeGerm

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3
open DifferentialGeometry.Topology (Disk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed)

/-- The passed X descending sphere has a literal open normal tube: use the
passed handle, its original comparison, and the inclusion into the same M². -/
def canonicalX_open_descending (i : ℕ) (j : C.XIndex i) : OpenSheetTube (C.xD i j) := by
  let Pk := C.h3.toR3
  let p := C.xPair i j
  let c := Pk.c.toHandlePassCertificate
  let B := c.passed i
  let k := Fin.cast (c.three_eq i).symm p.k
  let S := Pk.T.M2 i
  letI : ChartedSpace (EuclideanHalfSpace 4) S := (Pk.T.M2smooth i).charts
  have hm : B.middle ⊆ S := by
    change (c.passed i).middle ⊆ Pk.T.M2 i
    rw [c.middle_eq i]
    exact (Pk.T.Xsystem i).middle_in.trans (Pk.T.M1inM2 i)
  let e : C(B.middle,S) := inc _ _ hm
  have he : IsEmbedding e := by
    apply IsEmbedding.of_comp (g := (Subtype.val : S → W U)) e.continuous continuous_subtype_val
    change IsEmbedding (Subtype.val : B.middle → W U)
    exact IsEmbedding.subtypeVal
  refine openSheetTubeOfClosedTube (e.comp (B.descending_tube k))
    (he.comp (B.descending_tube_emb k).isEmbedding) ?_
  intro s
  change e (B.descending_tube k (s,includeNormal zeroOpenNormal)) = Pk.N.descending i p.k s
  rw [B.descending_core _ _ _ rfl]
  apply Subtype.ext
  change ((c.passed i).descending k s).val = (Pk.N.descending i p.k s).val
  rw [c.descending_eq]
  have hk : Fin.cast (c.three_eq i) k = p.k := by simp [k]
  rw [hk]

/-- The honest X ascender is the zero section of its actual original handle
tube. The K-complex columns need a separate main-section germ. -/
def canonicalX_open_honest (i : ℕ) (a : Fin (C.blueprint.core.raw.Xhandles i).two) :
    OpenSheetTube (ascending C.h3.toR3.T i (Sum.inl a)) := by
  let Pk := C.h3.toR3
  let B := C.blueprint.core.raw.Xhandles i
  let S := Pk.T.M2 i
  letI : ChartedSpace (EuclideanHalfSpace 4) S := (Pk.T.M2smooth i).charts
  let e : C(B.middle,S) := inc _ _ ((Pk.T.Xsystem i).middle_in.trans (Pk.T.M1inM2 i))
  have he : IsEmbedding e := by
    apply IsEmbedding.of_comp (g := (Subtype.val : S → W U)) e.continuous continuous_subtype_val
    change IsEmbedding (Subtype.val : B.middle → W U)
    exact IsEmbedding.subtypeVal
  refine openSheetTubeOfClosedTube (e.comp (B.ascending_tube a))
    (he.comp (B.ascending_tube_emb a).isEmbedding) ?_
  intro s
  change e (B.ascending_tube a (s,includeNormal zeroOpenNormal)) = ascending Pk.T i (Sum.inl a) s
  rw [B.ascending_core _ _ _ rfl]
  rfl

theorem canonicalX_descending_edge_germ (i : ℕ) (j : C.XIndex i) (t : unitInterval) :
    Nonempty (SingleSheetGerm _ (range (C.xD i j)) ((C.xRead i j).loop (firstHalf t))) := by
  let p := C.xPair i j
  have he : (C.xRead i j).loop (firstHalf t) = C.xD i j (p.dArc t) :=
    (C.h3.toR3.X.attachment i j).d_half t
  rw [he]
  exact ⟨(canonicalX_open_descending C i j).singleSheetGerm (p.dArc t)⟩

end Poincare4D.R11F
