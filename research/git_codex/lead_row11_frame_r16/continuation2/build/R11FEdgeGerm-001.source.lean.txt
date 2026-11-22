import R11FBTubes
import R11FBoundaryRead

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H3
open Section10SkeletonR2 (PlaneR2)

structure SingleSheetGerm (S : Type) [TopologicalSpace S] (D : Set S) (p : S) where
  chart : OpenPartialHomeomorph (PlaneR2 × PlaneR2) S
  source : (0,0) ∈ chart.source
  center : chart (0,0) = p
  sheet : ∀ y ∈ chart.source, chart y ∈ D ↔ y.2 = 0

def OpenSheetTube.singleSheetGerm {S : Type} [TopologicalSpace S] {f : C(Sphere2,S)}
    (T : OpenSheetTube f) (s : Sphere2) : SingleSheetGerm S (range f) (f s) := by
  letI : Nonempty openUnitNormal := ⟨zeroOpenNormal⟩
  letI : Nonempty (Sphere2 × openUnitNormal) := ⟨(s,zeroOpenNormal)⟩
  let c := chartAt PlaneR2 s
  let cc := (Homeomorph.addRight (c s)).toOpenPartialHomeomorph.trans c.symm
  let b := openUnitNormal.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : openUnitNormal → PlaneR2)
  let q := T.embedding.toOpenPartialHomeomorph (T.map : Sphere2 × openUnitNormal → S)
  have hc₀ : 0 ∈ cc.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _,by change 0 + c s ∈ c.target; rw [zero_add]; exact c.map_source (mem_chart_source _ _)⟩
  have hcc : cc 0 = s := by
    change c.symm (0 + c s) = s
    rw [zero_add,c.left_inv (mem_chart_source _ _)]
  have hbs : zeroOpenNormal ∈ b.source := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _
  have hb₀ : 0 ∈ b.symm.source := b.map_source hbs
  have hb : b.symm 0 = zeroOpenNormal := b.left_inv hbs
  refine ⟨(cc.prod b.symm).trans q,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source]
    refine ⟨⟨hc₀,hb₀⟩,?_⟩
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _
  · change T.map (cc 0,b.symm 0) = f s
    rw [hcc,hb,T.core]
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source] at hy
    change T.map (cc y.1,b.symm y.2) ∈ range f ↔ y.2 = 0
    rw [T.read,← hb]
    exact ⟨fun h => b.symm.injOn hy.1.2 hb₀ h,fun h => congrArg b.symm h⟩

/-- Restriction to a genuine open room in the same level. -/
def SingleSheetGerm.restrictRoom {S : Type} [TopologicalSpace S] {D : Set S} {p : S}
    (G : SingleSheetGerm S D p) (O : Set S) (ho : IsOpen O) (hp : p ∈ O) :
    { H : SingleSheetGerm S D p // H.chart.target ⊆ O } := by
  let c := (G.chart.symm.restr O).symm
  refine ⟨⟨c,?_,?_,?_⟩,?_⟩
  · change (0,0) ∈ (G.chart.symm.restr O).target
    rw [OpenPartialHomeomorph.restr_target,OpenPartialHomeomorph.symm_symm,ho.interior_eq]
    exact ⟨G.source,by change G.chart (0,0) ∈ O; rwa [G.center]⟩
  · change (G.chart.symm.restr O).symm (0,0) = p
    rw [OpenPartialHomeomorph.restr_symm_apply,OpenPartialHomeomorph.symm_symm]
    exact G.center
  · intro y hy
    change y ∈ (G.chart.symm.restr O).target at hy
    rw [OpenPartialHomeomorph.restr_target] at hy
    change (G.chart.symm.restr O).symm y ∈ D ↔ y.2 = 0
    rw [OpenPartialHomeomorph.restr_symm_apply,OpenPartialHomeomorph.symm_symm]
    exact G.sheet y hy.1
  · change (G.chart.symm.restr O).source ⊆ O
    rw [OpenPartialHomeomorph.restr_source,ho.interior_eq]
    exact inter_subset_right

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed)

theorem canonicalB_descending_edge_germ (i : ℕ) (j : C.BIndex i) (t : unitInterval)
    (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    ∃ G : SingleSheetGerm _ (range (C.bD i j)) ((C.bRead i j).loop (firstHalf t)),
      Disjoint G.chart.target (⋃ k, range ((C.bSystem i).a k)) := by
  obtain ⟨he,O,hO,hp,hdis⟩ := canonicalB_descending_edge_room C i j t ht₀ ht₁
  have d := (canonicalB_open_descending C i j).singleSheetGerm ((C.bPair i j).dArc t)
  have G : SingleSheetGerm _ (range (C.bD i j)) ((C.bRead i j).loop (firstHalf t)) := by
    rw [he]
    exact d
  let L := G.restrictRoom O hO hp
  exact ⟨L.val,hdis.mono_left L.property⟩

theorem canonicalB_ascending_edge_germ (i : ℕ) (j : C.BIndex i) (t : unitInterval)
    (ht₀ : 0 < t.val) (ht₁ : t.val < 1) :
    ∃ G : SingleSheetGerm _ (range (C.bA i j)) ((C.bRead i j).loop (secondHalf t)),
      Disjoint G.chart.target (⋃ k, range ((C.bSystem i).d k)) := by
  obtain ⟨he,O,hO,hp,hdis⟩ := canonicalB_ascending_edge_room C i j t ht₀ ht₁
  have d := (canonicalB_open_ascending C i j).singleSheetGerm ((C.bPair i j).aArc t)
  have G : SingleSheetGerm _ (range (C.bA i j)) ((C.bRead i j).loop (secondHalf t)) := by
    rw [he]
    exact d
  let L := G.restrictRoom O hO hp
  exact ⟨L.val,hdis.mono_left L.property⟩

end Poincare4D.R11F
