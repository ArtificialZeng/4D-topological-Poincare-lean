import R11FChartPasting
import R11FMarkedFit
import R11FModelFit

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy

private def productDomain (r n : ℝ) : Set (ℂ × ℂ) :=
  closedBall (0 : ℂ) (2 * r) ×ˢ closedBall (0 : ℂ) n

/-- Compatibility of the local **full** product charts with a fixed compact
return and a fixed glued center. A patch reads both sheets on its source,
and its transition gauges are already expressed in the common reference
coordinates. Agreement in CompatibleCharts is on open four-dimensional
overlaps, in both directions. -/
structure RelativeProductAtlas {S : Type} [TopologicalSpace S] (r n : ℝ)
    (ret : C(disk r × disk n,S)) (g : C(disk (2*r),S)) (D A : Set S) (p q : S) where
  localCharts : CompatibleCharts Standard S
  η : ℝ
  positive : 0 < η
  room : whitneyDom 4 η ⊆ ⋃ i, (localCharts.patch i).source
  param : OpenPartialHomeomorph (ℂ × ℂ) Standard
  domain : productDomain r n ⊆ param.source
  in_room : MapsTo param (productDomain r n) (whitneyDom 4 η)
  normal : ∀ z w : ℂ, (z,w) ∈ productDomain r n →
    coordN (param (z,w)) 2 = w.re ∧ coordN (param (z,w)) 3 = w.im
  disk_read : (fun z : ℂ => param (z,0)) '' closedBall (0 : ℂ) (2*r) = referenceDisk
  d_read : ∀ i x, x ∈ (localCharts.patch i).source → (localCharts.patch i x ∈ D ↔ x ∈ modelD)
  a_read : ∀ i x, x ∈ (localCharts.patch i).source → (localCharts.patch i x ∈ A ↔ x ∈ modelA)
  first : ∀ i, whitneyPt 4 (-1) ∈ (localCharts.patch i).source →
    localCharts.patch i (whitneyPt 4 (-1)) = p
  second : ∀ i, whitneyPt 4 1 ∈ (localCharts.patch i).source →
    localCharts.patch i (whitneyPt 4 1) = q
  return_read : ∀ i (z : disk r × disk n), param (z.1.val,z.2.val) ∈ (localCharts.patch i).source →
    localCharts.patch i (param (z.1.val,z.2.val)) = ret z
  center_read : ∀ i (z : disk (2*r)), param (z.val,0) ∈ (localCharts.patch i).source →
    localCharts.patch i (param (z.val,0)) = g z

private theorem endpoints_in_whitney_room {η : ℝ} (hη : 0 < η) :
    whitneyPt 4 (-1) ∈ whitneyDom 4 η ∧ whitneyPt 4 1 ∈ whitneyDom 4 η := by
  have side (s : ℝ) (hs : s ^ 2 = 1) : whitneyPt 4 s ∈ whitneyDom 4 η := by
    have h0 : coordN (whitneyPt 4 s) 0 = s := rfl
    have hz (i : ℕ) (hi : i ≠ 0) : coordN (whitneyPt 4 s) i = 0 := by
      by_cases hd : i < 4
      · simp [coordN,whitneyPt,hd,hi]
      · simp [coordN,hd]
    change coordN (whitneyPt 4 s) 0 ^ 2 + coordN (whitneyPt 4 s) 1 ^ 2 < (1 + η)^2 ∧ _
    rw [h0,hz 1 (by decide),hs]
    refine ⟨by nlinarith [sq_nonneg η],by linarith,?_⟩
    intro i hi
    rw [hz i (by omega),abs_zero]
    exact hη
  exact ⟨side (-1) (by norm_num),side 1 (by norm_num)⟩

section Local

variable {S : Type} [TopologicalSpace S] {r n : ℝ}
  {ret : C(disk r × disk n,S)} {g : C(disk (2*r),S)} {D A : Set S} {p q : S}
  (T : RelativeProductAtlas r n ret g D A p q)

private theorem relevant_patch {x : Standard} (hx : x ∈ whitneyDom 4 T.η) :
    ∃ i, x ∈ (T.localCharts.patch i).source := mem_iUnion.mp (T.room hx)

/-- This chart is defined by the chart transitions on the open patches. -/
def RelativeProductAtlas.adapted : AdaptedPair S D A p q where
  chart := T.localCharts.paste
  η := T.η
  eta_pos := T.positive
  room := T.room
  d_read := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [T.localCharts.paste_eq i hi,T.d_read i x hi]
  a_read := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [T.localCharts.paste_eq i hi,T.a_read i x hi]
  first := by
    obtain ⟨i,hi⟩ := relevant_patch T (endpoints_in_whitney_room T.positive).1
    exact (T.localCharts.paste_eq i hi).trans (T.first i hi)
  second := by
    obtain ⟨i,hi⟩ := relevant_patch T (endpoints_in_whitney_room T.positive).2
    exact (T.localCharts.paste_eq i hi).trans (T.second i hi)

theorem RelativeProductAtlas.handle_eq (hr : 0 ≤ r) (z : disk r × disk n) :
    T.adapted.chart (T.param (z.1.val,z.2.val)) = ret z := by
  have hz : (z.1.val,z.2.val) ∈ productDomain r n :=
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.1.property).trans
        (by linarith)),z.2.property⟩
  obtain ⟨i,hi⟩ := relevant_patch T (T.in_room hz)
  exact (T.localCharts.paste_eq i hi).trans (T.return_read i z hi)

theorem RelativeProductAtlas.center_eq (hn : 0 ≤ n) (z : disk (2*r)) :
    T.adapted.chart (T.param (z.val,0)) = g z := by
  have hz : (z.val,0) ∈ productDomain r n :=
    ⟨z.property,mem_closedBall_self hn⟩
  obtain ⟨i,hi⟩ := relevant_patch T (T.in_room hz)
  exact (T.localCharts.paste_eq i hi).trans (T.center_read i z hi)

end Local

section Actual

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q}
  {c : ReturnedChartR3 ρ} {g : C(disk (2 * rootR Q),S₁)}
  {D A : Set S₁} {p q : S₁}

/-- The same producer for B and X. It keeps the exact two normal coordinates
and agrees on the whole returned compact product. -/
def markedProductFitOfAtlas
    (T : RelativeProductAtlas (rootR Q) ρ.radius c.returned.chart g D A p q) :
    MarkedProductFit c g D A p q :=
  ⟨T.adapted,T.param,T.domain,T.in_room,T.normal,T.disk_read,
    T.handle_eq (FiniteKinkPorts.outerRadius_pos _).le,T.center_eq ρ.radius_ok.1.le⟩

def relativeProductAtlasOfFit (f : MarkedProductFit c g D A p q) :
    RelativeProductAtlas (rootR Q) ρ.radius c.returned.chart g D A p q where
  localCharts := CompatibleCharts.singleton f.adapted.chart
  η := f.adapted.η
  positive := f.adapted.eta_pos
  room := fun _ h => mem_iUnion.mpr ⟨0,f.adapted.room h⟩
  param := f.param
  domain := f.domain
  in_room := f.in_room
  normal := f.normal_read
  disk_read := f.model_disk
  d_read := fun _ => f.adapted.d_read
  a_read := fun _ => f.adapted.a_read
  first := fun _ _ => f.adapted.first
  second := fun _ _ => f.adapted.second
  return_read := fun _ z _ => f.handle_read z
  center_read := fun _ z _ => f.center_read z

theorem productFit_iff_relativeAtlas :
    Nonempty (MarkedProductFit c g D A p q) ↔
      Nonempty (RelativeProductAtlas (rootR Q) ρ.radius c.returned.chart g D A p q) :=
  ⟨fun ⟨f⟩ => ⟨relativeProductAtlasOfFit f⟩,fun ⟨T⟩ => ⟨markedProductFitOfAtlas T⟩⟩

end Actual

theorem referenceRelativeAtlas_nonempty :
    ∃ M : FittedAmbientModel,
      Nonempty (RelativeProductAtlas (1/2 : ℝ) (1/2 : ℝ)
        M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue
        modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1)) := by
  obtain ⟨M⟩ := fittedAmbientModel_nonempty
  let e := M.localModel.marked.param
  refine ⟨M,⟨{
    localCharts := CompatibleCharts.singleton (Homeomorph.refl Standard).toOpenPartialHomeomorph
    η := M.η
    positive := M.positive
    room := fun _ _ => mem_iUnion.mpr ⟨0,mem_univ _⟩
    param := e.toOpenPartialHomeomorph
    domain := subset_univ _
    in_room := ?_
    normal := fun z w _ => M.localModel.marked.normal_read z w
    disk_read := ?_
    d_read := fun _ _ _ => Iff.rfl
    a_read := fun _ _ _ => Iff.rfl
    first := fun _ _ => rfl
    second := fun _ _ => rfl
    return_read := fun _ z _ => (M.localModel.marked.returned_read z).symm
    center_read := fun _ z _ => (M.glued_center z).symm }⟩⟩
  · simpa [productDomain,e,show 2 * (1/2 : ℝ) = 1 by norm_num] using M.product_room
  · simpa [e,show 2 * (1/2 : ℝ) = 1 by norm_num] using M.localModel.marked.body_read

end Poincare4D.R11F
