import OriginalBoundaryAdjunction
import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
variable (T : CutFamily F c η)

/-- The literal original four-dimensional top boundary cell union: every
original top critical point with its actual nonnegative closed handle, no time
coordinate. -/
abbrev TopBoundaryCells :=
  (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) ×
    StandardHandle (F.top.k p.val) (4 - F.top.k p.val)

/-- The literal original finite cell zero-time inclusion into the whole
original cell union of the same `CutFamily`. -/
def topBoundaryCellInclusion (q : TopBoundaryCells (F:=F) (c:=c)) : T.cells :=
  ⟨.inr (.inr q.1), (q.2, 0)⟩

/-- The TRUE original `U`-valued zero-time top cell map, obtained by applying
the already proved original top-end homeomorphism inverse to the genuine
original cell value.  No chosen point of `U` and no nonemptiness hypothesis is
used; the construction is valid for `U = ∅`. -/
def topBoundaryCellMap (q : TopBoundaryCells (F:=F) (c:=c)) : U :=
  (originalTopEndHomeomorph (U:=U)).symm
    ⟨T.allCellMap (topBoundaryCellInclusion (T:=T) q),
      (T.top_cell_mem_top_iff q.1 (q.2, 0)).mpr rfl⟩

/-- The literal original `f₁` lower cut inside the original cap `U`. -/
abbrev topBoundaryLower : Set U := {x : U | f₁ x ≤ c - T.δ}

/-- The original nonnegative-disk attaching face, inherited from the original
`onFace`; it is the zero-time face of the top half-handle. -/
abbrev topBoundaryFace :=
  {q : TopBoundaryCells (F:=F) (c:=c) //
    onFace F c (.inr (.inr q.1)) (q.2, 0)}

instance topBoundaryCells_compact :
    CompactSpace (TopBoundaryCells (F:=F) (c:=c)) := by
  let := F.top.finite.fintype
  infer_instance

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- The finite dependent Sigma of original top handles is compact. -/
theorem topBoundaryCells_compactSpace :
    CompactSpace (TopBoundaryCells (F:=F) (c:=c)) := inferInstance

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- Exact original zero-time value: the top end of the genuine `U`-valued map
is the whole original cell value. -/
theorem top_topBoundaryCellMap
    (q : TopBoundaryCells (F:=F) (c:=c)) :
    top (U:Set P) (topBoundaryCellMap (T:=T) q) =
      T.allCellMap (topBoundaryCellInclusion (T:=T) q) := by
  have h := congrArg Subtype.val
    (Homeomorph.apply_symm_apply (originalTopEndHomeomorph (U:=U))
      (⟨T.allCellMap (topBoundaryCellInclusion (T:=T) q),
        (T.top_cell_mem_top_iff q.1 (q.2, 0)).mpr rfl⟩ :
        Set.range (ProperCobordism.top (U:Set P))))
  simpa only [topBoundaryCellMap, originalTopEndHomeomorph_apply] using h

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- Continuity of the genuine `U`-valued zero-time top cell map, from the
original closed embedding of the whole top cell and the actual endpoint
homeomorphism inverse. -/
theorem continuous_topBoundaryCellMap :
    Continuous (topBoundaryCellMap (F:=F) (c:=c) (T:=T)) := by
  have h1 : Continuous (fun q : TopBoundaryCells (F:=F) (c:=c) =>
      T.allCellMap (topBoundaryCellInclusion (T:=T) q)) := by
    apply continuous_sigma
    intro p
    exact (T.cellMap_embedding (.inr (.inr p))).continuous.comp
      (continuous_id.prodMk continuous_const)
  have h2 : Continuous (fun q : TopBoundaryCells (F:=F) (c:=c) =>
      (⟨T.allCellMap (topBoundaryCellInclusion (T:=T) q),
        (T.top_cell_mem_top_iff q.1 (q.2, 0)).mpr rfl⟩ :
        Set.range (ProperCobordism.top (U:Set P)))) :=
    h1.subtype_mk _
  exact (originalTopEndHomeomorph (U:=U)).symm.continuous.comp h2

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- The genuine `U`-valued zero-time top cell map is injective; this reuses
the original `allCellMap_injective` and needs no new chart separation. -/
theorem topBoundaryCellMap_injective :
    Injective (topBoundaryCellMap (F:=F) (c:=c) (T:=T)) := by
  rintro ⟨p,u⟩ ⟨p',u'⟩ h
  have hb : T.allCellMap (topBoundaryCellInclusion (T:=T) ⟨p,u⟩) =
      T.allCellMap (topBoundaryCellInclusion (T:=T) ⟨p',u'⟩) := by
    rw [← top_topBoundaryCellMap (T:=T) ⟨p,u⟩,
      ← top_topBoundaryCellMap (T:=T) ⟨p',u'⟩, h]
  have hc := T.allCellMap_injective hb
  have hp : p = p' := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst hc))
  subst hp
  have hu : u = u' := by
    have hpair : (u, (0:unitInterval)) = (u', 0) := by
      change T.cellMap (.inr (.inr p)) (u,0) =
        T.cellMap (.inr (.inr p)) (u',0) at hb
      exact (T.cellMap_embedding (.inr (.inr p))).injective hb
    exact (Prod.mk.inj hpair).1
  subst hu
  rfl

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- Exact original top lower-face formula, using the actual original `htop`
and no new regularity assumption. -/
theorem topBoundaryCellMap_lower_iff
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (q : TopBoundaryCells (F:=F) (c:=c)) :
    topBoundaryCellMap (T:=T) q ∈ topBoundaryLower (F:=F) (c:=c) (T:=T) ↔
      onFace F c (.inr (.inr q.1)) (q.2, 0) := by
  have h := T.cellMap_lower_iff (.inr (.inr q.1)) (q.2, 0)
  change g (T.allCellMap (topBoundaryCellInclusion (T:=T) q)) ≤ c-T.δ ↔
    onFace F c (.inr (.inr q.1)) (q.2, 0) at h
  rw [← top_topBoundaryCellMap (T:=T) q, htop] at h
  change f₁ (topBoundaryCellMap (T:=T) q) ≤ c-T.δ ↔
    onFace F c (.inr (.inr q.1)) (q.2, 0)
  exact h

end Poincare4D.ActualAllStrataPairPasting
