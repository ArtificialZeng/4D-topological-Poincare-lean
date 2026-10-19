import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open HCCommonEndCutContract
open ActualJointGlobalRegularFamily ActualJointUpperTransport HCAllStrataCriticalValueContract
open NativeComparisonTransport
open Poincare4D.AllStrataPairBoundaryPreservation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c ρ)
variable (T : CutFamily F c η)

/-- The original four-dimensional bottom boundary cell union: every original
bottom critical point with its actual negative closed handle, no time
coordinate. -/
abbrev BottomBoundaryCells :=
  (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) ×
    StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val)

/-- The literal original finite cell zero-time inclusion into the whole
original cell union of the same `CutFamily`. -/
def bottomBoundaryCellInclusion (q : BottomBoundaryCells (F:=F) (c:=c)) : T.cells :=
  ⟨.inr (.inl q.1), (q.2, 0)⟩

/-- The actual original spatial zero-time cell map, in the original `P`. -/
def bottomBoundaryCellMap (q : BottomBoundaryCells (F:=F) (c:=c)) : P :=
  (T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)).val.1

/-- The literal original `f₀` lower cut. -/
abbrev bottomBoundaryLower : Set P := {x : P | f₀ x ≤ c-T.δ}

/-- The original negative-disk attaching face, inherited from the original
`onFace`; it is the zero-time face of the bottom half-handle. -/
abbrev bottomBoundaryFace :=
  {q : BottomBoundaryCells (F:=F) (c:=c) //
    onFace F c (.inr (.inl q.1)) (q.2,0)}

instance bottomBoundaryCells_compact :
    CompactSpace (BottomBoundaryCells (F:=F) (c:=c)) := by
  let := F.bottom.finite.fintype
  infer_instance

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The finite dependent Sigma of original bottom handles is compact. -/
theorem bottomBoundaryCells_compactSpace :
    CompactSpace (BottomBoundaryCells (F:=F) (c:=c)) := inferInstance

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Exact original zero-time value: the bottom end of the projected spatial
point is the whole original cell value. -/
theorem bottom_bottomBoundaryCellMap
    (q : BottomBoundaryCells (F:=F) (c:=c)) :
    bottom (U:Set P) (bottomBoundaryCellMap (T:=T) q) =
      T.allCellMap (bottomBoundaryCellInclusion (T:=T) q) := by
  obtain ⟨x,hx⟩ := (T.bottom_cell_mem_bottom_iff q.1 (q.2,0)).mpr rfl
  have hx' : x = bottomBoundaryCellMap (T:=T) q := by
    have h1 := congrArg (fun z : CappedCylinder (U:Set P) => z.val.1) hx
    have hbx : ((bottom (U:Set P) x)).val.1 = x := rfl
    exact hbx.symm.trans h1
  rw [← hx']
  exact hx

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Exact original lower-face formula, using the actual original `hbottom`
and no new regularity assumption. -/
theorem bottomBoundaryCellMap_lower_iff
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (q : BottomBoundaryCells (F:=F) (c:=c)) :
    bottomBoundaryCellMap (T:=T) q ∈ bottomBoundaryLower (F:=F) (c:=c) (T:=T) ↔
      onFace F c (.inr (.inl q.1)) (q.2,0) := by
  have h := T.cellMap_lower_iff (.inr (.inl q.1)) (q.2,0)
  change g (T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)) ≤ c-T.δ ↔
    onFace F c (.inr (.inl q.1)) (q.2,0) at h
  rw [← bottom_bottomBoundaryCellMap (T:=T) q, hbottom] at h
  change f₀ (bottomBoundaryCellMap (T:=T) q) ≤ c-T.δ ↔
    onFace F c (.inr (.inl q.1)) (q.2,0)
  exact h

/-- The actual original bottom attaching map into the literal original lower
cut. -/
def bottomBoundaryAttaching
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (q : bottomBoundaryFace (F:=F) (c:=c)) : bottomBoundaryLower (F:=F) (c:=c) (T:=T) :=
  ⟨bottomBoundaryCellMap (T:=T) q.val,
    (bottomBoundaryCellMap_lower_iff (T:=T) hbottom q.val).mpr q.property⟩

/-- The actual source quotient of the original four-dimensional bottom
boundary cells. -/
abbrev bottomBoundaryFaceInclusion :
    bottomBoundaryFace (F:=F) (c:=c) → BottomBoundaryCells (F:=F) (c:=c) :=
  Subtype.val

abbrev bottomBoundaryAdjunction
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) :=
  AdjunctionSpace (bottomBoundaryFaceInclusion (F:=F) (c:=c))
    (bottomBoundaryAttaching (T:=T) hbottom)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Continuity of the actual zero-time spatial map, from the original
closed embedding of the whole bottom cell. -/
theorem continuous_bottomBoundaryCellMap :
    Continuous (bottomBoundaryCellMap (F:=F) (c:=c) (T:=T)) := by
  have h1 : Continuous (fun q : BottomBoundaryCells (F:=F) (c:=c) =>
      T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)) := by
    apply continuous_sigma
    intro p
    exact (T.cellMap_embedding (.inr (.inl p))).continuous.comp
      (continuous_id.prodMk continuous_const)
  change Continuous (fun q : BottomBoundaryCells (F:=F) (c:=c) =>
    (T.allCellMap (bottomBoundaryCellInclusion (T:=T) q)).val.1)
  exact continuous_fst.comp (continuous_subtype_val.comp h1)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The new zero-time cell map is injective; this reuses the original
`allCellMap_injective` and needs no new chart separation. -/
theorem bottomBoundaryCellMap_injective :
    Injective (bottomBoundaryCellMap (F:=F) (c:=c) (T:=T)) := by
  rintro ⟨p,u⟩ ⟨p',u'⟩ h
  have hb : T.allCellMap (bottomBoundaryCellInclusion (T:=T) ⟨p,u⟩) =
      T.allCellMap (bottomBoundaryCellInclusion (T:=T) ⟨p',u'⟩) := by
    rw [← bottom_bottomBoundaryCellMap (T:=T) ⟨p,u⟩,
      ← bottom_bottomBoundaryCellMap (T:=T) ⟨p',u'⟩, h]
  have hc := T.allCellMap_injective hb
  have hp : p = p' := Sum.inl.inj (Sum.inr.inj (congrArg Sigma.fst hc))
  subst hp
  have hu : u = u' := by
    have hpair : (u, (0:unitInterval)) = (u', 0) := by
      change T.cellMap (.inr (.inl p)) (u,0) =
        T.cellMap (.inr (.inl p)) (u',0) at hb
      exact (T.cellMap_embedding (.inr (.inl p))).injective hb
    exact (Prod.mk.inj hpair).1
  subst hu
  rfl

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The literal original `f₀` is continuous; it is the original `g` composed
with the original bottom inclusion, so no extra smoothness is assumed. -/
theorem continuous_f₀_of_hbottom
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g) :
    Continuous f₀ := by
  have h : f₀ = fun x => g (bottom (U:Set P) x) :=
    funext fun x => (hbottom x).symm
  rw [h]
  exact hg.comp (ProperCobordism.bottom (U:Set P)).continuous

/-- The genuine original bottom adjunction quotient maps onto the literal
original lower/cell union in `P`, with the actual lower and cell copies. -/
noncomputable def bottomBoundaryUnionHomeomorph
    (T : CutFamily F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g) :
    bottomBoundaryAdjunction (T:=T) hbottom ≃ₜ
      {y : P // y ∈ bottomBoundaryLower (T:=T) ∪
        range (bottomBoundaryCellMap (T:=T))} :=
  adjunctionHomeomorphUnionImage
    (bottomBoundaryFaceInclusion (F:=F) (c:=c))
    (bottomBoundaryAttaching (T:=T) hbottom)
    (bottomBoundaryCellMap (T:=T))
    (fun _ => rfl)
    (bottomBoundaryCellMap_injective (T:=T))
    (continuous_bottomBoundaryCellMap (T:=T))
    (fun q hq => ⟨⟨q,(bottomBoundaryCellMap_lower_iff (T:=T) hbottom q).mp hq⟩, rfl⟩)
    (isClosed_le (continuous_f₀_of_hbottom (U:=U) hbottom hg) continuous_const)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The actual lower-copy value in the original bottom quotient. -/
theorem bottomBoundaryUnionHomeomorph_lower
    (T : CutFamily F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (x : bottomBoundaryLower (T:=T)) :
    (bottomBoundaryUnionHomeomorph (T:=T) hbottom hg
      (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=T) hbottom) x)).val = x.val := by
  exact congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower
    (bottomBoundaryFaceInclusion (F:=F) (c:=c))
    (bottomBoundaryAttaching (T:=T) hbottom)
    (bottomBoundaryCellMap (T:=T))
    (fun _ => rfl)
    (bottomBoundaryCellMap_injective (T:=T))
    (continuous_bottomBoundaryCellMap (T:=T))
    (fun q hq => ⟨⟨q,(bottomBoundaryCellMap_lower_iff (T:=T) hbottom q).mp hq⟩, rfl⟩)
    (isClosed_le (continuous_f₀_of_hbottom (U:=U) hbottom hg) continuous_const) x)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The actual whole-cell-copy value in the original bottom quotient. -/
theorem bottomBoundaryUnionHomeomorph_cell
    (T : CutFamily F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (q : BottomBoundaryCells (F:=F) (c:=c)) :
    (bottomBoundaryUnionHomeomorph (T:=T) hbottom hg
      (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
        (bottomBoundaryAttaching (T:=T) hbottom) q)).val =
      bottomBoundaryCellMap (T:=T) q := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Exact lower/whole-cell trace of the original bottom quotient through its
literal union homeomorphism. -/
theorem bottomBoundaryUnionHomeomorph_trace
    (T : CutFamily F c η)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g)
    (Q : Set P) (z : bottomBoundaryAdjunction (T:=T) hbottom) :
    (bottomBoundaryUnionHomeomorph (T:=T) hbottom hg z).val ∈ Q ↔
      (∃x : bottomBoundaryLower (T:=T), x.val ∈ Q ∧
        z = adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
          (bottomBoundaryAttaching (T:=T) hbottom) x) ∨
      (∃q : BottomBoundaryCells (F:=F) (c:=c), bottomBoundaryCellMap (T:=T) q ∈ Q ∧
        z = adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
          (bottomBoundaryAttaching (T:=T) hbottom) q) := by
  constructor
  · intro hz
    obtain ⟨q,rfl⟩ := Quot.exists_rep z
    rcases q with q|x
    · exact Or.inr ⟨q,hz,rfl⟩
    · exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨q,hq,rfl⟩)
    · simpa only [bottomBoundaryUnionHomeomorph_lower] using hx
    · simpa only [bottomBoundaryUnionHomeomorph_cell] using hq

/-- The original bottom embedding identifies the literal lower/cell union in
`P` with its actual image in the original capped cylinder. -/
noncomputable def bottomBoundaryEmbedHomeomorph
    (T : CutFamily F c η) :
    {y : P // y ∈ bottomBoundaryLower (T:=T) ∪
      range (bottomBoundaryCellMap (T:=T))} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        w ∈ range (bottom (U:Set P)) ∧
        w.val.1 ∈ bottomBoundaryLower (T:=T) ∪
          range (bottomBoundaryCellMap (T:=T))} :=
  ((originalBottomEndHomeomorph (U:=U)).subtype
      (p := fun y : P => y ∈ bottomBoundaryLower (T:=T) ∪
        range (bottomBoundaryCellMap (T:=T)))
      (q := fun w : Set.range (bottom (U:Set P)) =>
        w.val.val.1 ∈ bottomBoundaryLower (T:=T) ∪
          range (bottomBoundaryCellMap (T:=T)))
      (fun y => by rw [originalBottomEndHomeomorph_apply]; rfl)).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) => w ∈ range (bottom (U:Set P)))
      (fun w => w.val.1 ∈ bottomBoundaryLower (T:=T) ∪
        range (bottomBoundaryCellMap (T:=T))))

/-- The literal bottom trace of the original adjunction, as an actual subspace
of the original whole adjunction. -/
noncomputable def bottomBoundaryTraceUnionHomeomorph
    (A : JointRoundings F c ρ) (hg : Continuous g) :
    {z : A.cut.adjunction // originalBottomTrace A z} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
        w ∈ range (bottom (U:Set P))} :=
  ((A.cut.unionHomeomorph hg).subtype
      (p := fun z => originalBottomTrace A z)
      (q := fun w : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set
        (CappedCylinder (U:Set P))) => w.val ∈ range (bottom (U:Set P)))
      (fun z => (A.cut.unionHomeomorph_trace hg (range (bottom (U:Set P))) z).symm)).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) =>
        w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap))
      (fun w => w ∈ range (bottom (U:Set P))))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Exact set identity: the original-bottom part of the original lower/cell
union is precisely the original bottom image of the literal four-dimensional
bottom boundary-cell union.  The cell direction uses only the already-proved
original zero-time classification. -/
theorem bottomBoundaryUnion_eq
    (A : JointRoundings F c ρ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) :
    {w : CappedCylinder (U:Set P) |
      w ∈ range (bottom (U:Set P)) ∧
      w.val.1 ∈ bottomBoundaryLower (T:=A.cut) ∪
        range (bottomBoundaryCellMap (T:=A.cut))} =
    {w : CappedCylinder (U:Set P) |
      w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
      w ∈ range (bottom (U:Set P))} := by
  ext w
  constructor
  · rintro ⟨hw, hU | hc⟩
    · obtain ⟨y,rfl⟩ := hw
      refine ⟨Or.inl ?_, ⟨y,rfl⟩⟩
      change g (bottom (U:Set P) y) ≤ c-A.cut.δ
      rw [hbottom y]
      exact hU
    · obtain ⟨y,rfl⟩ := hw
      obtain ⟨q,hq⟩ := hc
      refine ⟨Or.inr ⟨bottomBoundaryCellInclusion (T:=A.cut) q, ?_⟩, ⟨y,rfl⟩⟩
      have hb := bottom_bottomBoundaryCellMap (T:=A.cut) q
      rw [hq] at hb
      exact hb.symm
  · rintro ⟨hunion, hw⟩
    obtain ⟨y,rfl⟩ := hw
    rcases hunion with hlow | hcell
    · refine ⟨⟨y,rfl⟩, Or.inl ?_⟩
      change f₀ y ≤ c-A.cut.δ
      rw [← hbottom y]
      exact hlow
    · obtain ⟨q,hq⟩ := hcell
      change A.cut.allCellMap q = bottom (U:Set P) y at hq
      rcases q with ⟨i,u⟩
      rcases i with p | (p | p)
      · exact False.elim (A.cut.interior_cell_avoids_ends p u
          (Or.inl ⟨y,hq.symm⟩))
      · refine ⟨⟨y,rfl⟩, Or.inr ?_⟩
        have hmem : A.cut.cellMap (.inr (.inl p)) u ∈ range (bottom (U:Set P)) :=
          ⟨y,hq.symm⟩
        have hzero : u.2=0 := (A.cut.bottom_cell_mem_bottom_iff p u).mp hmem
        have hu : u = (u.1, (0:unitInterval)) := Prod.ext rfl hzero
        rw [hu] at hq
        refine ⟨⟨p,u.1⟩, ?_⟩
        have hb := bottom_bottomBoundaryCellMap (T:=A.cut) ⟨p, u.1⟩
        exact (isEmbedding_originalBottom (U:=U)).injective (hb.trans hq)
      · exact False.elim (A.cut.top_cell_not_bottom p u ⟨y,hq.symm⟩)

/-- CP1: the ORIGINAL four-dimensional bottom boundary-cell adjunction is
genuinely homeomorphic to the literal original bottom trace of the whole
original adjunction, with no desired homeomorphism assumed as input. -/
noncomputable def bottomBoundaryAdjunctionHomeomorph
    (A : JointRoundings F c ρ)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x) (hg : Continuous g) :
    bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
      {z : A.cut.adjunction // originalBottomTrace A z} :=
  (bottomBoundaryUnionHomeomorph (T:=A.cut) hbottom hg).trans
    ((bottomBoundaryEmbedHomeomorph (T:=A.cut)).trans
      ((Homeomorph.setCongr (bottomBoundaryUnion_eq A hbottom)).trans
        (bottomBoundaryTraceUnionHomeomorph A hg).symm))

end Poincare4D.ActualAllStrataPairPasting
