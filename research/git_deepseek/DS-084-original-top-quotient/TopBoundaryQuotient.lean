import TopBoundaryData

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

omit [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- The literal original `f₁` is continuous; it is the original `g` composed
with the original top inclusion, so no extra smoothness is assumed. -/
theorem continuous_f₁_of_htop
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g) :
    Continuous f₁ := by
  have h : f₁ = fun x => g (top (U:Set P) x) :=
    funext fun x => (htop x).symm
  rw [h]
  exact hg.comp (top (U:Set P)).continuous

/-- The actual original top attaching map into the literal original lower cut
inside `U`. -/
def topBoundaryAttaching
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (q : topBoundaryFace (F:=F) (c:=c)) :
    topBoundaryLower (F:=F) (c:=c) (T:=T) :=
  ⟨topBoundaryCellMap (T:=T) q.val,
    (topBoundaryCellMap_lower_iff (T:=T) htop q.val).mpr q.property⟩

/-- The actual source inclusion of the original top attaching faces. -/
abbrev topBoundaryFaceInclusion :
    topBoundaryFace (F:=F) (c:=c) → TopBoundaryCells (F:=F) (c:=c) :=
  Subtype.val

/-- The actual source quotient of the original four-dimensional top boundary
cells. -/
abbrev topBoundaryAdjunction
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :=
  AdjunctionSpace (topBoundaryFaceInclusion (F:=F) (c:=c))
    (topBoundaryAttaching (T:=T) htop)

/-- The genuine original top adjunction quotient maps onto the literal
original `f₁` lower/cell union inside the original cap `U`, with the actual
lower and cell copies. -/
noncomputable def topBoundaryUnionHomeomorph
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g) :
    topBoundaryAdjunction (T:=T) htop ≃ₜ
      {y : U // y ∈ topBoundaryLower (T:=T) ∪
        range (topBoundaryCellMap (T:=T))} :=
  adjunctionHomeomorphUnionImage
    (topBoundaryFaceInclusion (F:=F) (c:=c))
    (topBoundaryAttaching (T:=T) htop)
    (topBoundaryCellMap (T:=T))
    (fun _ => rfl)
    (topBoundaryCellMap_injective (T:=T))
    (continuous_topBoundaryCellMap (T:=T))
    (fun q hq => ⟨⟨q,(topBoundaryCellMap_lower_iff (T:=T) htop q).mp hq⟩, rfl⟩)
    (isClosed_le (continuous_f₁_of_htop (U:=U) htop hg) continuous_const)

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- The actual lower-copy value in the original top quotient. -/
theorem topBoundaryUnionHomeomorph_lower
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (x : topBoundaryLower (T:=T)) :
    (topBoundaryUnionHomeomorph (T:=T) htop hg
      (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=T) htop) x)).val = x.val := by
  exact congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower
    (topBoundaryFaceInclusion (F:=F) (c:=c))
    (topBoundaryAttaching (T:=T) htop)
    (topBoundaryCellMap (T:=T))
    (fun _ => rfl)
    (topBoundaryCellMap_injective (T:=T))
    (continuous_topBoundaryCellMap (T:=T))
    (fun q hq => ⟨⟨q,(topBoundaryCellMap_lower_iff (T:=T) htop q).mp hq⟩, rfl⟩)
    (isClosed_le (continuous_f₁_of_htop (U:=U) htop hg) continuous_const) x)

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- The actual whole-cell-copy value in the original top quotient. -/
theorem topBoundaryUnionHomeomorph_cell
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (q : TopBoundaryCells (F:=F) (c:=c)) :
    (topBoundaryUnionHomeomorph (T:=T) htop hg
      (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=T) htop) q)).val =
      topBoundaryCellMap (T:=T) q := rfl

/-- The original top embedding identifies the literal lower/cell union in `U`
with its actual image on the original top end inside the capped cylinder. -/
noncomputable def topBoundaryEmbedHomeomorph
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    {y : U // y ∈ topBoundaryLower (T:=T) ∪
      range (topBoundaryCellMap (T:=T))} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        w ∈ Set.range (ProperCobordism.top (U:Set P)) ∧
        (g w ≤ c-T.δ ∨
          w ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
            T.allCellMap (topBoundaryCellInclusion (T:=T) q)))} :=
  ((originalTopEndHomeomorph (U:=U)).subtype
      (p := fun y : U => y ∈ topBoundaryLower (T:=T) ∪
        range (topBoundaryCellMap (T:=T)))
      (q := fun w : Set.range (ProperCobordism.top (U:Set P)) =>
        g w.val ≤ c-T.δ ∨
        w.val ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
          T.allCellMap (topBoundaryCellInclusion (T:=T) q)))
      (fun y => by
        constructor
        · rintro (hy | ⟨r,hr⟩)
          · refine Or.inl ?_
            have h1 : g ((originalTopEndHomeomorph (U:=U) y).val) = f₁ y := by
              rw [originalTopEndHomeomorph_apply, htop]
            rw [h1]
            exact hy
          · refine Or.inr ⟨r, ?_⟩
            rw [originalTopEndHomeomorph_apply, ← hr, top_topBoundaryCellMap]
        · rintro (hy | ⟨r,hr⟩)
          · refine Or.inl ?_
            have h1 : g ((originalTopEndHomeomorph (U:=U) y).val) = f₁ y := by
              rw [originalTopEndHomeomorph_apply, htop]
            rw [h1] at hy
            exact hy
          · refine Or.inr ⟨r, ?_⟩
            have h1 : (originalTopEndHomeomorph (U:=U) y).val =
                top (U:Set P) y := originalTopEndHomeomorph_apply y
            rw [h1] at hr
            exact ((isEmbedding_originalTop (U:=U)).injective
              (hr.symm.trans ((top_topBoundaryCellMap (T:=T) r).symm))).symm)
      ).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) =>
        w ∈ Set.range (ProperCobordism.top (U:Set P)))
      (fun w => g w ≤ c-T.δ ∨
        w ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
          T.allCellMap (topBoundaryCellInclusion (T:=T) q))))

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- Exact set identity: the original-top part of the original lower/cell union
is precisely the original top image of the literal four-dimensional top
boundary-cell union.  The cell direction uses only the already-proved original
top zero-time classification. -/
theorem topBoundaryUnion_eq
    (A : JointRoundings F c ρ) :
    {w : CappedCylinder (U:Set P) |
      w ∈ Set.range (ProperCobordism.top (U:Set P)) ∧
      (g w ≤ c-A.cut.δ ∨
        w ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
          A.cut.allCellMap (topBoundaryCellInclusion (T:=A.cut) q)))} =
    {w : CappedCylinder (U:Set P) |
      w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
      w ∈ Set.range (ProperCobordism.top (U:Set P))} := by
  ext w
  constructor
  · rintro ⟨⟨y,rfl⟩, hlow | hcell⟩
    · refine ⟨Or.inl ?_, ⟨y,rfl⟩⟩
      change g (top (U:Set P) y) ≤ c-A.cut.δ
      exact hlow
    · obtain ⟨q,hq⟩ := hcell
      refine ⟨Or.inr ⟨topBoundaryCellInclusion (T:=A.cut) q, hq⟩, ⟨y,rfl⟩⟩
  · rintro ⟨hunion, ⟨y,rfl⟩⟩
    rcases hunion with hlow | hcell
    · refine ⟨⟨y,rfl⟩, Or.inl ?_⟩
      change g (top (U:Set P) y) ≤ c-A.cut.δ at hlow
      exact hlow
    · obtain ⟨q,hq⟩ := hcell
      rcases q with ⟨i,u⟩
      rcases i with p | (p | p)
      · have hmem : A.cut.cellMap (.inl p) u ∈
            Set.range (ProperCobordism.top (U:Set P)) := ⟨y, hq.symm⟩
        exact False.elim ((A.cut.interior_cell_avoids_ends p u) (Or.inr hmem))
      · have hmem : A.cut.cellMap (.inr (.inl p)) u ∈
            Set.range (ProperCobordism.top (U:Set P)) := ⟨y, hq.symm⟩
        exact False.elim ((A.cut.bottom_cell_not_top p u) hmem)
      · have hmem : A.cut.cellMap (.inr (.inr p)) u ∈
            Set.range (ProperCobordism.top (U:Set P)) := ⟨y, hq.symm⟩
        have hzero : u.2 = 0 := (A.cut.top_cell_mem_top_iff p u).mp hmem
        have hu : u = (u.1, (0:unitInterval)) := Prod.ext rfl hzero
        rw [hu] at hq
        exact ⟨⟨y,rfl⟩, Or.inr ⟨⟨p,u.1⟩, hq⟩⟩

/-- The literal top trace of the original adjunction, as an actual subspace of
the original whole adjunction, identified with the top part of the literal
lower/cell union in the capped cylinder. -/
noncomputable def topBoundaryTraceUnionHomeomorph
    (A : JointRoundings F c ρ) (hg : Continuous g) :
    {z : A.cut.adjunction // originalTopTrace A z} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
        w ∈ Set.range (ProperCobordism.top (U:Set P))} :=
  ((A.cut.unionHomeomorph hg).subtype
      (p := fun z => originalTopTrace A z)
      (q := fun w : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set
        (CappedCylinder (U:Set P))) => w.val ∈
        Set.range (ProperCobordism.top (U:Set P)))
      (fun z => (A.cut.unionHomeomorph_trace hg
        (Set.range (ProperCobordism.top (U:Set P))) z).symm)).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) =>
        w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap))
      (fun w => w ∈ Set.range (ProperCobordism.top (U:Set P))))

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P] in
/-- The top-embedding stage keeps the literal original cap point: its value is
the actual original top inclusion of the underlying original point. -/
theorem topBoundaryEmbedHomeomorph_apply
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (y : {y : U // y ∈ topBoundaryLower (T:=T) ∪
      range (topBoundaryCellMap (T:=T))}) :
    (topBoundaryEmbedHomeomorph (T:=T) htop y).val =
      top (U:Set P) y.val := by
  have h := originalTopEndHomeomorph_apply (U:=U) y.val
  simpa [topBoundaryEmbedHomeomorph, subtypeInterHomeomorph] using h

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- The trace-union stage is literally the restriction of the actual original
union homeomorphism, so its underlying cylinder value is that union value. -/
theorem topBoundaryTraceUnionHomeomorph_val
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (z : {z : A.cut.adjunction // originalTopTrace A z}) :
    (topBoundaryTraceUnionHomeomorph A hg z).val =
      (A.cut.unionHomeomorph hg z.val).val := rfl

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- Inverse value of the trace-union stage: applying the actual original union
homeomorphism to the underlying point of the inverse trace map returns the
literal trace-restricted cylinder point. -/
theorem topBoundaryTraceUnionHomeomorph_symm_union
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (w : {w : CappedCylinder (U:Set P) //
      w ∈ (A.cut.lowerSet ∪ range A.cut.allCellMap) ∧
      w ∈ Set.range (ProperCobordism.top (U:Set P))}) :
    (A.cut.unionHomeomorph hg
      ((topBoundaryTraceUnionHomeomorph A hg).symm w).val).val = w.val := by
  have h := congrArg Subtype.val
    (Homeomorph.apply_symm_apply (topBoundaryTraceUnionHomeomorph A hg) w)
  rwa [topBoundaryTraceUnionHomeomorph_val] at h

/-- CP1 for the TOP boundary: the ORIGINAL four-dimensional top boundary-cell
adjunction is genuinely homeomorphic to the literal original top trace of the
whole original adjunction, with no desired homeomorphism assumed as input and
no nonemptiness of `U`. -/
noncomputable def topBoundaryAdjunctionHomeomorph
    (A : JointRoundings F c ρ)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g) :
    topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
      {z : A.cut.adjunction // originalTopTrace A z} :=
  (topBoundaryUnionHomeomorph (T:=A.cut) htop hg).trans
    ((topBoundaryEmbedHomeomorph (T:=A.cut) htop).trans
      ((Homeomorph.setCongr (topBoundaryUnion_eq A)).trans
        (topBoundaryTraceUnionHomeomorph A hg).symm))

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- The complete composite top-boundary homeomorphism has the literal original
union value `top U` of the first-stage real point.  This is the actual value
through all four construction stages, not only the first. -/
theorem topBoundaryAdjunctionHomeomorph_union_val
    (A : JointRoundings F c ρ)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (z : topBoundaryAdjunction (T:=A.cut) htop) :
    (A.cut.unionHomeomorph hg
      ((topBoundaryAdjunctionHomeomorph A htop hg z).val)).val =
      top (U:Set P)
        ((topBoundaryUnionHomeomorph (T:=A.cut) htop hg z).val) := by
  rw [topBoundaryAdjunctionHomeomorph]
  simp only [Homeomorph.trans_apply]
  rw [topBoundaryTraceUnionHomeomorph_symm_union]
  exact topBoundaryEmbedHomeomorph_apply (T:=A.cut) htop _

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- CP1, complete composite lower-copy formula: the genuine top boundary
adjunction homeomorphism sends the literal lower copy to the actual original
adjunction lower copy of the original top point. -/
theorem topBoundaryAdjunctionHomeomorph_lower
    (A : JointRoundings F c ρ)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (x : topBoundaryLower (T:=A.cut)) :
    (topBoundaryAdjunctionHomeomorph A htop hg
      (adjunctionLower (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=A.cut) htop) x)).val =
      A.cut.lowerCopy ⟨top (U:Set P) x.val, by
        change g (top (U:Set P) x.val) ≤ c-A.cut.δ
        rw [htop]
        exact x.property⟩ := by
  refine (A.cut.unionHomeomorph hg).injective ?_
  apply Subtype.ext
  rw [topBoundaryAdjunctionHomeomorph_union_val]
  rw [A.cut.unionHomeomorph_lower]
  rw [topBoundaryUnionHomeomorph_lower]

omit [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] in
/-- CP1, complete composite whole-cell-copy formula: the genuine top boundary
adjunction homeomorphism sends the literal zero-time cell copy to the actual
original adjunction whole-cell copy of the same original cell. -/
theorem topBoundaryAdjunctionHomeomorph_cell
    (A : JointRoundings F c ρ)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) (hg : Continuous g)
    (q : TopBoundaryCells (F:=F) (c:=c)) :
    (topBoundaryAdjunctionHomeomorph A htop hg
      (adjunctionCell (i:=topBoundaryFaceInclusion (F:=F) (c:=c))
        (topBoundaryAttaching (T:=A.cut) htop) q)).val =
      A.cut.cellCopy (topBoundaryCellInclusion (T:=A.cut) q) := by
  refine (A.cut.unionHomeomorph hg).injective ?_
  apply Subtype.ext
  rw [topBoundaryAdjunctionHomeomorph_union_val]
  rw [A.cut.unionHomeomorph_cell]
  rw [topBoundaryUnionHomeomorph_cell]
  exact top_topBoundaryCellMap (T:=A.cut) q

end Poincare4D.ActualAllStrataPairPasting
