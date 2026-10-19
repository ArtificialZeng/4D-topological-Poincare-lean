import OriginalAllCellAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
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

/-- Literal bottom trace of the actual DS080 adjunction: a point is on the
original bottom end exactly when it is the lower-copy of an original lower
point lying on the bottom end, or the cell-copy of an entire original cell
lying on the bottom end.  Both the original lower and whole-cell
contributions are retained; no trace hypothesis is added. -/
def originalBottomTrace (A : JointRoundings F c ρ) (z : A.cut.adjunction) : Prop :=
  (∃ x : A.cut.lowerSet,
    x.val ∈ Set.range (ProperCobordism.bottom (U : Set P)) ∧
    z = A.cut.lowerCopy x) ∨
  (∃ q : A.cut.cells,
    A.cut.allCellMap q ∈ Set.range (ProperCobordism.bottom (U : Set P)) ∧
    z = A.cut.cellCopy q)

/-- Literal top trace of the actual DS080 adjunction, retaining the original
lower and entire original cell contributions. -/
def originalTopTrace (A : JointRoundings F c ρ) (z : A.cut.adjunction) : Prop :=
  (∃ x : A.cut.lowerSet,
    x.val ∈ Set.range (ProperCobordism.top (U : Set P)) ∧
    z = A.cut.lowerCopy x) ∨
  (∃ q : A.cut.cells,
    A.cut.allCellMap q ∈ Set.range (ProperCobordism.top (U : Set P)) ∧
    z = A.cut.cellCopy q)

/-- A nested subtype `{x : {w // p w} // q x.val}` is homeomorphic to the
conjunction subtype `{w // p w ∧ q w}` by the identity on the underlying
point.  This is the actual set-theoretic regrouping used for the endpoint
restrictions; it is not an extra geometric hypothesis. -/
noncomputable def subtypeInterHomeomorph {W : Type} [TopologicalSpace W]
    (p q : W → Prop) :
    {w : {w : W // p w} // q w.val} ≃ₜ {w : W // p w ∧ q w} where
  toFun w := ⟨w.val.val, w.val.property, w.property⟩
  invFun w := ⟨⟨w.val, w.property.1⟩, w.property.2⟩
  left_inv w := rfl
  right_inv w := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Commutation of the two conjuncts in a subtype, as a genuine
homeomorphism of the underlying subtype spaces. -/
noncomputable def subtypeAndCommHomeomorph {W : Type} [TopologicalSpace W]
    (p q : W → Prop) :
    {w : W // p w ∧ q w} ≃ₜ {w : W // q w ∧ p w} :=
  Homeomorph.setCongr (by
    ext w
    exact and_comm)

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The original bottom inclusion `bottom U : P → CappedCylinder U` is an
embedding.  Its composition with `Subtype.val` is the literal product
inclusion `x ↦ (x, 0)`, which is an embedding. -/
theorem isEmbedding_originalBottom :
    IsEmbedding (ProperCobordism.bottom (U : Set P)) := by
  refine (IsEmbedding.of_comp_iff
    (f := (ProperCobordism.bottom (U : Set P) : P → CappedCylinder (U:Set P)))
    (g := (Subtype.val : CappedCylinder (U:Set P) → P × unitInterval))
    IsEmbedding.subtypeVal).mp ?_
  simpa [Function.comp_def, ProperCobordism.bottom] using
    (isEmbedding_prodMkLeft (0 : unitInterval) :
      IsEmbedding (fun x : P => (x, (0 : unitInterval))))

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The original top inclusion `top U : U → CappedCylinder U` is an
embedding.  Its composition with `Subtype.val` is the literal original
inclusion of `U` followed by `x ↦ (x, 1)`, which is an embedding. -/
theorem isEmbedding_originalTop :
    IsEmbedding (ProperCobordism.top (U : Set P)) := by
  refine (IsEmbedding.of_comp_iff
    (f := (ProperCobordism.top (U : Set P) : U → CappedCylinder (U:Set P)))
    (g := (Subtype.val : CappedCylinder (U:Set P) → P × unitInterval))
    IsEmbedding.subtypeVal).mp ?_
  have h : IsEmbedding (((fun x : P => (x, (1 : unitInterval))) ∘
      (Subtype.val : U → P))) :=
    (isEmbedding_prodMkLeft (1 : unitInterval)).comp IsEmbedding.subtypeVal
  simpa [Function.comp_def, ProperCobordism.top] using h

/-- The actual original bottom end, as a homeomorphic copy of `P`. -/
noncomputable def originalBottomEndHomeomorph :
    P ≃ₜ Set.range (ProperCobordism.bottom (U : Set P)) :=
  isEmbedding_originalBottom.toHomeomorph

/-- The actual original top end, as a homeomorphic copy of the original cap
`U`.  This remains valid when `U` is empty. -/
noncomputable def originalTopEndHomeomorph :
    U ≃ₜ Set.range (ProperCobordism.top (U : Set P)) :=
  isEmbedding_originalTop.toHomeomorph

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The bottom end homeomorphism has the literal value `bottom U x`. -/
theorem originalBottomEndHomeomorph_apply (x : P) :
    (originalBottomEndHomeomorph (U:=U) x).val =
      ProperCobordism.bottom (U : Set P) x := by
  simp [originalBottomEndHomeomorph]

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The top end homeomorphism has the literal value `top U x`. -/
theorem originalTopEndHomeomorph_apply (x : U) :
    (originalTopEndHomeomorph (U:=U) x).val =
      ProperCobordism.top (U : Set P) x := by
  simp [originalTopEndHomeomorph]

/-- CP1 for the bottom end: for the SAME actual `A` and the SAME actual
DS080 whole-adjunction comparison `Φ`, the literal original bottom trace
subspace is homeomorphic to the actual sublevel target intersected with the
literal original bottom range.  The only input about the end is the exact
DS080 trace iff; no desired trace homeomorphism is assumed. -/
noncomputable def originalBottomTraceHomeomorph (A : JointRoundings F c ρ)
    (Φ : A.cut.adjunction ≃ₜ
      ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _))
    (hΦ : ∀ z, (Φ z).val ∈ Set.range (ProperCobordism.bottom (U : Set P)) ↔
      originalBottomTrace A z) :
    {z : A.cut.adjunction // originalBottomTrace A z} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        g w ≤ c+A.b/4 ∧
        w ∈ Set.range (ProperCobordism.bottom (U : Set P))} :=
  (Φ.subtype (fun z => (hΦ z).symm)).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) => g w≤c+A.b/4)
      (fun w => w ∈ Set.range (ProperCobordism.bottom (U : Set P))))

/-- CP1 for the top end: the literal original top trace subspace is
homeomorphic to the actual sublevel target intersected with the literal
original top range, using the same actual `Φ` and the exact DS080 trace iff. -/
noncomputable def originalTopTraceHomeomorph (A : JointRoundings F c ρ)
    (Φ : A.cut.adjunction ≃ₜ
      ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _))
    (hΦ : ∀ z, (Φ z).val ∈ Set.range (ProperCobordism.top (U : Set P)) ↔
      originalTopTrace A z) :
    {z : A.cut.adjunction // originalTopTrace A z} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        g w ≤ c+A.b/4 ∧
        w ∈ Set.range (ProperCobordism.top (U : Set P))} :=
  (Φ.subtype (fun z => (hΦ z).symm)).trans
    (subtypeInterHomeomorph
      (fun w : CappedCylinder (U:Set P) => g w≤c+A.b/4)
      (fun w => w ∈ Set.range (ProperCobordism.top (U : Set P))))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual value of the CP1 bottom trace homeomorphism on the underlying
cylinder point: it is the actual DS080 comparison value. -/
theorem originalBottomTraceHomeomorph_apply (A : JointRoundings F c ρ)
    (Φ : A.cut.adjunction ≃ₜ
      ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _))
    (hΦ : ∀ z, (Φ z).val ∈ Set.range (ProperCobordism.bottom (U : Set P)) ↔
      originalBottomTrace A z)
    (z : {z : A.cut.adjunction // originalBottomTrace A z}) :
    (originalBottomTraceHomeomorph A Φ hΦ z).val = (Φ z.val).val := by
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual value of the CP1 top trace homeomorphism on the underlying
cylinder point: it is the actual DS080 comparison value. -/
theorem originalTopTraceHomeomorph_apply (A : JointRoundings F c ρ)
    (Φ : A.cut.adjunction ≃ₜ
      ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _))
    (hΦ : ∀ z, (Φ z).val ∈ Set.range (ProperCobordism.top (U : Set P)) ↔
      originalTopTrace A z)
    (z : {z : A.cut.adjunction // originalTopTrace A z}) :
    (originalTopTraceHomeomorph A Φ hΦ z).val = (Φ z.val).val := by
  rfl

/-- CP2 for the bottom end: using the ORIGINAL identity
`g (bottom U x) = f₀ x`, the bottom-intersected actual sublevel target is
homeomorphic to the literal original `f₀` sublevel `{x // f₀ x ≤ c+A.b/4}`.
The homeomorphism is the actual bottom end homeomorphism, restricted to the
sublevel, followed only by subtype regrouping and conjunction commutation. -/
noncomputable def originalBottomSublevelHomeomorph (A : JointRoundings F c ρ)
    (hbottom : ∀ x : P, g (ProperCobordism.bottom (U : Set P) x) = f₀ x) :
    {x : P // f₀ x ≤ c+A.b/4} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        g w ≤ c+A.b/4 ∧
        w ∈ Set.range (ProperCobordism.bottom (U : Set P))} :=
  ((originalBottomEndHomeomorph (U:=U)).subtype
      (fun x => by rw [originalBottomEndHomeomorph_apply, hbottom])).trans
    ((subtypeInterHomeomorph
        (fun w : CappedCylinder (U:Set P) =>
          w ∈ Set.range (ProperCobordism.bottom (U : Set P)))
        (fun w => g w≤c+A.b/4)).trans
      (subtypeAndCommHomeomorph
        (fun w : CappedCylinder (U:Set P) =>
          w ∈ Set.range (ProperCobordism.bottom (U : Set P)))
        (fun w => g w≤c+A.b/4)))

/-- CP2 for the top end: using the ORIGINAL identity
`g (top U x) = f₁ x`, the top-intersected actual sublevel target is
homeomorphic to the literal original `f₁` sublevel `{x // f₁ x ≤ c+A.b/4}`.
`U = ∅` is covered by the same construction. -/
noncomputable def originalTopSublevelHomeomorph (A : JointRoundings F c ρ)
    (htop : ∀ x : U, g (ProperCobordism.top (U : Set P) x) = f₁ x) :
    {x : U // f₁ x ≤ c+A.b/4} ≃ₜ
      {w : CappedCylinder (U:Set P) //
        g w ≤ c+A.b/4 ∧
        w ∈ Set.range (ProperCobordism.top (U : Set P))} :=
  ((originalTopEndHomeomorph (U:=U)).subtype
      (fun x => by rw [originalTopEndHomeomorph_apply, htop])).trans
    ((subtypeInterHomeomorph
        (fun w : CappedCylinder (U:Set P) =>
          w ∈ Set.range (ProperCobordism.top (U : Set P)))
        (fun w => g w≤c+A.b/4)).trans
      (subtypeAndCommHomeomorph
        (fun w : CappedCylinder (U:Set P) =>
          w ∈ Set.range (ProperCobordism.top (U : Set P)))
        (fun w => g w≤c+A.b/4)))

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual value of the CP2 bottom sublevel homeomorphism: it sends an actual
original point `x` to the literal original `bottom U x`. -/
theorem originalBottomSublevelHomeomorph_apply (A : JointRoundings F c ρ)
    (hbottom : ∀ x : P, g (ProperCobordism.bottom (U : Set P) x) = f₀ x)
    (x : {x : P // f₀ x ≤ c+A.b/4}) :
    (originalBottomSublevelHomeomorph A hbottom x).val =
      ProperCobordism.bottom (U : Set P) x.val := by
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual value of the CP2 top sublevel homeomorphism: it sends an actual
original cap point `x` to the literal original `top U x`. -/
theorem originalTopSublevelHomeomorph_apply (A : JointRoundings F c ρ)
    (htop : ∀ x : U, g (ProperCobordism.top (U : Set P) x) = f₁ x)
    (x : {x : U // f₁ x ≤ c+A.b/4}) :
    (originalTopSublevelHomeomorph A htop x).val =
      ProperCobordism.top (U : Set P) x.val := by
  rfl

/-- CP3: one actual `JointRoundings` `A`, one actual ambient end-preserving
`E` and one actual whole-adjunction upper comparison `Φ` are selected once by
DS080.  On that SAME data, both literal original trace restrictions are
identified with the literal original `f₀` and `f₁` upper sublevels, with the
exact forward and inverse point formulas and the retained DS080 lower-copy and
whole-cell-copy values.  No desired `Φ`, trace preservation, endpoint
homeomorphism or product is an input. -/
theorem exists_originalAdjunction_end_restrictions
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
        ∃Φ : A.cut.adjunction ≃ₜ
          ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _),
          ∃eB : {z : A.cut.adjunction // originalBottomTrace A z} ≃ₜ
            {x : P // f₀ x≤c+A.b/4},
          ∃eT : {z : A.cut.adjunction // originalTopTrace A z} ≃ₜ
            {x : U // f₁ x≤c+A.b/4},
          (∀z, (Φ z).val =
            E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) :
              CappedCylinder (U:Set P))) ∧
          (∀x : A.cut.lowerSet, (Φ (A.cut.lowerCopy x)).val =
            E (allStrataPastingHomeomorph A
              (⟨x.val, Or.inl x.property⟩ : allAttachmentSource A) :
              CappedCylinder (U:Set P))) ∧
          (∀q : A.cut.cells, (Φ (A.cut.cellCopy q)).val =
            E (allStrataPastingHomeomorph A
              (⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩ : allAttachmentSource A) :
              CappedCylinder (U:Set P))) ∧
          (∀z, (Φ z).val∈range (bottom (U:Set P)) ↔ originalBottomTrace A z) ∧
          (∀z, (Φ z).val∈range (top (U:Set P)) ↔ originalTopTrace A z) ∧
          (∀z : {z : A.cut.adjunction // originalBottomTrace A z},
            bottom (U:Set P) ((eB z).val) = (Φ z.val).val) ∧
          (∀z : {z : A.cut.adjunction // originalTopTrace A z},
            top (U:Set P) ((eT z).val) = (Φ z.val).val) ∧
          (∀x : {x : P // f₀ x≤c+A.b/4},
            (Φ ((eB.symm x).val)).val = bottom (U:Set P) x.val) ∧
          (∀x : {x : U // f₁ x≤c+A.b/4},
            (Φ ((eT.symm x).val)).val = top (U:Set P) x.val) := by
  obtain ⟨ρ,hρ,hρη,A,E,Φ,he,hlow,hcell,hbot,htopTrace⟩ :=
    exists_originalAdjunction_upper_comparison (F:=F) hends c hc η hη
      hg hsub hbottom htop
  let hB : ∀z, (Φ z).val∈range (bottom (U:Set P)) ↔ originalBottomTrace A z :=
    fun z => by
      dsimp only [originalBottomTrace]
      exact hbot z
  let hT : ∀z, (Φ z).val∈range (top (U:Set P)) ↔ originalTopTrace A z :=
    fun z => by
      dsimp only [originalTopTrace]
      exact htopTrace z
  let B := originalBottomTraceHomeomorph (A:=A) Φ hB
  let T := originalTopTraceHomeomorph (A:=A) Φ hT
  let FB := originalBottomSublevelHomeomorph (A:=A) hbottom
  let FT := originalTopSublevelHomeomorph (A:=A) htop
  let eB := B.trans FB.symm
  let eT := T.trans FT.symm
  have hBapp : ∀z : {z : A.cut.adjunction // originalBottomTrace A z},
      (B z).val = (Φ z.val).val :=
    fun z => originalBottomTraceHomeomorph_apply A Φ hB z
  have hTapp : ∀z : {z : A.cut.adjunction // originalTopTrace A z},
      (T z).val = (Φ z.val).val :=
    fun z => originalTopTraceHomeomorph_apply A Φ hT z
  have hFBapp : ∀x : {x : P // f₀ x≤c+A.b/4},
      (FB x).val = bottom (U:Set P) x.val :=
    fun x => originalBottomSublevelHomeomorph_apply A hbottom x
  have hFTapp : ∀x : {x : U // f₁ x≤c+A.b/4},
      (FT x).val = top (U:Set P) x.val :=
    fun x => originalTopSublevelHomeomorph_apply A htop x
  refine ⟨ρ,hρ,hρη,A,E,Φ,eB,eT,he,hlow,hcell,hB,hT,?_,?_,?_,?_⟩
  · intro z
    have hFB : FB (eB z) = B z := by
      simp [eB]
    calc bottom (U:Set P) ((eB z).val)
        = (FB (eB z)).val := (hFBapp (eB z)).symm
      _ = (B z).val := by rw [hFB]
      _ = (Φ z.val).val := hBapp z
  · intro z
    have hFT : FT (eT z) = T z := by
      simp [eT]
    calc top (U:Set P) ((eT z).val)
        = (FT (eT z)).val := (hFTapp (eT z)).symm
      _ = (T z).val := by rw [hFT]
      _ = (Φ z.val).val := hTapp z
  · intro x
    have hBF : B (eB.symm x) = FB x := by
      simp [eB]
    calc (Φ ((eB.symm x).val)).val
        = (B (eB.symm x)).val := (hBapp (eB.symm x)).symm
      _ = (FB x).val := by rw [hBF]
      _ = bottom (U:Set P) x.val := hFBapp x
  · intro x
    have hTF : T (eT.symm x) = FT x := by
      simp [eT]
    calc (Φ ((eT.symm x).val)).val
        = (T (eT.symm x)).val := (hTapp (eT.symm x)).symm
      _ = (FT x).val := by rw [hTF]
      _ = top (U:Set P) x.val := hFTapp x

end Poincare4D.ActualAllStrataPairPasting
