import I4CCollarExcision

/-!
# Unconditional subtraction collar excision leaf (`I4CSubExcision`)

Proves unconditionally (zero hypotheses, standard 3 axioms):
- `i4SubtractionExcision_holds : I4SubtractionExcision U`:
  for any neat `X`, `Y ⊆ X` with compact `frontier Y`, the inclusion
  `(Y, ∂⁻_n Y) ↪ (X, (X \ interior Y) ∪ (X ∩ V_s))` induces a bijection on
  `integralRelativeHomology k` for all `k`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- UNCONDITIONAL LEAF I4-CE3: concrete collar/excision equivalence for subtraction
`H_k(Y, ∂⁻_n Y; ℤ) ≅ H_k(X, trace ∪ (X ∩ V_s); ℤ)`. -/
theorem i4SubtractionExcision_holds : I4SubtractionExcision U := by
  intro n k X Y _NX NY hYX hfrY
  obtain ⟨B⟩ := exists_frontierCollarBuffer Y NY hfrY
  let s := minusSide n
  let YX : Set X := {x : X | x.val ∈ Y}
  let Vbuf : Set X := {x : X | x.val ∈ B.U_buf ∪ sideSet U s}
  have hH_pres_X : ∀ t (w : W U), w ∈ X → B.H (t, w) ∈ X := by
    intro t w hw
    by_cases hwY : w ∈ Y
    · exact hYX (B.H_preserves_tail t w hwY)
    · rw [B.H_fix_compl t w (subset_closure hwY)]
      exact hw
  let HX : C(unitInterval × X, X) :=
    ⟨fun q => ⟨B.H (q.1, q.2.val), hH_pres_X q.1 q.2.val q.2.property⟩,
      (B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let f₁ : C(Y, YX) := ⟨fun y => ⟨⟨y.val, hYX y.property⟩, y.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hm₁ : MapsTo f₁ (minusBoundary n Y) {y : YX | y.val ∈ Vbuf} := by
    rintro y (hf | ⟨-, hs⟩)
    · exact Or.inl (B.compl_subset_buf (by rw [closure_compl]; exact hf.2))
    · exact Or.inr hs
  have hm₂ : MapsTo (singularSubspaceInclusion YX) {y : YX | y.val ∈ Vbuf} Vbuf := fun _ hy => hy
  have hm₃ : MapsTo (ContinuousMap.id X) (traceMinus n X Y) Vbuf := by
    rintro x (⟨-, hni⟩ | ⟨-, hs⟩)
    · exact Or.inl (B.compl_subset_buf (by rw [closure_compl]; exact hni))
    · exact Or.inr hs
  have hsq : integralRelativeHomologyMap k (ContinuousMap.id X) hm₃ ∘
      integralRelativeHomologyMap k (inclSub hYX) (mapsTo_minusBoundary_traceMinus n hYX) =
      integralRelativeHomologyMap k (singularSubspaceInclusion YX) hm₂ ∘
      integralRelativeHomologyMap k f₁ hm₁ := by
    ext a
    change (integralRelativeHomologyMap k (ContinuousMap.id X) hm₃).comp
        (integralRelativeHomologyMap k (inclSub hYX) (mapsTo_minusBoundary_traceMinus n hYX)) a =
      (integralRelativeHomologyMap k (singularSubspaceInclusion YX) hm₂).comp
        (integralRelativeHomologyMap k f₁ hm₁) a
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  have h1 : Bijective (integralRelativeHomologyMap k f₁ hm₁) := by
    let eY : Y ≃ₜ YX :=
      { toFun := f₁
        invFun := fun y => ⟨y.val.val, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := f₁.continuous
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let HY : C(unitInterval × Y, Y) :=
      ⟨fun q => ⟨B.H (q.1, q.2.val), B.H_preserves_tail q.1 q.2.val q.2.property⟩,
        (B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    let BY : Set Y := {y : Y | y.val ∈ B.U_buf ∪ sideSet U s}
    have hsubY : minusBoundary n Y ⊆ BY := fun y hy => hm₁ hy
    obtain ⟨eSubY, heSubY⟩ := homotopyEquiv_of_global_homotopy hsubY HY
      (fun y => Subtype.ext (B.H_zero y.val))
      (fun t y hy => by
        rcases hy with hf | ⟨hyY, hs⟩
        · left; change B.H (t, y.val) ∈ frontier Y
          rw [B.H_fix_compl t y.val (by rw [closure_compl]; exact hf.2)]; exact hf
        · right; exact ⟨B.H_preserves_tail t y.val hyY, (B.H_strata t y.val s).mpr hs⟩)
      (fun t y hy => by
        rcases hy with hb | hs
        · exact Or.inl (B.H_preserves_buf t y.val hb)
        · exact Or.inr ((B.H_strata t y.val s).mpr hs))
      (fun y hy => by
        rcases hy with hb | hs
        · exact Or.inl (B.H_one_tail_buf y.val ⟨y.property, hb⟩)
        · exact Or.inr ⟨B.H_preserves_tail 1 y.val y.property, (B.H_strata 1 y.val s).mpr hs⟩)
    let eBY : (BY : Set Y) ≃ₜ ({y : YX | y.val ∈ Vbuf} : Set YX) :=
      { toFun := fun y => ⟨f₁ y.val, y.property⟩
        invFun := fun y => ⟨⟨y.val.val.val, y.val.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (f₁.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).comp
          continuous_subtype_val).subtype_mk _).subtype_mk _ }
    let eSub : (minusBoundary n Y : Set Y) ≃ₕ ({y : YX | y.val ∈ Vbuf} : Set YX) :=
      eSubY.trans eBY.toHomotopyEquiv
    have heSub : eSub.toFun = singularPairRestriction f₁ hm₁ := by
      apply ContinuousMap.ext; intro y
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change (eSubY.toFun y).val.val = y.val.val
      rw [heSubY]; rfl
    exact integralRelativeHomologyMap_bijective_of_homotopyEquiv f₁ hm₁
      ⟨eY.toHomotopyEquiv, rfl⟩ ⟨eSub, heSub⟩ k
  have h2 : Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion YX) hm₂) := by
    apply integralRelativeHomologyMap_bijective_of_interior_cover YX Vbuf _ k
    ext x
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : x.val ∈ interior Y
    · left
      let O₁ : Set X := {x' : X | x'.val ∈ interior Y}
      have hO₁_open : IsOpen O₁ := isOpen_interior.preimage continuous_subtype_val
      have hO₁_sub : O₁ ⊆ YX := fun x' hx' => interior_subset (s := Y) hx'
      exact interior_maximal hO₁_sub hO₁_open hx
    · right
      let O₂ : Set X := {x' : X | x'.val ∈ B.U_buf}
      have hO₂_open : IsOpen O₂ := B.isOpen_buf.preimage continuous_subtype_val
      have hO₂_sub : O₂ ⊆ Vbuf := fun _ hx' => Or.inl hx'
      exact interior_maximal hO₂_sub hO₂_open (B.compl_subset_buf (by rw [closure_compl]; exact hx))
  have h3 : Bijective (integralRelativeHomologyMap k (ContinuousMap.id X) hm₃) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id X) hm₃
      (homotopyEquiv_id_witness X)
    exact homotopyEquiv_of_global_homotopy hm₃ HX (fun x => Subtype.ext (B.H_zero x.val))
      (fun t x hx => by
        rcases hx with ⟨hxX, hni⟩ | ⟨hxX, hs⟩
        · left
          have hc : x.val ∈ closure Yᶜ := by rw [closure_compl]; exact hni
          change B.H (t, x.val) ∈ X \ interior Y
          rw [B.H_fix_compl t x.val hc]
          exact ⟨hxX, hni⟩
        · right
          exact ⟨hH_pres_X t x.val hxX, (B.H_strata t x.val s).mpr hs⟩)
      (fun t x hx => by
        rcases hx with hb | hs
        · exact Or.inl (B.H_preserves_buf t x.val hb)
        · exact Or.inr ((B.H_strata t x.val s).mpr hs))
      (fun x hx => by
        rcases hx with hb | hs
        · left
          refine ⟨hH_pres_X 1 x.val x.property, ?_⟩
          have hc := B.H_one_buf x.val hb
          rwa [closure_compl] at hc
        · right
          exact ⟨hH_pres_X 1 x.val x.property, (B.H_strata 1 x.val s).mpr hs⟩)
  exact bijective_of_comp_eq_comp hsq h1 h2 h3

/-- Each boundary stratum `V` or `V'` is a strong deformation retract of `W U`. -/
theorem sideSet_homotopyEquiv (R : OriginalRealization U) (s : Side) :
    ∃ e : (sideSet U s : Set (W U)) ≃ₕ W U,
      e.toFun = singularSubspaceInclusion (sideSet U s) := by
  cases s with
  | bottom =>
    let f := singularSubspaceInclusion (sideSet U .bottom)
    let g : C(W U, sideSet U .bottom) :=
      ⟨fun w => ⟨bottom (U : Set P) (R.bottom_retraction w), ⟨R.bottom_retraction w, rfl⟩⟩,
        ((bottom (U : Set P)).continuous.comp R.bottom_retraction.continuous).subtype_mk _⟩
    have hL : g.comp f = ContinuousMap.id _ := by
      apply ContinuousMap.ext; rintro ⟨w, p, rfl⟩
      apply Subtype.ext
      change bottom (U : Set P) (R.bottom_retraction (bottom (U : Set P) p)) = bottom (U : Set P) p
      have hp : R.bottom_retraction (bottom (U : Set P) p) = p :=
        congrArg (fun h : C(P, P) => h p) R.bottom_retracts
      rw [hp]
    have hR : (f.comp g).Homotopic (ContinuousMap.id (W U)) :=
      ⟨R.bottom_deformation.toHomotopy.symm⟩
    exact ⟨⟨f, g, hL ▸ ContinuousMap.Homotopic.refl _, hR⟩, rfl⟩
  | top =>
    let f := singularSubspaceInclusion (sideSet U .top)
    let g : C(W U, sideSet U .top) :=
      ⟨fun w => ⟨top (U : Set P) (R.top_retraction w), ⟨R.top_retraction w, rfl⟩⟩,
        ((top (U : Set P)).continuous.comp R.top_retraction.continuous).subtype_mk _⟩
    have hL : g.comp f = ContinuousMap.id _ := by
      apply ContinuousMap.ext; rintro ⟨w, u, rfl⟩
      apply Subtype.ext
      change top (U : Set P) (R.top_retraction (top (U : Set P) u)) = top (U : Set P) u
      have hu : R.top_retraction (top (U : Set P) u) = u :=
        congrArg (fun h : C(U, U) => h u) R.top_retracts
      rw [hu]
    have hR : (f.comp g).Homotopic (ContinuousMap.id (W U)) :=
      ⟨R.top_deformation.toHomotopy.symm⟩
    exact ⟨⟨f, g, hL ▸ ContinuousMap.Homotopic.refl _, hR⟩, rfl⟩

/-- UNCONDITIONAL LEAF I4-TR: Freedman p. 442 triple commensurability isomorphism
`H_{k+1}(W U, K_X ∪ V_s; ℤ) ≃ₗ[ℤ] H_k(K_X ∪ V_s, V_s; ℤ)`. -/
theorem i4TripleCommensurability_holds (R : OriginalRealization U) :
    I4TripleCommensurability R := by
  intro n k X _N _hK
  let s := minusSide n
  have hsub : ∀ m, Subsingleton (integralRelativeHomology m (sideSet U s)) :=
    fun m => integralRelativeHomology_subsingleton_of_homotopyEquiv (sideSet U s)
      (sideSet_homotopyEquiv R s) m
  have : Subsingleton (integralRelativeHomology (k + 1) (sideSet U s)) := hsub (k + 1)
  have : Subsingleton (integralRelativeHomology k (sideSet U s)) := hsub k
  exact ⟨integralTripleConnectingEquiv (sideSet U s) (complMinus n X) subset_union_right k⟩

/-- Combined Freedman p. 442 commensurability isomorphism:
`H_{k+1}(X, ∂⁻_n X; ℤ) ≃ₗ[ℤ] H_k(K_X, K_X ∩ V_s; ℤ)`. -/
theorem i4Commensurability_holds (R : OriginalRealization U)
    (n k : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (hK : IsCompact (compactCompl X)) :
    Nonempty (integralRelativeHomology (k + 1) (minusBoundary n X) ≃ₗ[ℤ]
      integralRelativeHomology k (compactMinusSide n X)) := by
  let e1 := LinearEquiv.ofBijective _ (i4CollarExcisionTail_holds n (k + 1) X N hK)
  obtain ⟨e2⟩ := i4TripleCommensurability_holds R n k X N hK
  let e3 := (LinearEquiv.ofBijective _ (i4CollarExcisionCompact_holds n k X N hK)).symm
  exact ⟨(e1.trans e2).trans e3⟩

end Poincare4D.H1.Handle.I4C
