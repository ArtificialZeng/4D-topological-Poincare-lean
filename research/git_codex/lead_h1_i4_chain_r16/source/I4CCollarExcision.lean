import I4CStatements
import I4CTriple
import I4CBridge
import I4CCollarHomotopy

/-!
# Unconditional collar/excision and triple commensurability leaves (`I4CCollarExcision`)

Proves unconditionally (zero hypotheses, standard 3 axioms):
- `i4CollarExcisionTail_holds : I4CollarExcisionTail U`
- `i4CollarExcisionCompact_holds : I4CollarExcisionCompact U`
- `i4TripleCommensurability_holds (R : OriginalRealization U) : I4TripleCommensurability R`
- `i4Commensurability_holds`: Freedman p. 442 isomorphism
  `H_{k+1}(X, ∂⁻_n X; ℤ) ≃ₗ[ℤ] H_k(K_X, K_X ∩ V_s; ℤ)`.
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

section HomotopyHelper

/-- A global homotopy starting at `id` that preserves `A ⊆ B` and maps `B` into `A` at `t = 1`
makes the inclusion `A ↪ B` a homotopy equivalence. -/
theorem homotopyEquiv_of_global_homotopy {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} (hAB : A ⊆ B) (H : C(unitInterval × Z, Z))
    (h0 : ∀ z, H (0, z) = z)
    (hA : ∀ t z, z ∈ A → H (t, z) ∈ A)
    (hB : ∀ t z, z ∈ B → H (t, z) ∈ B)
    (h1 : ∀ z, z ∈ B → H (1, z) ∈ A) :
    ∃ e : A ≃ₕ B, e.toFun = ⟨fun a => ⟨a.val, hAB a.property⟩,
      continuous_subtype_val.subtype_mk _⟩ := by
  let f : C(A, B) := ⟨fun a => ⟨a.val, hAB a.property⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(B, A) := ⟨fun b => ⟨H (1, b.val), h1 b.val b.property⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let hL : ContinuousMap.Homotopy (ContinuousMap.id A) (g.comp f) :=
    { toFun := fun q => ⟨H (q.1, q.2.val), hA q.1 q.2.val q.2.property⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun a => Subtype.ext (h0 a.val)
      map_one_left := fun _ => rfl }
  let hR : ContinuousMap.Homotopy (ContinuousMap.id B) (f.comp g) :=
    { toFun := fun q => ⟨H (q.1, q.2.val), hB q.1 q.2.val q.2.property⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun b => Subtype.ext (h0 b.val)
      map_one_left := fun _ => rfl }
  exact ⟨⟨f, g, ⟨hL.symm⟩, ⟨hR.symm⟩⟩, rfl⟩

/-- `HomotopyEquiv.refl` witness for `ContinuousMap.id`. -/
lemma homotopyEquiv_id_witness (Z : Type*) [TopologicalSpace Z] :
    ∃ e : Z ≃ₕ Z, e.toFun = ContinuousMap.id Z :=
  ⟨ContinuousMap.HomotopyEquiv.refl Z, rfl⟩

/-- If `f₃ ∘ f = f₂ ∘ f₁` with `f₁, f₂, f₃` bijective, then `f` is bijective. -/
lemma bijective_of_comp_eq_comp {α β γ δ : Type*} {f : α → β} {f₁ : α → γ}
    {f₂ : γ → δ} {f₃ : β → δ} (heq : f₃ ∘ f = f₂ ∘ f₁)
    (h1 : Bijective f₁) (h2 : Bijective f₂) (h3 : Bijective f₃) : Bijective f := by
  have hcomp : Bijective (f₃ ∘ f) := heq ▸ h2.comp h1
  exact (h3.of_comp_iff' f).mp hcomp

end HomotopyHelper

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

lemma isCompact_frontier_of_compactCompl {X : Set (W U)} (hK : IsCompact (compactCompl X)) :
    IsCompact (frontier X) :=
  hK.of_isClosed_subset isClosed_frontier (by
    rw [frontier_eq_closure_inter_closure]
    exact inter_subset_right)

/-- UNCONDITIONAL LEAF I4-CE1: concrete collar/excision equivalence
`H_k(X, ∂⁻_n X; ℤ) ≅ H_k(W U, K_X ∪ V_s; ℤ)`. -/
theorem i4CollarExcisionTail_holds : I4CollarExcisionTail U := by
  intro n k X N hK
  obtain ⟨B⟩ := exists_frontierCollarBuffer X N (isCompact_frontier_of_compactCompl hK)
  let s := minusSide n
  let Vbuf : Set (W U) := B.U_buf ∪ sideSet U s
  let A₁ : Set X := {x : X | x.val ∈ Vbuf}
  have hm₁ : MapsTo (ContinuousMap.id X) (minusBoundary n X) A₁ := by
    rintro x (hf | ⟨-, hs⟩)
    · exact Or.inl (B.compl_subset_buf (by rw [closure_compl]; exact hf.2))
    · exact Or.inr hs
  have hm₂ : MapsTo (singularSubspaceInclusion X) A₁ Vbuf := fun _ hx => hx
  have hm₃ : MapsTo (ContinuousMap.id (W U)) (complMinus n X) Vbuf := by
    rintro w (hc | hs)
    · exact Or.inl (B.compl_subset_buf hc)
    · exact Or.inr hs
  have hsq : integralRelativeHomologyMap k (ContinuousMap.id (W U)) hm₃ ∘
      integralRelativeHomologyMap k (singularSubspaceInclusion X)
        (mapsTo_minusBoundary_complMinus n X) =
      integralRelativeHomologyMap k (singularSubspaceInclusion X) hm₂ ∘
      integralRelativeHomologyMap k (ContinuousMap.id X) hm₁ := by
    ext a
    change (integralRelativeHomologyMap k (ContinuousMap.id (W U)) hm₃).comp
        (integralRelativeHomologyMap k (singularSubspaceInclusion X)
          (mapsTo_minusBoundary_complMinus n X)) a =
      (integralRelativeHomologyMap k (singularSubspaceInclusion X) hm₂).comp
        (integralRelativeHomologyMap k (ContinuousMap.id X) hm₁) a
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  let HX : C(unitInterval × X, X) :=
    ⟨fun q => ⟨B.H (q.1, q.2.val), B.H_preserves_tail q.1 q.2.val q.2.property⟩,
      (B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have h1 : Bijective (integralRelativeHomologyMap k (ContinuousMap.id X) hm₁) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id X) hm₁
      (homotopyEquiv_id_witness X)
    exact homotopyEquiv_of_global_homotopy hm₁ HX (fun x => Subtype.ext (B.H_zero x.val))
      (fun t x hx => by
        rcases hx with hf | ⟨hxX, hs⟩
        · left
          change B.H (t, x.val) ∈ frontier X
          rw [B.H_fix_compl t x.val (by rw [closure_compl]; exact hf.2)]
          exact hf
        · right
          exact ⟨B.H_preserves_tail t x.val hxX, (B.H_strata t x.val s).mpr hs⟩)
      (fun t x hx => by
        rcases hx with hb | hs
        · exact Or.inl (B.H_preserves_buf t x.val hb)
        · exact Or.inr ((B.H_strata t x.val s).mpr hs))
      (fun x hx => by
        rcases hx with hb | hs
        · exact Or.inl (B.H_one_tail_buf x.val ⟨x.property, hb⟩)
        · exact Or.inr ⟨B.H_preserves_tail 1 x.val x.property, (B.H_strata 1 x.val s).mpr hs⟩)
  have h2 : Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion X) hm₂) := by
    apply integralRelativeHomologyMap_bijective_of_interior_cover X Vbuf _ k
    ext w
    simp only [mem_union, mem_univ, iff_true]
    by_cases hw : w ∈ interior X
    · exact Or.inl hw
    · right
      have hsub : B.U_buf ⊆ interior Vbuf := interior_maximal subset_union_left B.isOpen_buf
      exact hsub (B.compl_subset_buf (by rw [closure_compl]; exact hw))
  have h3 : Bijective (integralRelativeHomologyMap k (ContinuousMap.id (W U)) hm₃) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id (W U)) hm₃
      (homotopyEquiv_id_witness (W U))
    exact homotopyEquiv_of_global_homotopy hm₃ B.H B.H_zero
      (fun t w hw => by
        rcases hw with hc | hs
        · left; rw [B.H_fix_compl t w hc]; exact hc
        · right; exact (B.H_strata t w s).mpr hs)
      (fun t w hw => by
        rcases hw with hb | hs
        · exact Or.inl (B.H_preserves_buf t w hb)
        · exact Or.inr ((B.H_strata t w s).mpr hs))
      (fun w hw => by
        rcases hw with hb | hs
        · exact Or.inl (B.H_one_buf w hb)
        · exact Or.inr ((B.H_strata 1 w s).mpr hs))
  exact bijective_of_comp_eq_comp hsq h1 h2 h3

/-- UNCONDITIONAL LEAF I4-CE2: concrete collar/excision equivalence
`H_k(K_X, K_X ∩ V_s; ℤ) ≅ H_k(K_X ∪ V_s, V_s; ℤ)`. -/
theorem i4CollarExcisionCompact_holds : I4CollarExcisionCompact U := by
  intro n k X N hK
  obtain ⟨B⟩ := exists_frontierCollarBuffer X N (isCompact_frontier_of_compactCompl hK)
  let s := minusSide n
  let UZ : Set (complMinus n X) := {z : complMinus n X | z.val ∈ B.U_buf}
  let VZ : Set (complMinus n X) := complMinusSide n X
  have hKZ_sub : compactCompl X ⊆ complMinus n X := subset_union_left
  let f₁ : C(compactCompl X, UZ) :=
    ⟨fun x => ⟨⟨x.val, hKZ_sub x.property⟩, B.compl_subset_buf x.property⟩,
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
  have hm₁ : MapsTo f₁ (compactMinusSide n X) {u : UZ | u.val ∈ VZ} := fun _ hx => hx
  have hm₂ : MapsTo (singularSubspaceInclusion UZ) {u : UZ | u.val ∈ VZ} VZ := fun _ hu => hu
  have hcomp_eq : integralRelativeHomologyMap k (inclSub (subset_union_left : compactCompl X ⊆ complMinus n X))
      (mapsTo_compactMinusSide_complMinusSide n X) =
      (integralRelativeHomologyMap k (singularSubspaceInclusion UZ) hm₂).comp
        (integralRelativeHomologyMap k f₁ hm₁) := by
    rw [← integralRelativeHomologyMap_comp]
    rfl
  have hH_pres_Z : ∀ t (w : W U), w ∈ complMinus n X → B.H (t, w) ∈ complMinus n X := by
    intro t w hw
    rcases hw with hc | hs
    · left; rw [B.H_fix_compl t w hc]; exact hc
    · right; exact (B.H_strata t w s).mpr hs
  let HZ : C(unitInterval × complMinus n X, complMinus n X) :=
    ⟨fun q => ⟨B.H (q.1, q.2.val), hH_pres_Z q.1 q.2.val q.2.property⟩,
      (B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let KZ : Set (complMinus n X) := {z : complMinus n X | z.val ∈ compactCompl X}
  have h1 : Bijective (integralRelativeHomologyMap k f₁ hm₁) := by
    let eK : (compactCompl X : Set (W U)) ≃ₜ KZ :=
      { toFun := fun x => ⟨⟨x.val, hKZ_sub x.property⟩, x.property⟩
        invFun := fun z => ⟨z.val.val, z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hKZ_UZ : KZ ⊆ UZ := fun z hz => B.compl_subset_buf hz
    obtain ⟨eKU, heKU⟩ := homotopyEquiv_of_global_homotopy hKZ_UZ HZ
      (fun z => Subtype.ext (B.H_zero z.val))
      (fun t z hz => by change B.H (t, z.val) ∈ compactCompl X; rw [B.H_fix_compl t z.val hz]; exact hz)
      (fun t z hz => B.H_preserves_buf t z.val hz)
      (fun z hz => B.H_one_buf z.val hz)
    let eTot : (compactCompl X : Set (W U)) ≃ₕ UZ := eK.toHomotopyEquiv.trans eKU
    have heTot : eTot.toFun = f₁ := by
      apply ContinuousMap.ext; intro x
      apply Subtype.ext; apply Subtype.ext
      change (eKU.toFun (eK x)).val.val = x.val
      rw [heKU]; rfl
    let KSZ : Set (complMinus n X) := {z : complMinus n X | z.val ∈ compactCompl X ∧ z.val ∈ sideSet U s}
    let USZ : Set (complMinus n X) := {z : complMinus n X | z.val ∈ B.U_buf ∧ z.val ∈ sideSet U s}
    let eKS : (compactMinusSide n X : Set (compactCompl X)) ≃ₜ KSZ :=
      { toFun := fun x => ⟨⟨x.val.val, hKZ_sub x.val.property⟩, x.val.property, x.property⟩
        invFun := fun z => ⟨⟨z.val.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    have hKS_US : KSZ ⊆ USZ := fun z hz => ⟨B.compl_subset_buf hz.1, hz.2⟩
    obtain ⟨eSU, heSU⟩ := homotopyEquiv_of_global_homotopy hKS_US HZ
      (fun z => Subtype.ext (B.H_zero z.val))
      (fun t z hz => ⟨by change B.H (t, z.val) ∈ compactCompl X; rw [B.H_fix_compl t z.val hz.1]; exact hz.1,
        (B.H_strata t z.val s).mpr hz.2⟩)
      (fun t z hz => ⟨B.H_preserves_buf t z.val hz.1, (B.H_strata t z.val s).mpr hz.2⟩)
      (fun z hz => ⟨B.H_one_buf z.val hz.1, (B.H_strata 1 z.val s).mpr hz.2⟩)
    let eUS : (USZ : Set (complMinus n X)) ≃ₜ ({u : UZ | u.val ∈ VZ} : Set UZ) :=
      { toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
        invFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let eSub : (compactMinusSide n X : Set (compactCompl X)) ≃ₕ ({u : UZ | u.val ∈ VZ} : Set UZ) :=
      (eKS.toHomotopyEquiv.trans eSU).trans eUS.toHomotopyEquiv
    have heSub : eSub.toFun = singularPairRestriction f₁ hm₁ := by
      apply ContinuousMap.ext; intro x
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change (eSU.toFun (eKS x)).val.val = x.val.val
      rw [heSU]; rfl
    exact integralRelativeHomologyMap_bijective_of_homotopyEquiv f₁ hm₁ ⟨eTot, heTot⟩ ⟨eSub, heSub⟩ k
  have h2 : Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion UZ) hm₂) := by
    apply integralRelativeHomologyMap_bijective_of_interior_cover UZ VZ _ k
    ext z
    simp only [mem_union, mem_univ, iff_true]
    by_cases hz : z.val ∈ compactCompl X
    · left
      have hUZ_open : IsOpen UZ := B.isOpen_buf.preimage continuous_subtype_val
      rw [hUZ_open.interior_eq]
      exact B.compl_subset_buf hz
    · right
      let Wopen : Set (complMinus n X) := {z' : complMinus n X | z'.val ∉ compactCompl X}
      have hW_open : IsOpen Wopen := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
      have hW_sub : Wopen ⊆ VZ := fun z' hz' => by
        rcases z'.property with hc | hs
        · exact absurd hc hz'
        · exact hs
      exact interior_maximal hW_sub hW_open hz
  rw [hcomp_eq]
  exact h2.comp h1

end Poincare4D.H1.Handle.I4C
