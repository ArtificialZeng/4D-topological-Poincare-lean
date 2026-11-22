import B1XCutBands
import B1XCoverComponents
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.B1X

variable {X : Type} [TopologicalSpace X] {K F₁ F₂ : Set X}

namespace CutBand

variable {F : Set X} (B : CutBand K F)

/-- Clamp the outward signed coordinate back to the zero level. -/
def clamp : C(B.region,K) where
  toFun x :=
    let p := B.chart.symm x
    let t : Ioo (-B.ε) B.ε :=
      ⟨min p.2.val 0,lt_min p.2.property.1 (by linarith [B.pos]),
        (min_le_left _ _).trans_lt p.2.property.2⟩
    ⟨(B.chart (p.1,t)).val,(B.side _).mpr (min_le_right _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp
      (B.chart.continuous.comp ?_)) _
    have h := continuous_subtype_val.comp (continuous_snd.comp B.chart.symm.continuous)
    exact (continuous_fst.comp B.chart.symm.continuous).prodMk
      ((h.min continuous_const).subtype_mk _)

theorem clamp_eq (x : B.region) (hx : x.val ∈ K) : (B.clamp x).val = x.val := by
  have ht : ((B.chart.symm x).2 : ℝ) ≤ 0 :=
    (B.side _).mp (by rwa [B.chart.apply_symm_apply])
  have htime : (⟨min (B.chart.symm x).2.val 0, ⟨lt_min
      (B.chart.symm x).2.property.1 (by linarith [B.pos]),
      (min_le_left _ _).trans_lt (B.chart.symm x).2.property.2⟩⟩ : Ioo (-B.ε) B.ε) =
      (B.chart.symm x).2 := Subtype.ext (min_eq_left ht)
  change (B.chart ((B.chart.symm x).1,_)).val = x.val
  rw [htime, Prod.mk.eta, B.chart.apply_symm_apply]

/-- The exterior part of the band is the actual frontier times an open interval. -/
def outsideChart : F × Ioo (0 : ℝ) B.ε ≃ₜ ↥(B.region \ K) where
  toFun q :=
    let p : F × Ioo (-B.ε) B.ε := (q.1,⟨q.2.val,by
      exact ⟨(neg_lt_zero.mpr B.pos).trans q.2.property.1,q.2.property.2⟩⟩)
    ⟨(B.chart p).val,(B.chart p).property,
      fun hm => (not_le_of_gt q.2.property.1) ((B.side p).mp hm)⟩
  invFun x :=
    let p := B.chart.symm ⟨x.val,x.property.1⟩
    (p.1,⟨p.2.val,lt_of_not_ge fun ht =>
      x.property.2 (by
        have h := (B.side p).mpr ht
        change (B.chart (B.chart.symm ⟨x.val,x.property.1⟩)).val ∈ K at h
        simpa only [B.chart.apply_symm_apply] using h),
      p.2.property.2⟩)
  left_inv q := by
    change ((_ : F),(_ : Ioo (0 : ℝ) B.ε)) = q
    simp only [B.chart.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change (B.chart (B.chart.symm ⟨x.val,x.property.1⟩)).val = x.val
    exact congrArg (fun y : B.region => y.val) (B.chart.apply_symm_apply ⟨x.val,x.property.1⟩)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (B.chart.continuous.comp ?_)) _
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  continuous_invFun := by
    have h : Continuous (fun x : ↥(B.region \ K) => B.chart.symm ⟨x.val,x.property.1⟩) :=
      B.chart.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (continuous_fst.comp h).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp h)).subtype_mk _)

end CutBand

section Union
variable {A B : Set X}

private theorem trivial_pi1_union_left {D : Set X} (hD : D = A ∪ B) (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hthin : ∀ x y : A, Subsingleton (Path.Homotopic.Quotient x y))
    (z : D) (hz : z.val ∈ A) : Subsingleton (FundamentalGroup D z) := by
  constructor
  intro a b
  let j : C(A,D) :=
    ⟨fun x => ⟨x.val,hD.symm ▸ Or.inl x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have lift (u : FundamentalGroup D z) :
      ∃ q : FundamentalGroup A ⟨z.val,hz⟩, FundamentalGroup.map j ⟨z.val,hz⟩ q = u := by
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective u.toArrow
    have hpath := continuous_subtype_val.comp p.continuous
    have hA : range (fun t => (p t).val) ⊆ A := by
      apply (isPreconnected_range hpath).subset_left_of_subset_union ha hb hd
      · rintro _ ⟨t,rfl⟩
        exact hD ▸ (p t).property
      · exact ⟨z.val,⟨0,congrArg (fun y : D => y.val) p.source⟩,hz⟩
    let q : Path (⟨z.val,hz⟩ : A) ⟨z.val,hz⟩ := {
      toFun := fun t => ⟨(p t).val,hA (mem_range_self t)⟩
      continuous_toFun := hpath.subtype_mk _
      source' := Subtype.ext (congrArg (fun y : D => y.val) p.source)
      target' := Subtype.ext (congrArg (fun y : D => y.val) p.target) }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q),?_⟩
    apply End.homEquiv.injective
    change Path.Homotopic.Quotient.mk (q.map j.continuous) = u.toArrow
    rw [← hp]
    rfl
  obtain ⟨a',rfl⟩ := lift a
  obtain ⟨b',rfl⟩ := lift b
  apply congrArg
  exact End.homEquiv.injective ((hthin _ _).elim a'.toArrow b'.toArrow)

theorem thin_paths_of_disjoint_union (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hA : ∀ x y : A, Subsingleton (Path.Homotopic.Quotient x y))
    (hB : ∀ x y : B, Subsingleton (Path.Homotopic.Quotient x y))
    (x y : ↥(A ∪ B)) : Subsingleton (Path.Homotopic.Quotient x y) := by
  apply thin_paths_of_based_groups
  intro z
  rcases z.property with h | h
  · exact trivial_pi1_union_left rfl ha hb hd hA z h
  · exact trivial_pi1_union_left (union_comm A B) hb ha hd.symm hB z h

end Union

private theorem continuousOn_through_subset {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {T : Set X} {S : Set Y} (f : Y → Z) {g : Y → X} (hg : Continuous g)
    (hin : ∀ y ∈ S, g y ∈ T) (h : C(T,Z)) (he : ∀ y (hy : y ∈ S), f y = h ⟨g y,hin y hy⟩) :
    ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hon : Continuous (fun y : S => h (⟨g y.val,hin y.val y.property⟩ : T)) :=
    h.continuous.comp ((hg.comp continuous_subtype_val).subtype_mk _)
  convert hon using 1
  funext x
  exact he x.val x.property

variable (B : CutBand K F₁) (D : CutBand K F₂)

def thickened : Set X := (interior K ∪ B.region) ∪ D.region

theorem open_thickened : IsOpen (thickened B D) :=
  (isOpen_interior.union B.open_region).union D.open_region

theorem subset_thickened (hF : frontier K ⊆ F₁ ∪ F₂) : K ⊆ thickened B D := by
  intro x hx
  by_cases hi : x ∈ interior K
  · exact Or.inl (Or.inl hi)
  · rcases hF ⟨subset_closure hx,hi⟩ with h | h
    · exact Or.inl (Or.inr (B.frontier_base_subset_region h))
    · exact Or.inr (D.frontier_base_subset_region h)

/-- A single retraction of an open thickening onto the literal closed shell. -/
def thickRetract (hd : Disjoint B.region D.region) : C(thickened B D, K) := by
  classical
  let U := thickened B D
  let r : U → K := fun x =>
    if hb : x.val ∈ B.region then B.clamp ⟨x.val,hb⟩
    else if hc : x.val ∈ D.region then D.clamp ⟨x.val,hc⟩
    else ⟨x.val,interior_subset
      ((x.property.resolve_right hc).resolve_right hb)⟩
  refine ⟨r,?_⟩
  let J : Set U := Subtype.val ⁻¹' interior K
  let L : Set U := Subtype.val ⁻¹' B.region
  let R : Set U := Subtype.val ⁻¹' D.region
  have hJ : IsOpen J := isOpen_interior.preimage continuous_subtype_val
  have hL : IsOpen L := B.open_region.preimage continuous_subtype_val
  have hR : IsOpen R := D.open_region.preimage continuous_subtype_val
  have hrJ : ContinuousOn r J := by
    apply continuousOn_through_subset r continuous_subtype_val
      (fun _ h => interior_subset h) (ContinuousMap.id K)
    intro x hx
    apply Subtype.ext
    by_cases hB : x.val ∈ B.region
    · simp only [r,dite_eq_left hB]
      exact B.clamp_eq _ (interior_subset hx)
    · by_cases hD : x.val ∈ D.region
      · simp only [r,dite_eq_right hB,dite_eq_left hD]
        exact D.clamp_eq _ (interior_subset hx)
      · simp only [r,dite_eq_right hB,dite_eq_right hD]
        rfl
  have hrL : ContinuousOn r L := by
    apply continuousOn_through_subset r continuous_subtype_val (fun _ h => h) B.clamp
    intro x hx
    exact dite_eq_left hx
  have hrR : ContinuousOn r R := by
    apply continuousOn_through_subset r continuous_subtype_val (fun _ h => h) D.clamp
    intro x hx
    change x.val ∈ D.region at hx
    have hn : x.val ∉ B.region := fun h => disjoint_left.mp hd h hx
    simp only [r,dite_eq_right hn,dite_eq_left hx]
  have hu : (J ∪ L) ∪ R = univ := eq_univ_of_forall fun x => x.property
  have hc := (hrJ.union_of_isOpen hrL hJ hL).union_of_isOpen hrR (hJ.union hL) hR
  rw [hu] at hc
  exact continuousOn_univ.mp hc

theorem thickRetract_fixes (hd : Disjoint B.region D.region) (x : thickened B D)
    (hx : x.val ∈ K) : (thickRetract B D hd x).val = x.val := by
  classical
  change (if hb : x.val ∈ B.region then (B.clamp ⟨x.val,hb⟩ : K)
    else if hc : x.val ∈ D.region then D.clamp ⟨x.val,hc⟩ else _).val = x.val
  by_cases hB : x.val ∈ B.region
  · rw [dite_eq_left hB]
    exact B.clamp_eq _ hx
  · rw [dite_eq_right hB]
    by_cases hD : x.val ∈ D.region
    · rw [dite_eq_left hD]
      exact D.clamp_eq _ hx
    · rw [dite_eq_right hD]

end Poincare4D.B1X
