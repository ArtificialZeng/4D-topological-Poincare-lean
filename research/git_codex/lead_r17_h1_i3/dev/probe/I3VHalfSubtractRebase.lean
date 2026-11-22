import I3VHalfSubtractSide
import I3UPresentationTransfer
import I3UExactMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Presentation pullback under side `π₁`-surjections (half-subtract rebasing) -/

private theorem homotopic_symm_triple {Z : Type*} [TopologicalSpace Z] {a b c d : Z}
    (u : Path a b) (v : Path b c) (w : Path d c) :
    (u.trans (v.trans w.symm)).symm.Homotopic (w.trans (v.symm.trans u.symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [mk_trans, mk_symm]
  let q := (Path.Homotopic.Quotient.mk u).trans
    ((Path.Homotopic.Quotient.mk v).trans (Path.Homotopic.Quotient.mk w).symm)
  let r := (Path.Homotopic.Quotient.mk w).trans
    ((Path.Homotopic.Quotient.mk v).symm.trans (Path.Homotopic.Quotient.mk u).symm)
  have hqr : q.trans r = Path.Homotopic.Quotient.mk (Path.refl a) := by
    dsimp [q, r]
    simp only [trans_assoc]
    rw [← trans_assoc (Path.Homotopic.Quotient.mk w).symm, symm_trans, refl_trans,
      ← trans_assoc (Path.Homotopic.Quotient.mk v), trans_symm, refl_trans, trans_symm]
  calc q.symm = q.symm.trans (Path.Homotopic.Quotient.mk (Path.refl a)) := (trans_refl _).symm
    _ = q.symm.trans (q.trans r) := by rw [← hqr]
    _ = (q.symm.trans q).trans r := (trans_assoc _ _ _).symm
    _ = r := by rw [symm_trans, refl_trans]

private theorem homotopic_concat_triple {Z : Type*} [TopologicalSpace Z] {a b c d e f : Z}
    (u : Path a b) (v₁ : Path b c) (w : Path d c) (v₂ : Path c e) (x : Path f e) :
    ((u.trans (v₁.trans w.symm)).trans (w.trans (v₂.trans x.symm))).Homotopic
      (u.trans ((v₁.trans v₂).trans x.symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [mk_trans, mk_symm, trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk w).symm, symm_trans, refl_trans]

private theorem lift_side_path {A T : Set (W U)} (h : A ⊆ T) (s : Side)
    (hSide : I5X.pi1Surj (A ∩ sideSet U s) (T ∩ sideSet U s) (inter_subset_inter_left _ h))
    {p q : SidePart s A} (δ : Path (intoSide s h p) (intoSide s h q)) :
    ∃ ζ : Path p q, ((ζ.map (intoTail s A).continuous).map (inc A T h).continuous).Homotopic
      (δ.map (intoTail s T).continuous) := by
  obtain ⟨d⟩ := hSide.2.1 p q ⟨δ⟩
  obtain ⟨ζ, hζ⟩ := I5X.lift_path_of_pi1_surj (intoSide s h) d (hSide.2.2 p) δ
  refine ⟨ζ, ?_⟩
  have hEq : (ζ.map (intoTail s A).continuous).map (inc A T h).continuous =
      (ζ.map (intoSide s h).continuous).map (intoTail s T).continuous := Path.ext rfl
  rw [hEq]
  obtain ⟨H⟩ := hζ.symm
  exact ⟨H.map (intoTail s T)⟩

/-- Lift a `RelativeWord` across a subspace inclusion whose side slices are `π₁`-surjective
(generalizing `I3U.relative_word_lifts` beyond `SameSideSlices`). -/
theorem relative_word_lifts_of_side_pi1Surj {A T : Set (W U)} (h : A ⊆ T)
    (hSide : ∀ s, I5X.pi1Surj (A ∩ sideSet U s) (T ∩ sideSet U s) (inter_subset_inter_left _ h))
    {j : ℕ} {M : Fin j → MarkedPath A} {s : Side} {p' q' : SidePart s T}
    {γ' : Path (intoTail s T p') (intoTail s T q')}
    (hγ : RelativeWord (fun i => mapMark h (M i)) s γ') :
    ∀ (p₀ q₀ : SidePart s A) (σp : Path (intoSide s h p₀) p') (σq : Path (intoSide s h q₀) q'),
      ∃ δ : Path (intoTail s A p₀) (intoTail s A q₀),
        RelativeWord M s δ ∧
        (δ.map (inc A T h).continuous).Homotopic
          ((σp.map (intoTail s T).continuous).trans
            (γ'.trans (σq.map (intoTail s T).continuous).symm)) := by
  let e := inc A T h
  induction hγ with
  | @ofSide s₁ p₁ q₁ δ =>
    intro p₀ q₀ σp σq
    obtain ⟨ζ, hζ⟩ := lift_side_path h s₁ (hSide s₁) (σp.trans (δ.trans σq.symm))
    refine ⟨ζ.map (intoTail s₁ A).continuous, .ofSide ζ, ?_⟩
    have hMap : (σp.trans (δ.trans σq.symm)).map (intoTail s₁ T).continuous =
        (σp.map (intoTail s₁ T).continuous).trans
          ((δ.map (intoTail s₁ T).continuous).trans (σq.map (intoTail s₁ T).continuous).symm) := by
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
    exact hMap ▸ hζ
  | ofMark i =>
    intro p₀ q₀ σp σq
    obtain ⟨α, hα⟩ := lift_side_path h (M i).side (hSide (M i).side) σp
    obtain ⟨β, hβ⟩ := lift_side_path h (M i).side (hSide (M i).side) σq
    refine ⟨(α.map (intoTail (M i).side A).continuous).trans
        ((M i).path.trans (β.map (intoTail (M i).side A).continuous).symm),
      .concat (.ofSide α) (.concat (.ofMark i) (.reverse (.ofSide β))), ?_⟩
    have hMap : (((α.map (intoTail (M i).side A).continuous).trans
        ((M i).path.trans (β.map (intoTail (M i).side A).continuous).symm)).map (inc A T h).continuous) =
        ((α.map (intoTail (M i).side A).continuous).map (inc A T h).continuous).trans
          (((M i).path.map (inc A T h).continuous).trans
            (((β.map (intoTail (M i).side A).continuous).map (inc A T h).continuous).symm)) := by
      apply Path.ext; funext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    exact (hMap.symm ▸ (hα.hcomp ((Path.Homotopic.refl _).hcomp hβ.symm₂)))
  | @hom s₁ p₁ q₁ γ₁ γ₂ _ hh ih =>
    intro p₀ q₀ σp σq
    obtain ⟨δ, hδ, hH⟩ := ih p₀ q₀ σp σq
    exact ⟨δ, hδ, hH.trans ((Path.Homotopic.refl _).hcomp (hh.hcomp (Path.Homotopic.refl _)))⟩
  | @reverse s₁ p₁ q₁ γ₁ _ ih =>
    intro p₀ q₀ σp σq
    obtain ⟨δ, hδ, hH⟩ := ih q₀ p₀ σq σp
    refine ⟨δ.symm, .reverse hδ, ?_⟩
    rw [← Path.map_symm]
    exact hH.symm₂.trans (homotopic_symm_triple (σq.map (intoTail s₁ T).continuous) γ₁
      (σp.map (intoTail s₁ T).continuous))
  | @concat s₁ p₁ q₁ r₁ γ₁ γ₂ _ _ ih₁ ih₂ =>
    intro p₀ r₀ σp σr
    obtain ⟨q₀, ⟨σq⟩⟩ := (hSide s₁).1 q₁
    obtain ⟨δ₁, hδ₁, hH₁⟩ := ih₁ p₀ q₀ σp σq
    obtain ⟨δ₂, hδ₂, hH₂⟩ := ih₂ q₀ r₀ σq σr
    refine ⟨δ₁.trans δ₂, .concat hδ₁ hδ₂, ?_⟩
    rw [Path.map_trans]
    exact (hH₁.hcomp hH₂).trans (homotopic_concat_triple (σp.map (intoTail s₁ T).continuous)
      γ₁ (σq.map (intoTail s₁ T).continuous) γ₂ (σr.map (intoTail s₁ T).continuous))

/-- Pull back a presentation across a `π₁`-injective subspace whose side slices are `π₁`-surjective. -/
def pullPresentationOfSidePi1Surj {A T : Set (W U)} (h : A ⊆ T)
    (hSide : ∀ s, I5X.pi1Surj (A ∩ sideSet U s) (T ∩ sideSet U s) (inter_subset_inter_left _ h))
    (hπ : ∀ a, Injective (FundamentalGroup.map (inc A T h) a))
    (D : Presentation T) (M : Fin D.count → MarkedPath A)
    (hM : ∀ i, D.mark i = mapMark h (M i)) : Presentation A where
  count := D.count
  mark := M
  spans := by
    intro s p q γ
    let e := inc A T h
    have hOld := D.spans s (intoSide s h p) (intoSide s h q) (γ.map e.continuous)
    have hEq : D.mark = fun i => mapMark h (M i) := funext hM
    rw [hEq] at hOld
    obtain ⟨δ, hWord, hLift⟩ := relative_word_lifts_of_side_pi1Surj h hSide hOld p q
      (Path.refl _) (Path.refl _)
    have hRefl : (((Path.refl (intoSide s h p)).map (intoTail s T).continuous).trans
        ((γ.map e.continuous).trans ((Path.refl (intoSide s h q)).map (intoTail s T).continuous).symm)).Homotopic
        (γ.map e.continuous) := by
      have hp0 : (Path.refl (intoSide s h p)).map (intoTail s T).continuous = Path.refl _ :=
        Path.ext (funext fun _ => rfl)
      have hq0 : ((Path.refl (intoSide s h q)).map (intoTail s T).continuous).symm = Path.refl _ :=
        Path.ext (funext fun _ => rfl)
      rw [hp0, hq0]
      exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)
    exact .hom hWord (I5X.reflect_path_homotopy_of_pi1_inj e (hπ (intoTail s A p)) δ γ
      (hLift.trans hRefl))

/-- Every half-handle subtraction pulls back any presentation whose marks stay in `r.tail`,
with no restriction on `M.window`. -/
def half_subtract_pull_presentation {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .subtract)
    (D : Presentation X) (hIn : ∀ i t, ((D.mark i).path t).val ∈ r.tail) :
    Presentation r.tail :=
  let hYX : r.tail ⊆ X := by simpa only [hm, Nested] using r.nested
  pullPresentationOfSidePi1Surj hYX (half_subtract_side_pi1_surj M r hm)
    (fun a => ((half_subtract_tail_pi1_iso M r hm).2.2 a).1) D
    (fun i => restrictMark (D.mark i) (hIn i))
    (fun i => (map_restrictMark hYX (D.mark i) (hIn i)).symm)

end Poincare4D.H1.Handle.I3V
