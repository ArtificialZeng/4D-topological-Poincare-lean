import I5CPi1DiskSubdiv
import I5CPi1Cocore
import H1I2CoreTransfer

/-!
# §10 H1 Improvement 5 (`I5C`) — Global Retraction & Relative-`π₁` Transport Helpers

Supports the unconditional proof of L6 (`InteriorTwoHandleInv123Leaf`):
* `global_core_retract`: glues a `StratRetract` on `B \ interior A` to `id` on `A`, fixing `A ∪ K`
  pointwise and preserving both boundary strata `sideSet U s`.
* `homotopy_square`: elementary convex-square homotopy `(γ.trans py).Homotopic (px.trans γ₁)`.
* `inv3_of_retract_up` & `inv3_of_retract_down`: transport `RelativePi1Zero` across `StratRetract`.
* `inv3_of_diskAttachment_up` & `inv3_of_diskAttachment_down`: transport `RelativePi1Zero` across
  interior 2-disk and 3-disk attachments.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Global strata-preserving strong deformation retraction fixing `A ∪ K` -/

theorem global_core_retract {A B K : Set (W U)} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ⊆ B) (hret : StratRetract U (B \ interior A) (frontier A ∪ K)) :
    ∃ H : C(unitInterval × B, B),
      (∀ b : B, H (0, b) = b) ∧
      (∀ b : B, (H (1, b)).val ∈ A ∪ K) ∧
      (∀ t (b : B), b.val ∈ A ∪ K → H (t, b) = b) ∧
      (∀ (s : Side) t (b : B), b.val ∈ sideSet U s → (H (t, b)).val ∈ sideSet U s) := by
  classical
  obtain ⟨hKT, H₀, h0, hstay, h1, hfix, hbot, htop⟩ := hret
  let A_sub : Set B := Subtype.val ⁻¹' A
  let T_sub : Set B := Subtype.val ⁻¹' (B \ interior A)
  have hAs : IsClosed A_sub := hA.preimage continuous_subtype_val
  have hTs : IsClosed T_sub := (hB.inter isOpen_interior.isClosed_compl).preimage continuous_subtype_val
  have hcov : A_sub ∪ T_sub = univ := by
    ext b; simp only [mem_union, mem_preimage, mem_univ, iff_true, A_sub, T_sub]
    by_cases hb : b.val ∈ A
    · exact Or.inl hb
    · exact Or.inr ⟨b.property, fun hi => hb (interior_subset hi)⟩
  let f : unitInterval × B → B := fun p =>
    if hb : p.2.val ∈ A then p.2
    else ⟨H₀ (p.1, ⟨p.2.val, p.2.property, fun hi => hb (interior_subset hi)⟩), (hstay p.1 _).1⟩
  have hfA : ∀ p : unitInterval × B, p.2 ∈ A_sub → f p = p.2 := fun p hp => by
    dsimp [f]; rw [dite_eq_left hp]
  have hfT : ∀ p : unitInterval × B, (hp : p.2 ∈ T_sub) →
      f p = ⟨H₀ (p.1, ⟨p.2.val, hp⟩), (hstay p.1 ⟨p.2.val, hp⟩).1⟩ := fun p hp => by
    dsimp [f]; split_ifs with ha
    · exact Subtype.ext (hfix p.1 ⟨p.2.val, hp⟩ (Or.inl ⟨subset_closure ha, hp.2⟩)).symm
    · rfl
  have hcA : ContinuousOn f (univ ×ˢ A_sub) := continuous_snd.continuousOn.congr fun p hp => hfA p hp.2
  have hcT : ContinuousOn f (univ ×ˢ T_sub) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (Subtype.val : ↥((univ : Set unitInterval) ×ˢ T_sub) → unitInterval × B) :=
      continuous_subtype_val
    let g : ↥((univ : Set unitInterval) ×ˢ T_sub) → B :=
      fun q => ⟨H₀ (q.val.1, ⟨q.val.2.val, q.property.2⟩), (hstay q.val.1 ⟨q.val.2.val, q.property.2⟩).1⟩
    have hg : Continuous g :=
      (H₀.continuous.comp ((continuous_fst.comp hval).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp hval)).subtype_mk _))).subtype_mk _
    exact hg.congr fun q => (hfT q.val q.property.2).symm
  have hf_cont : Continuous f := by
    have hu := hcA.union_of_isClosed hcT (isClosed_univ.prod hAs) (isClosed_univ.prod hTs)
    rw [← prod_union, hcov, univ_prod_univ, continuousOn_univ] at hu
    exact hu
  refine ⟨⟨f, hf_cont⟩, ?_, ?_, ?_, ?_⟩
  · intro b; by_cases hb : b.val ∈ A
    · exact hfA (0, b) hb
    · rw [hfT (0, b) ⟨b.property, fun hi => hb (interior_subset hi)⟩]
      exact Subtype.ext (h0 _)
  · intro b; by_cases hb : b.val ∈ A
    · rw [hfA (1, b) hb]; exact Or.inl hb
    · rw [hfT (1, b) ⟨b.property, fun hi => hb (interior_subset hi)⟩]
      rcases h1 ⟨b.val, b.property, fun hi => hb (interior_subset hi)⟩ with hfr | hK
      · exact Or.inl (hA.frontier_subset hfr)
      · exact Or.inr hK
  · intro t b hmem; by_cases hb : b.val ∈ A
    · exact hfA (t, b) hb
    · have hp : b.val ∈ B \ interior A := ⟨b.property, fun hi => hb (interior_subset hi)⟩
      rw [hfT (t, b) hp]
      exact Subtype.ext (hfix t ⟨b.val, hp⟩ (Or.inr (hmem.resolve_left hb)))
  · intro s t b hs; by_cases hb : b.val ∈ A
    · rw [hfA (t, b) hb]; exact hs
    · rw [hfT (t, b) ⟨b.property, fun hi => hb (interior_subset hi)⟩]
      cases s with
      | bottom => exact hbot t _ hs
      | top => exact htop t _ hs

/-! ## Elementary homotopy square from a deformation `H : I × X → X` -/

private theorem homotopy_square {Z : Type*} [TopologicalSpace Z]
    (H : C(unitInterval × Z, Z)) (hH0 : ∀ z, H (0, z) = z)
    {a b : Z} (γ : Path a b)
    (px : Path a (H (1, a))) (hpx : ∀ t, px t = H (t, a))
    (py : Path b (H (1, b))) (hpy : ∀ t, py t = H (t, b))
    (γ₁ : Path (H (1, a)) (H (1, b))) (hγ₁ : ∀ t, γ₁ t = H (1, γ t)) :
    (γ.trans py).Homotopic (px.trans γ₁) := by
  let F : C(unitInterval × unitInterval, Z) :=
    ⟨fun p => H (p.1, γ p.2), H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  let p_bot : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let p_right : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (t, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let p_left : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    ⟨⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let p_top : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let sq₁ := p_bot.trans p_right
  let sq₂ := p_left.trans p_top
  have hsq : sq₁.Homotopic sq₂ :=
    ⟨{ toFun := fun q =>
         (⟨(1 - (q.1 : ℝ)) * ((sq₁ q.2).1 : ℝ) + (q.1 : ℝ) * ((sq₂ q.2).1 : ℝ),
           by have := q.1.property.1; have := q.1.property.2
              have := (sq₁ q.2).1.property.1; have := (sq₂ q.2).1.property.1; nlinarith,
           by have := q.1.property.1; have := q.1.property.2
              have := (sq₁ q.2).1.property.2; have := (sq₂ q.2).1.property.2; nlinarith⟩,
          ⟨(1 - (q.1 : ℝ)) * ((sq₁ q.2).2 : ℝ) + (q.1 : ℝ) * ((sq₂ q.2).2 : ℝ),
           by have := q.1.property.1; have := q.1.property.2
              have := (sq₁ q.2).2.property.1; have := (sq₂ q.2).2.property.1; nlinarith,
           by have := q.1.property.1; have := q.1.property.2
              have := (sq₁ q.2).2.property.2; have := (sq₂ q.2).2.property.2; nlinarith⟩)
       continuous_toFun :=
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_subtype_val.comp (continuous_fst.comp (sq₁.continuous.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             (continuous_subtype_val.comp (continuous_fst.comp (sq₂.continuous.comp continuous_snd))))).subtype_mk _).prodMk
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_subtype_val.comp (continuous_snd.comp (sq₁.continuous.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             (continuous_subtype_val.comp (continuous_snd.comp (sq₂.continuous.comp continuous_snd))))).subtype_mk _)
       map_zero_left := fun t => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
       map_one_left := fun t => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
       prop' := fun u t ht => by
         rcases ht with rfl | rfl
         · apply Prod.ext <;> apply Subtype.ext
           · change (1 - (u : ℝ)) * ((sq₁ 0).1 : ℝ) + (u : ℝ) * ((sq₂ 0).1 : ℝ) = ((sq₁ 0).1 : ℝ)
             rw [sq₁.source, sq₂.source]; ring
           · change (1 - (u : ℝ)) * ((sq₁ 0).2 : ℝ) + (u : ℝ) * ((sq₂ 0).2 : ℝ) = ((sq₁ 0).2 : ℝ)
             rw [sq₁.source, sq₂.source]; ring
         · apply Prod.ext <;> apply Subtype.ext
           · change (1 - (u : ℝ)) * ((sq₁ 1).1 : ℝ) + (u : ℝ) * ((sq₂ 1).1 : ℝ) = ((sq₁ 1).1 : ℝ)
             rw [sq₁.target, sq₂.target]; ring
           · change (1 - (u : ℝ)) * ((sq₁ 1).2 : ℝ) + (u : ℝ) * ((sq₂ 1).2 : ℝ) = ((sq₁ 1).2 : ℝ)
             rw [sq₁.target, sq₂.target]; ring }⟩
  have ha : F (0, 0) = a := (hH0 _).trans γ.source
  have hb : F (1, 1) = H (1, b) := congrArg (fun z => H (1, z)) γ.target
  have h1 : (sq₁.map F.continuous).cast ha.symm hb.symm = γ.trans py := by
    ext t; unfold Path.trans; dsimp [sq₁, p_bot, p_right, F]
    split_ifs
    · exact hH0 _
    · rw [γ.target, hpy]
  have h2 : (sq₂.map F.continuous).cast ha.symm hb.symm = px.trans γ₁ := by
    ext t; unfold Path.trans; dsimp [sq₂, p_left, p_top, F]
    split_ifs
    · rw [γ.source, hpx]
    · exact (hγ₁ _).symm
  have hcast : ((sq₁.map F.continuous).cast ha.symm hb.symm).Homotopic
      ((sq₂.map F.continuous).cast ha.symm hb.symm) := by
    have : ∀ {a₁ b₁ a₂ b₂ : Z} {u v : Path a₁ b₁}, u.Homotopic v → (h₁ : a₂ = a₁) → (h₂ : b₂ = b₁) →
        (u.cast h₁ h₂).Homotopic (v.cast h₁ h₂) := by rintro _ _ _ _ _ _ h rfl rfl; exact h
    exact this (hsq.map F) ha.symm hb.symm
  rwa [h1, h2] at hcast

/-! ## Relative `π₁` transport across `StratRetract` and `DiskAttachment` -/

theorem inv3_of_retract_up {A B K : Set (W U)} (s : Side) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ⊆ B) (hK_int : K ⊆ interiorStratum U)
    (hret : StratRetract U (B \ interior A) (frontier A ∪ K))
    (hrel : RelativePi1Zero (A ∩ sideSet U s) (A ∪ K) (inter_subset_left.trans subset_union_left)) :
    RelativePi1Zero (B ∩ sideSet U s) B inter_subset_left := by
  have hAK_B : A ∪ K ⊆ B := union_subset hAB (subset_union_right.trans (hret.1.trans diff_subset))
  obtain ⟨H, hH0, hH1, _, hHs⟩ := global_core_retract hA hB hAB hret
  have hK_disj : Disjoint K (sideSet U s) := by
    rw [disjoint_left]; intro w hw hs
    apply hK_int hw; cases s with | bottom => exact Or.inl hs | top => exact Or.inr hs
  intro x y γ
  let px : Path x ⟨(H (1, ⟨x.val, x.property.1⟩)).val,
      ⟨(H (1, ⟨x.val, x.property.1⟩)).property, hHs s 1 _ x.property.2⟩⟩ :=
    ⟨⟨fun t => ⟨(H (t, ⟨x.val, x.property.1⟩)).val,
        ⟨(H (t, ⟨x.val, x.property.1⟩)).property, hHs s t _ x.property.2⟩⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val (hH0 _)), rfl⟩
  let py : Path y ⟨(H (1, ⟨y.val, y.property.1⟩)).val,
      ⟨(H (1, ⟨y.val, y.property.1⟩)).property, hHs s 1 _ y.property.2⟩⟩ :=
    ⟨⟨fun t => ⟨(H (t, ⟨y.val, y.property.1⟩)).val,
        ⟨(H (t, ⟨y.val, y.property.1⟩)).property, hHs s t _ y.property.2⟩⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val (hH0 _)), rfl⟩
  have hx1A : (H (1, ⟨x.val, x.property.1⟩)).val ∈ A :=
    (hH1 _).resolve_right fun hK => disjoint_left.mp hK_disj hK (hHs s 1 _ x.property.2)
  have hy1A : (H (1, ⟨y.val, y.property.1⟩)).val ∈ A :=
    (hH1 _).resolve_right fun hK => disjoint_left.mp hK_disj hK (hHs s 1 _ y.property.2)
  let x₁ : ↥(A ∩ sideSet U s) := ⟨(H (1, ⟨x.val, x.property.1⟩)).val, hx1A, hHs s 1 _ x.property.2⟩
  let y₁ : ↥(A ∩ sideSet U s) := ⟨(H (1, ⟨y.val, y.property.1⟩)).val, hy1A, hHs s 1 _ y.property.2⟩
  let γ₁ : Path (inc _ (A ∪ K) (inter_subset_left.trans subset_union_left) x₁)
      (inc _ (A ∪ K) (inter_subset_left.trans subset_union_left) y₁) :=
    ⟨⟨fun t => ⟨(H (1, γ t)).val, hH1 (γ t)⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk γ.continuous))).subtype_mk _⟩,
      Subtype.ext (congrArg (fun b => (H (1, b)).val) γ.source),
      Subtype.ext (congrArg (fun b => (H (1, b)).val) γ.target)⟩
  obtain ⟨δ₁, hδ₁⟩ := hrel x₁ y₁ γ₁
  let iAB : C((A ∩ sideSet U s : Set (W U)), (B ∩ sideSet U s : Set (W U))) :=
    ⟨fun w => ⟨w.val, hAB w.property.1, w.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  let δ : Path x y := (px.trans (δ₁.map iAB.continuous)).trans py.symm
  refine ⟨δ, ?_⟩
  let iAKB : C((A ∪ K : Set (W U)), B) := ⟨fun w => ⟨w.val, hAK_B w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let iB := inc (B ∩ sideSet U s) B inter_subset_left
  have hsq : (γ.trans (py.map iB.continuous)).Homotopic
      ((px.map iB.continuous).trans (γ₁.map iAKB.continuous)) :=
    homotopy_square H hH0 γ (px.map iB.continuous) (fun _ => rfl)
      (py.map iB.continuous) (fun _ => rfl) (γ₁.map iAKB.continuous) (fun _ => rfl)
  have hγ_eq : γ.Homotopic (((px.map iB.continuous).trans (γ₁.map iAKB.continuous)).trans
      (py.map iB.continuous).symm) := by
    apply Path.Homotopic.Quotient.eq.mp
    have hq := Path.Homotopic.Quotient.eq.mpr hsq
    have hq' := congrArg (fun p => p.trans (⟦py.map iB.continuous⟧.symm)) hq
    simpa only [Path.Homotopic.Quotient.mk''_eq_mk, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] using hq'
  have hδ₁_B : (γ₁.map iAKB.continuous).Homotopic ((δ₁.map iAB.continuous).map iB.continuous) :=
    hδ₁.map iAKB
  have hEq : δ.map iB.continuous =
      ((px.map iB.continuous).trans ((δ₁.map iAB.continuous).map iB.continuous)).trans
        (py.map iB.continuous).symm := by
    simp only [δ, Path.map_trans, Path.map_symm]
  rw [hEq]
  exact hγ_eq.trans (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) hδ₁_B)
    (Path.Homotopic.refl _))

theorem inv3_of_retract_down {A B K : Set (W U)} (s : Side) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ⊆ B) (hK_int : K ⊆ interiorStratum U)
    (hret : StratRetract U (B \ interior A) (frontier A ∪ K))
    (hrel : RelativePi1Zero (B ∩ sideSet U s) B inter_subset_left) :
    RelativePi1Zero (A ∩ sideSet U s) (A ∪ K) (inter_subset_left.trans subset_union_left) := by
  have hAK_B : A ∪ K ⊆ B := union_subset hAB (subset_union_right.trans (hret.1.trans diff_subset))
  obtain ⟨H, _, hH1, hHfix, hHs⟩ := global_core_retract hA hB hAB hret
  have hK_disj : Disjoint K (sideSet U s) := by
    rw [disjoint_left]; intro w hw hs
    apply hK_int hw; cases s with | bottom => exact Or.inl hs | top => exact Or.inr hs
  let r : C(B, (A ∪ K : Set (W U))) := ⟨fun b => ⟨(H (1, b)).val, hH1 b⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let iAKB : C((A ∪ K : Set (W U)), B) := ⟨fun w => ⟨w.val, hAK_B w.property⟩, continuous_subtype_val.subtype_mk _⟩
  intro x y γ
  let xB : ↥(B ∩ sideSet U s) := ⟨x.val, hAB x.property.1, x.property.2⟩
  let yB : ↥(B ∩ sideSet U s) := ⟨y.val, hAB y.property.1, y.property.2⟩
  obtain ⟨δ₀, hδ₀⟩ := hrel xB yB (γ.map iAKB.continuous)
  let δ : Path x y :=
    ⟨⟨fun t => ⟨(H (1, ⟨(δ₀ t).val, (δ₀ t).property.1⟩)).val,
        (hH1 _).resolve_right (fun hK => disjoint_left.mp hK_disj hK (hHs s 1 _ (δ₀ t).property.2)),
        hHs s 1 _ (δ₀ t).property.2⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp δ₀.continuous).subtype_mk _)))).subtype_mk _⟩,
      Subtype.ext (by
        have hs : (⟨(δ₀ 0).val, (δ₀ 0).property.1⟩ : B) = ⟨x.val, hAB x.property.1⟩ :=
          Subtype.ext (congrArg Subtype.val δ₀.source)
        change (H (1, ⟨(δ₀ 0).val, _⟩)).val = x.val
        rw [hs]; exact congrArg Subtype.val (hHfix 1 _ (Or.inl x.property.1))),
      Subtype.ext (by
        have ht : (⟨(δ₀ 1).val, (δ₀ 1).property.1⟩ : B) = ⟨y.val, hAB y.property.1⟩ :=
          Subtype.ext (congrArg Subtype.val δ₀.target)
        change (H (1, ⟨(δ₀ 1).val, _⟩)).val = y.val
        rw [ht]; exact congrArg Subtype.val (hHfix 1 _ (Or.inl y.property.1)))⟩
  refine ⟨δ, ?_⟩
  have h1 : (γ.map iAKB.continuous).map r.continuous = γ := by
    ext t; exact congrArg Subtype.val (hHfix 1 ⟨(γ t).val, hAK_B (γ t).property⟩ (γ t).property)
  have h2 : (δ₀.map (inc (B ∩ sideSet U s) B inter_subset_left).continuous).map r.continuous =
      δ.map (inc (A ∩ sideSet U s) (A ∪ K) (inter_subset_left.trans subset_union_left)).continuous := by
    ext t; rfl
  have hmap := hδ₀.map r
  have ha : r (iAKB (inc _ (A ∪ K) _ x)) = inc _ (A ∪ K) _ x :=
    Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl x.property.1)))
  have hb : r (iAKB (inc _ (A ∪ K) _ y)) = inc _ (A ∪ K) _ y :=
    Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl y.property.1)))
  have hcast : (((γ.map iAKB.continuous).map r.continuous).cast ha.symm hb.symm).Homotopic
      (((δ₀.map (inc (B ∩ sideSet U s) B inter_subset_left).continuous).map r.continuous).cast ha.symm hb.symm) := by
    have : ∀ {a₁ b₁ a₂ b₂ : (A ∪ K : Set (W U))} {u v : Path a₁ b₁}, u.Homotopic v → (h₁ : a₂ = a₁) → (h₂ : b₂ = b₁) →
        (u.cast h₁ h₂).Homotopic (v.cast h₁ h₂) := by rintro _ _ _ _ _ _ h rfl rfl; exact h
    exact this hmap ha.symm hb.symm
  have hc1 : ((γ.map iAKB.continuous).map r.continuous).cast ha.symm hb.symm = γ := by
    ext t; exact congrArg Subtype.val (hHfix 1 ⟨(γ t).val, hAK_B (γ t).property⟩ (γ t).property)
  have hc2 : ((δ₀.map (inc (B ∩ sideSet U s) B inter_subset_left).continuous).map r.continuous).cast ha.symm hb.symm =
      δ.map (inc (A ∩ sideSet U s) (A ∪ K) (inter_subset_left.trans subset_union_left)).continuous := by
    ext t; rfl
  rwa [hc1, hc2] at hcast

end Poincare4D.H1.Handle.I5C
