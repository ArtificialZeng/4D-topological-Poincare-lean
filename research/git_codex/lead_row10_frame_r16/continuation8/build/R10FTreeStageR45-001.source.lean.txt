import R10FArcStageR45

/-!
# T4 (Part 3d) — Protected `Stage Q 5` Finite Tree Engulfing & Smooth 2-Disk Push

Extends the unconditional smooth engulfing engine of `R10FArcPushR45`–`R10FArcStageR45`:
1. `smooth_engulf_finite_tree_in_protected_stage_R45`: transfers unconditional finite smooth
   embedded tree engulfing (`smooth_engulf_finite_tree_R45`) via `interiorAtlasDiffeomorph`
   to ANY protected open neighborhood `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5`,
   producing a smooth `𝓡∂ 4`-diffeomorphism `Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U`.
2. `exists_supported_rect_push_prod`: compactly supported smooth diffeomorphism of
   `ℝ × (ℝ × V)` pushing a 2-disk strip `Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {0})` onto the full
   2-disk `Icc u₀ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {0})`, supported inside any open product neighborhood
   `Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball 0 r)` (Freedman §5 slit-complement 2-disk
   engulfing step).
3. `smooth_engulf_chart_disk_R45`: extends `exists_supported_rect_push_prod` across any
   smooth slice chart `e : OpenPartialHomeomorph W (ℝ × (ℝ × V))` to a global diffeomorphism
   `Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W` fixing `(e.symm '' O)ᶜ` pointwise.
4. `smooth_disk_push_E4_nonvacuous`: concrete non-vacuous smooth 2-disk engulfing in `E₄`
   pushing `[0, 1/4] × [-1/4, 1/4] × {0}` inside `unitOpen E₄` across the 2-disk
   `[0, 3] × [-1/4, 1/4] × {0}` while fixing `{x | x 0 ≤ 0}` pointwise.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open R43 (unitOpen)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "H4" => EuclideanHalfSpace 4
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

section ProtectedStageTree

/-- Transfers unconditional finite smooth embedded tree engulfing via
`interiorAtlasDiffeomorph` to ANY protected open set `U : Opens (Stage Q 5)` avoiding
`physicalBoundary Q 5`, returning a genuine `𝓡∂ 4`-diffeomorphism `Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U`. -/
theorem smooth_engulf_finite_tree_in_protected_stage_R45 {Q : LevelTree} (G : SmoothStage Q 5)
    (U : Opens (Stage Q 5)) (hU : (U : Set (Stage Q 5)) ⊆ (physicalBoundary Q 5)ᶜ) :
    letI := G.charts
    letI := G.manifold
    haveI : BoundarylessManifold (𝓡∂ 4) U := boundaryless_protected_open_stage_R45 G U hU
    ∀ {B₀ C : Set U}, IsOpen B₀ → IsClosed C →
      ∀ (A : ℕ → Set U), IsClosed (A 0) → A 0 ⊆ B₀ →
      ∀ (N : ℕ) (γ : ℕ → ℝ → U),
        (letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 4) ∞ (M := U)
         ∀ i < N, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) ∞ (γ i)) →
        (∀ i < N, γ i 0 ∈ A i) →
        (∀ i < N, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ C ∪ A i) →
        (∀ i < N, A (i + 1) = A i ∪ γ i '' Icc (0 : ℝ) 1) →
        ∃ Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U,
          EqOn Φ id C ∧ EqOn Φ.symm id C ∧ A N ⊆ Φ '' B₀ := by
  letI := G.charts
  letI := G.manifold
  haveI : BoundarylessManifold (𝓡∂ 4) U := boundaryless_protected_open_stage_R45 G U hU
  letI : ChartedSpace E₄ U := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 4) ∞ (M := U)
  letI : IsManifold 𝓘(ℝ, E₄) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞ (M := U)
  intro B₀ C hB₀ hC A hA0c hA0s N γ hγ hroot havoid hstep
  let d : U ≃ₘ⟮𝓡∂ 4, 𝓘(ℝ, E₄)⟯ U :=
    DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 4) ∞ (M := U)
  have hd (x : U) : d x = x := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph_apply _ _ x
  have hds (x : U) : d.symm x = x := by
    have := d.symm_apply_apply x; rwa [hd x] at this
  obtain ⟨Φ_int, hfix, hfixs, hcov⟩ :=
    smooth_engulf_finite_tree_R45 hB₀ hC A hA0c hA0s N γ hγ hroot havoid hstep
  refine ⟨d.trans (Φ_int.trans d.symm), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · change d.symm (Φ_int (d x)) = x; rw [hd x, hfix hx, id_eq, hds x]
  · change d.symm (Φ_int.symm (d x)) = x; rw [hd x, hfixs hx, id_eq, hds x]
  · intro x hx
    obtain ⟨y, hyB, hy⟩ := hcov hx
    refine ⟨y, hyB, ?_⟩
    change d.symm (Φ_int (d y)) = x; rw [hd y, hy, hds x]

end ProtectedStageTree

section SmoothTwoDiskPush

/-- Compactly supported smooth 2-disk push in `ℝ × (ℝ × V)`: pushes the base collar
`Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {0})` across the entire 2-disk `Icc u₀ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {0})`
by an ambient diffeomorphism supported inside `Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball 0 r)`. -/
theorem exists_supported_rect_push_prod {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {u₀ u₁ v₂ v₃ y₀ y₁ δ r : ℝ}
    (hu₀₁ : u₀ < u₁) (hu₁₂ : u₁ < v₂) (hv₂₃ : v₂ < v₃)
    (hy : y₀ ≤ y₁) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ (f : (ℝ × (ℝ × V)) ≃ₘ[ℝ] (ℝ × (ℝ × V))) (K : Set (ℝ × (ℝ × V))),
      IsCompact K ∧ K ⊆ Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r) ∧
      EqOn f id Kᶜ ∧ EqOn f.symm id Kᶜ ∧
      Icc u₀ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)}) ⊆ f '' (Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)})) := by
  let O : Set (ℝ × (ℝ × V)) := Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r)
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_ball)
  let T : ℝ := v₂ - u₁
  have hT : 0 < T := sub_pos.mpr hu₁₂
  let C : Set (ℝ × (ℝ × (ℝ × V))) :=
    Icc (0 : ℝ) T ×ˢ (Icc u₁ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)}))
  have hC : IsCompact C :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
  have hCO : C ⊆ univ ∩ univ ×ˢ O := by
    rintro ⟨t, x, y, w⟩ ⟨_, hx, hy', hw⟩
    rw [mem_singleton_iff] at hw
    refine ⟨trivial, trivial, ⟨lt_of_lt_of_le hu₀₁ hx.1, lt_of_le_of_lt hx.2 hv₂₃⟩,
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ?_⟩
    rw [hw]; exact mem_ball_self hr
  let W : ℝ × (ℝ × (ℝ × V)) → ℝ × (ℝ × V) := fun _ => ((1 : ℝ), ((0 : ℝ), (0 : V)))
  let L : Submodule ℝ (ℝ × (ℝ × V)) := LinearMap.ker (LinearMap.snd ℝ ℝ (ℝ × V))
  let γ : (Icc y₀ y₁) → ℝ → ℝ × (ℝ × V) := fun p t => (u₁ + t, (p.val, (0 : V)))
  have hγ_cont : ∀ p : Icc y₀ y₁, ContinuousOn (γ p) (Icc 0 T) := fun _ =>
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
  have hγ_deriv : ∀ (p : Icc y₀ y₁) (t : ℝ), t ∈ Ico 0 T →
      HasDerivWithinAt (γ p) (W (t, γ p t)) (Ici t) t := fun p t _ => by
    have h1 : HasDerivAt (fun s : ℝ => u₁ + s) 1 t := (hasDerivAt_id t).const_add u₁
    exact (h1.prodMk (hasDerivAt_const t (p.val, (0 : V)))).hasDerivWithinAt
  have hγ_mem : ∀ (p : Icc y₀ y₁) (t : ℝ), t ∈ Icc 0 T → (t, γ p t) ∈ C := fun p t ht =>
    ⟨ht, ⟨by linarith [ht.1], by linarith [ht.2]⟩, p.property, mem_singleton _⟩
  obtain ⟨Φ, _, _, hΦ0, hΦγ, _, hΦL, K, hKc, hKO, hKfix⟩ :=
    Diffeomorph.exists_contDiff_compact_isotopy_eqOn_integralCurve_of_mem_submodule
      hO isOpen_univ hC hCO (W := W) contDiffOn_const
      (S := (∅ : Set (ℝ × (ℝ × V)))) (fun _ _ h => False.elim h) L (fun _ _ => rfl)
      (a := 0) hγ_cont hγ_deriv hγ_mem
  let f : (ℝ × (ℝ × V)) ≃ₘ[ℝ] (ℝ × (ℝ × V)) := Φ T
  have hf_snd (s y : ℝ) : (f (s, (y, (0 : V)))).2 = (y, (0 : V)) := by
    have hL : (f (s, (y, (0 : V))) - (s, (y, (0 : V)))).2 = 0 := hΦL T (s, (y, (0 : V)))
    exact sub_eq_zero.mp hL
  refine ⟨f, K, hKc, hKO, (hKfix T).1, (hKfix T).2, ?_⟩
  rintro ⟨x, y, w⟩ ⟨hx, hy', hw⟩
  rw [mem_singleton_iff] at hw; subst hw
  have hf_u1 : f (u₁, (y, (0 : V))) = (v₂, (y, (0 : V))) := by
    have h := hΦγ ⟨y, hy'⟩ T ⟨hT.le, le_rfl⟩
    rw [hΦ0] at h
    simpa [f, γ, T] using h
  have hf_u0 : f (u₀, (y, (0 : V))) = (u₀, (y, (0 : V))) := by
    apply (hKfix T).1; intro hmem; exact (lt_irrefl u₀) (hKO hmem).1.1
  let g : ℝ → ℝ := fun s => (f (s, (y, (0 : V)))).1
  have hg_cont : Continuous g :=
    continuous_fst.comp (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hIVT : Icc u₀ v₂ ⊆ g '' Icc u₀ u₁ := by
    have h := intermediate_value_Icc hu₀₁.le hg_cont.continuousOn
    simpa [g, hf_u0, hf_u1] using h
  obtain ⟨s, hs, hgs⟩ := hIVT hx
  refine ⟨(s, (y, (0 : V))), ⟨hs, hy', mem_singleton _⟩, ?_⟩
  exact Prod.ext hgs (hf_snd s y)

/-- Chart-straightened smooth 2-disk engulfing step in ANY smooth boundaryless manifold `W`:
engulfs `e.symm '' (Icc u₀ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {0}))` from any set `B` containing the base
collar `e.symm '' (Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {0}))`, fixing `(e.symm '' O)ᶜ` pointwise. -/
theorem smooth_engulf_chart_disk_R45
    {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace W] [T2Space W] [ChartedSpace E W]
    (e : OpenPartialHomeomorph W (ℝ × (ℝ × V)))
    (he_to : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (ℝ × V)) ∞ e e.source)
    (he_inv : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × V)) 𝓘(ℝ, E) ∞ e.symm e.target)
    {u₀ u₁ v₂ v₃ y₀ y₁ δ r : ℝ}
    (hu₀₁ : u₀ < u₁) (hu₁₂ : u₁ < v₂) (hv₂₃ : v₂ < v₃)
    (hy : y₀ ≤ y₁) (hδ : 0 < δ) (hr : 0 < r)
    (hOt : Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r) ⊆ e.target)
    (hBase_t : Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)}) ⊆ e.target)
    {B : Set W} (hplug : e.symm '' (Icc u₀ u₁ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)})) ⊆ B) :
    ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Φ id (e.symm '' (Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r)))ᶜ ∧
      EqOn Φ.symm id (e.symm '' (Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r)))ᶜ ∧
      e.symm '' (Icc u₀ v₂ ×ˢ (Icc y₀ y₁ ×ˢ {(0 : V)})) ⊆ Φ '' B := by
  obtain ⟨f, K, hKc, hKO, hfix, hfixs, hcov⟩ :=
    exists_supported_rect_push_prod (V := V) hu₀₁ hu₁₂ hv₂₃ hy hδ hr
  obtain ⟨Φ, hΦ_on, hΦ_off, hΦs_off⟩ :=
    extendPartialChartProd e he_to he_inv f hKc (hKO.trans hOt) hfix hfixs
  have hKsub : e.symm '' K ⊆ e.symm '' (Ioo u₀ v₃ ×ˢ (Ioo (y₀ - δ) (y₁ + δ) ×ˢ ball (0 : V) r)) :=
    image_mono hKO
  refine ⟨Φ, fun x hx => hΦ_off (fun h => hx (hKsub h)),
    fun x hx => hΦs_off (fun h => hx (hKsub h)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hcov hp
  have hqt : q ∈ e.target := hBase_t hq
  refine ⟨e.symm q, hplug ⟨q, hq, rfl⟩, ?_⟩
  rw [hΦ_on _ (e.map_target hqt)]
  exact congrArg (fun u => e.symm (f u)) (e.right_inv hqt)

/-- Non-vacuous smooth 2-disk engulfing in `E₄`: pushes the collar `[0, 1/4] × [-1/4, 1/4] × {0}`
inside `unitOpen E₄` across `[0, 3] × [-1/4, 1/4] × {0}`, fixing `{x | x 0 ≤ 0}` pointwise. -/
theorem smooth_disk_push_E4_nonvacuous :
    let D : Set E₄ := {x | x 0 ∈ Icc (0 : ℝ) 3 ∧ x 1 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) ∧ x 2 = 0 ∧ x 3 = 0}
    ∃ Φ : E₄ ≃ₘ[ℝ] E₄, EqOn Φ id {x : E₄ | x 0 ≤ 0} ∧ D ⊆ Φ '' (unitOpen E₄ : Set E₄) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let eqv : (ℝ × (ℝ × E2)) ≃L[ℝ] E₄ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2 0, p.2.2 1]
        invFun := fun x => (x 0, (x 1, WithLp.toLp 2 ![x 2, x 3]))
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
        left_inv := fun p => by
          apply Prod.ext; · rfl
          · apply Prod.ext; · rfl
            · ext i; fin_cases i <;> rfl
        right_inv := fun x => by ext i; fin_cases i <;> rfl }
  let eqvD : E₄ ≃ₘ[ℝ] (ℝ × (ℝ × E2)) := eqv.symm.toDiffeomorph
  obtain ⟨f, K, _, hKO, hfix, _, hcov⟩ :=
    exists_supported_rect_push_prod (V := E2) (u₀ := 0) (u₁ := 1 / 4) (v₂ := 3) (v₃ := 4)
      (y₀ := -(1 / 4)) (y₁ := 1 / 4) (δ := 1 / 4) (r := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Φ : E₄ ≃ₘ[ℝ] E₄ := eqvD.trans (f.trans eqvD.symm)
  refine ⟨Φ, fun x hx => ?_, fun x hx => ?_⟩
  · have hnotK : eqvD x ∉ K := fun hm => by
      have hpos : (0 : ℝ) < (eqvD x).1 := (hKO hm).1.1
      change (0 : ℝ) < x 0 at hpos; linarith [show x 0 ≤ 0 from hx]
    change eqvD.symm (f (eqvD x)) = x
    rw [hfix hnotK, id_eq, eqvD.symm_apply_apply]
  · have hpt : eqvD x ∈ Icc (0 : ℝ) 3 ×ˢ (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ {(0 : E2)}) := by
      refine ⟨hx.1, hx.2.1, ?_⟩
      rw [mem_singleton_iff]; ext i; fin_cases i
      · exact hx.2.2.1
      · exact hx.2.2.2
    obtain ⟨q, hq, hfq⟩ := hcov hpt
    refine ⟨eqvD.symm q, ?_, ?_⟩
    · change eqv q ∈ ball (0 : E₄) 1; rw [mem_ball_zero_iff]
      have hq2 : q.2.2 = 0 := mem_singleton_iff.mp hq.2.2
      have hsq : ∑ i : Fin 4, ((eqv q) i) ^ 2 < 1 := by
        rw [Fin.sum_univ_four]
        have h0 : (eqv q) 0 = q.1 := rfl
        have h1 : (eqv q) 1 = q.2.1 := rfl
        have h2 : (eqv q) 2 = 0 := by change q.2.2 0 = 0; rw [hq2]; rfl
        have h3 : (eqv q) 3 = 0 := by change q.2.2 1 = 0; rw [hq2]; rfl
        rw [h0, h1, h2, h3]; nlinarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2]
      have hnorm : ‖eqv q‖ = Real.sqrt (∑ i : Fin 4, ((eqv q) i) ^ 2) := by
        simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      rw [hnorm]; exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hsq)
    · change eqvD.symm (f (eqvD (eqvD.symm q))) = x
      rw [eqvD.apply_symm_apply, hfq, eqvD.symm_apply_apply]

end SmoothTwoDiskPush

end Poincare4D.R10F.R45
