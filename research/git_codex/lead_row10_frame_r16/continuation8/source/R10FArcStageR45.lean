import R10FArcEngulfingR45
import R10FProtectedEngulfingR43
import DifferentialGeometry.Topology.Manifold.InteriorAtlas

/-!
# T4 (Part 3c) — Finite Tree Engulfing, Protected `Stage Q 5` Transfer & Curved Non-Vacuity

Builds directly on `R10FArcEngulfingR45`:
1. `smooth_engulf_finite_tree_R45`: **UNCONDITIONAL** finite smooth embedded tree engulfing
   in ANY smooth boundaryless finite-dimensional manifold `W` — inductively engulfs `N`
   smooth embedded arcs attached one by one to an already-engulfed compact core while
   fixing closed `C` pointwise.
2. `boundaryless_protected_open_stage_R45`: proves `BoundarylessManifold (𝓡∂ 4) U` for
   every open subset `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5`.
3. `smooth_engulf_arc_in_protected_stage_R45`: transfers `smooth_engulf_embedded_arc_R45`
   via `DifferentialGeometry.Manifold.interiorAtlasDiffeomorph` onto any protected open
   subset `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5`, returning a genuine
   `𝓡∂ 4`-diffeomorphism `Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U`.
4. `curved_arc_engulfing_E4_nonvacuous`: concrete non-vacuous smooth curved parabolic arc
   `t ↦ (3*t, t^2, 0, 0)` in `E₄` engulfed into `unitOpen E₄` fixing `{x | x 0 ≤ -1}`.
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

section FiniteTreeEngulfing

/-- **UNCONDITIONAL** finite smooth embedded tree engulfing in ANY smooth boundaryless
finite-dimensional manifold `W`: starting from a closed core `A 0 ⊆ B₀` (`B₀` open),
if each stage `i < N` adds a smooth embedded arc `γ i : ℝ → W` rooted in `A i`
(`γ i 0 ∈ A i`) whose half-open interior `γ i '' Ioc 0 1` avoids `C ∪ A i`, then a single
smooth diffeomorphism `Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W` fixes `C` pointwise and engulfs `A N`. -/
theorem smooth_engulf_finite_tree_R45
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace W] [T2Space W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]
    {B₀ C : Set W} (hB₀ : IsOpen B₀) (hC : IsClosed C)
    (A : ℕ → Set W) (hA0_closed : IsClosed (A 0)) (hA0_sub : A 0 ⊆ B₀)
    (N : ℕ) (γ : ℕ → ℝ → W)
    (hγ : ∀ i < N, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ i))
    (hroot : ∀ i < N, γ i 0 ∈ A i)
    (havoid : ∀ i < N, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ∉ C ∪ A i)
    (hstep : ∀ i < N, A (i + 1) = A i ∪ γ i '' Icc (0 : ℝ) 1) :
    ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Φ id C ∧ EqOn Φ.symm id C ∧ A N ⊆ Φ '' B₀ := by
  have hclosed : ∀ k ≤ N, IsClosed (A k) := by
    intro k
    induction k with
    | zero => intro _; exact hA0_closed
    | succ k ih =>
      intro hk
      rw [hstep k hk]
      exact (ih (Nat.le_of_succ_le hk)).union
        (isCompact_Icc.image (hγ k hk).isEmbedding.continuous).isClosed
  have hind : ∀ k ≤ N, ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Φ id C ∧ EqOn Φ.symm id C ∧ A k ⊆ Φ '' B₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Diffeomorph.refl 𝓘(ℝ, E) W ∞, fun _ _ => rfl, fun _ _ => rfl, by
        simpa using hA0_sub⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ, hΦfix, hΦsfix, hΦcov⟩ := ih (Nat.le_of_succ_le hk)
      have hopen : IsOpen (Φ '' B₀) := Φ.toHomeomorph.isOpenMap _ hB₀
      have hC' : IsClosed (C ∪ A k) := hC.union (hclosed k (Nat.le_of_succ_le hk))
      obtain ⟨Ψ, hΨfix, hΨsfix, hΨcov⟩ :=
        smooth_engulf_embedded_arc_R45 (hγ k hk) hopen (hΦcov (hroot k hk)) hC' (havoid k hk)
      refine ⟨Φ.trans Ψ, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · change Ψ (Φ x) = x; rw [hΦfix hx, id_eq, hΨfix (Or.inl hx)]; rfl
      · change Φ.symm (Ψ.symm x) = x; rw [hΨsfix (Or.inl hx), id_eq, hΦsfix hx]; rfl
      · rw [hstep k hk]
        have himg : (Φ.trans Ψ) '' B₀ = Ψ '' (Φ '' B₀) := image_comp Ψ Φ B₀
        rw [himg]
        rintro x (hxA | hxγ)
        · exact ⟨x, hΦcov hxA, hΨfix (Or.inr hxA)⟩
        · exact hΨcov hxγ
  exact hind N le_rfl

end FiniteTreeEngulfing

section ProtectedStageTransfer

/-- Every open subset `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5` is a
boundaryless `𝓡∂ 4`-manifold. -/
theorem boundaryless_protected_open_stage_R45 {Q : LevelTree} (G : SmoothStage Q 5)
    (U : Opens (Stage Q 5)) (hU : (U : Set (Stage Q 5)) ⊆ (physicalBoundary Q 5)ᶜ) :
    letI := G.charts
    BoundarylessManifold (𝓡∂ 4) U := by
  letI := G.charts
  refine ⟨fun x => ?_⟩
  have hnb : x.val ∉ physicalBoundary Q 5 := hU x.property
  rw [← G.boundary_eq] at hnb
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x.val).mpr hnb

/-- Transfers unconditional smooth embedded arc engulfing via `interiorAtlasDiffeomorph`
to ANY protected open set `U : Opens (Stage Q 5)` avoiding `physicalBoundary Q 5`,
returning a smooth `𝓡∂ 4`-diffeomorphism `Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U`. -/
theorem smooth_engulf_arc_in_protected_stage_R45 {Q : LevelTree} (G : SmoothStage Q 5)
    (U : Opens (Stage Q 5)) (hU : (U : Set (Stage Q 5)) ⊆ (physicalBoundary Q 5)ᶜ) :
    letI := G.charts
    letI := G.manifold
    haveI : BoundarylessManifold (𝓡∂ 4) U := boundaryless_protected_open_stage_R45 G U hU
    ∀ {γ : ℝ → U},
      (letI := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 4) ∞ (M := U)
       Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) ∞ γ) →
      ∀ {B₀ C : Set U}, IsOpen B₀ → γ 0 ∈ B₀ →
        IsClosed C → (∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C) →
        ∃ Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U,
          EqOn Φ id C ∧ EqOn Φ.symm id C ∧ γ '' Icc (0 : ℝ) 1 ⊆ Φ '' B₀ := by
  letI := G.charts
  letI := G.manifold
  haveI : BoundarylessManifold (𝓡∂ 4) U := boundaryless_protected_open_stage_R45 G U hU
  letI : ChartedSpace E₄ U := DifferentialGeometry.Manifold.interiorChartedSpace (𝓡∂ 4) ∞ (M := U)
  letI : IsManifold 𝓘(ℝ, E₄) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞ (M := U)
  intro γ hγ B₀ C hB₀ hγ0 hC hC_disj
  let d : U ≃ₘ⟮𝓡∂ 4, 𝓘(ℝ, E₄)⟯ U :=
    DifferentialGeometry.Manifold.interiorAtlasDiffeomorph (𝓡∂ 4) ∞ (M := U)
  have hd (x : U) : d x = x := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph_apply _ _ x
  have hds (x : U) : d.symm x = x := by
    have := d.symm_apply_apply x; rwa [hd x] at this
  obtain ⟨Φ_int, hfix, hfixs, hcov⟩ := smooth_engulf_embedded_arc_R45 hγ hB₀ hγ0 hC hC_disj
  refine ⟨d.trans (Φ_int.trans d.symm), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · change d.symm (Φ_int (d x)) = x
    rw [hd x, hfix hx, id_eq, hds x]
  · change d.symm (Φ_int.symm (d x)) = x
    rw [hd x, hfixs hx, id_eq, hds x]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hyB, hy⟩ := hcov ⟨t, ht, rfl⟩
    refine ⟨y, hyB, ?_⟩
    change d.symm (Φ_int (d y)) = γ t
    rw [hd y, hy, hds (γ t)]

end ProtectedStageTransfer

section CurvedArcNonVacuity

/-- Concrete non-vacuous smooth curved parabolic arc `t ↦ (3*t, t^2, 0, 0)` in `E₄`
engulfed into `unitOpen E₄` while fixing the half-space `{x | x 0 ≤ -1}` pointwise. -/
theorem curved_arc_engulfing_E4_nonvacuous :
    let γ : ℝ → E₄ := fun t => WithLp.toLp 2 ![3 * t, t ^ 2, 0, 0]
    let C : Set E₄ := {x : E₄ | x 0 ≤ -1}
    ∃ Φ : E₄ ≃ₘ[ℝ] E₄, EqOn Φ id C ∧ γ '' Icc (0 : ℝ) 1 ⊆ Φ '' (unitOpen E₄ : Set E₄) := by
  let γ₀ : ℝ → E₄ := fun t => WithLp.toLp 2 ![t, 0, 0, 0]
  let toL := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let pr (i : Fin 4) : E₄ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap
  let shearFun : E₄ → E₄ := fun x => WithLp.toLp 2 ![3 * x 0, x 1 + (x 0) ^ 2, x 2, x 3]
  let shearInv : E₄ → E₄ := fun y => WithLp.toLp 2 ![y 0 / 3, y 1 - (y 0 / 3) ^ 2, y 2, y 3]
  let shear : E₄ ≃ₘ[ℝ] E₄ :=
    { toFun := shearFun
      invFun := shearInv
      left_inv := fun x => by ext i; fin_cases i <;> simp [shearFun, shearInv] <;> ring
      right_inv := fun y => by ext i; fin_cases i <;> simp [shearFun, shearInv] <;> ring
      contMDiff_toFun := by
        have hcd : ContDiff ℝ ∞ shearFun :=
          toL.contDiff.comp (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_const.mul (pr 0).contDiff
            · exact (pr 1).contDiff.add ((pr 0).contDiff.pow 2)
            · exact (pr 2).contDiff
            · exact (pr 3).contDiff)
        exact hcd.contMDiff
      contMDiff_invFun := by
        have hcd : ContDiff ℝ ∞ shearInv :=
          toL.contDiff.comp (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact (pr 0).contDiff.div_const 3
            · exact (pr 1).contDiff.sub (((pr 0).contDiff.div_const 3).pow 2)
            · exact (pr 2).contDiff
            · exact (pr 3).contDiff)
        exact hcd.contMDiff }
  let γ : ℝ → E₄ := fun t => WithLp.toLp 2 ![3 * t, t ^ 2, 0, 0]
  have hγ_eq : γ = shear ∘ γ₀ := by
    funext t; change γ t = shearFun (γ₀ t)
    ext i; fin_cases i <;> simp [γ, γ₀, shearFun]
  let E3 := EuclideanSpace ℝ (Fin 3)
  let eqv : (ℝ × E3) ≃L[ℝ] E₄ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => WithLp.toLp 2 ![p.1, p.2 0, p.2 1, p.2 2]
        invFun := fun x => (x 0, WithLp.toLp 2 ![x 1, x 2, x 3])
        map_add' := fun p q => by ext i; fin_cases i <;> rfl
        map_smul' := fun c p => by ext i; fin_cases i <;> rfl
        left_inv := fun p => by
          apply Prod.ext; · rfl
          · ext i; fin_cases i <;> rfl
        right_inv := fun x => by ext i; fin_cases i <;> rfl }
  have hγ₀_eq : γ₀ = fun t => eqv (t, (0 : E3)) := by
    funext t; ext i; fin_cases i <;> simp [γ₀, eqv]
  have hγ₀_cont : Continuous γ₀ := by
    rw [hγ₀_eq]; exact eqv.continuous.comp (continuous_id.prodMk continuous_const)
  have hγ₀_imm : Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) ∞ γ₀ :=
    Manifold.IsImmersionOfComplement.isImmersion (F := E3) fun t =>
      Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
        hγ₀_cont.continuousAt eqv (fun s _ => by
          change γ₀ s = eqv (s, 0); exact congrFun hγ₀_eq s)
  have hγ_imm : Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E₄) ∞ γ :=
    hγ_eq ▸ hγ₀_imm.comp_diffeomorph shear
  have hγ_emb : IsEmbedding γ := by
    rw [hγ_eq]
    have h0 : IsEmbedding γ₀ := by
      have hleft : LeftInverse (fun x : E₄ => x 0) γ₀ := fun t => by simp [γ₀]
      exact hleft.isEmbedding (PiLp.continuous_apply 2 _ (0 : Fin 4)) hγ₀_cont
    exact shear.toHomeomorph.isEmbedding.comp h0
  let C : Set E₄ := {x : E₄ | x 0 ≤ -1}
  have hC : IsClosed C := isClosed_le (PiLp.continuous_apply 2 _ (0 : Fin 4)) continuous_const
  have hC_disj : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C := fun t ht hx => by
    have : 3 * t ≤ -1 := by simpa [C, γ] using hx
    linarith [ht.1]
  have hγ0 : γ 0 ∈ (unitOpen E₄ : Set E₄) := by
    change γ 0 ∈ ball (0 : E₄) 1
    have h0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
    rw [h0]; exact mem_ball_self zero_lt_one
  obtain ⟨Φ, hfix, _, hcov⟩ :=
    smooth_engulf_embedded_arc_R45 ⟨hγ_imm, hγ_emb⟩ (unitOpen E₄).isOpen hγ0 hC hC_disj
  exact ⟨Φ, hfix, hcov⟩

end CurvedArcNonVacuity

end Poincare4D.R10F.R45
