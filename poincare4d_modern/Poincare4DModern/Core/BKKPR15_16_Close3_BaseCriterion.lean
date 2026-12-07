import Poincare4DModern.Core.BKKPR15_16_Close3_ForcedBase

/-!
# Exact criterion for separating the fixed-profile retained bases

The unavoidable-carrier test is sufficient as well as necessary for
the retained-base separation subproblem alone. It makes no assertion
about torus gluing, upper stages or duals.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem close3_thinNormalScale_sub_zero (ρ a s : ℝ) (hρ : 0 ≤ ρ) :
    |thinNormalScale ρ a s - thinNormalScale 0 a s| ≤ ρ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (close3_thinNormalScale_zero_le ρ a s hρ))]
  unfold thinNormalScale
  nlinarith only [mul_nonneg hρ (Real.smoothTransition.nonneg ((s-a)/((1-a)/2)))]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}

/-- The parameter carrier is compact. -/
theorem P1APunctureChoice_piece.close3ForcedBase_compact
    (C : P1APunctureChoice_piece Q k) : IsCompact C.close3ForcedBase := by
  let hCD : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let hSH : CompactSpace StandardHandle := inferInstance
  apply IsCompact.image _ (Q.S.whitney k).framing.continuous
  have hRcl : IsClosed {p : StandardHandle | ∀ j, C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖} := by
    rw [show {p : StandardHandle | ∀ j, C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖} =
      ⋂ j : Fin C.g, {p : StandardHandle | C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖} by
        ext p
        simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  have hWcl : IsClosed {p : StandardHandle |
      ‖(p.2:Euc2)‖ ≤ thinNormalScale 0 (2 * Q.bandStart k) (2 * ‖(p.1:Euc2)‖)} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd).norm
      ((contDiff_thinNormalScale 0 _).continuous.comp
        (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).norm)))
  exact (hRcl.inter hWcl).isCompact

/-- Maximum admissible puncture sizes are enough for the base-separation
problem whenever it has a solution. -/
def P1APunctureChoice_piece.close3MaxSizes (C : P1APunctureChoice_piece Q k) : C.Sizes :=
  ⟨C.radiusMax, fun j => ⟨C.radiusMax_pos j, le_rfl⟩⟩

/-- If an open neighborhood contains the zero-width carrier, the literal
fixed-profile base at all sufficiently small positive widths lies there. -/
theorem P1APunctureChoice_piece.close3_exists_width
    (C : P1APunctureChoice_piece Q k)
    {V : Set M} (hV : IsOpen V) (hCV : C.close3ForcedBase ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ε →
      ((Q.S.whitney k).extMap ∘ preparedThinMap ρ (Q.bandStart k)) ''
        (handleToEuc4 '' {p : StandardHandle | ∀ j, C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖}) ⊆ V := by
  let hCD : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let hSH : CompactSpace StandardHandle := inferInstance
  let R : Set StandardHandle := {p | ∀ j, C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖}
  let D := (preparedThinMap 0 (Q.bandStart k) ∘ handleToEuc4) '' R
  let W := Q.S.whitney k
  let U := W.extMap ⁻¹' V
  have hU : IsOpen U := hV.preimage W.contMDiff_extMap.continuous
  have hRcl : IsClosed R := by
    rw [show R = ⋂ j : Fin C.g, {p : StandardHandle |
      C.radiusMax j ≤ ‖(p.1:Euc2)-C.u j‖} by ext p; simp [R]]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  have hThinCont : Continuous (preparedThinMap 0 (Q.bandStart k)) := by
    have heq : preparedThinMap 0 (Q.bandStart k) = fun z =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
          thinNormalScale 0 (2 * Q.bandStart k) (2 * ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).2) := by
      funext z
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, preparedThinMap_product_eq_v3]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq]
    exact euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk
      (((contDiff_thinNormalScale 0 _).continuous.comp
       (continuous_const.mul euc4FstCLM.continuous.norm)).smul euc4SndCLM.continuous))
  have hDcpt : IsCompact D :=
    hRcl.isCompact.image (hThinCont.comp isEmbedding_handleToEuc4.continuous)
  have hDsub : D ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    let s := thinNormalScale 0 (2 * Q.bandStart k) (2 * ‖(p.1:Euc2)‖)
    have hs₀ : 0 ≤ s := close3_thinNormalScale_zero_nonneg _ _
    have hs₁ : s ≤ 1 := (thinNormalScale_bounds (by norm_num : (0:ℝ) ≤ 1) _).2
    have hNorm : ‖s • (p.2:Euc2)‖ ≤ s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀]
      exact mul_le_of_le_one_right hs₀ (mem_closedBall_zero_iff.mp p.2.2)
    let p₀ : StandardHandle := (p.1, ⟨s • (p.2:Euc2),
      mem_closedBall_zero_iff.mpr (hNorm.trans hs₁)⟩)
    change W.extMap (preparedThinMap 0 (Q.bandStart k) (handleToEuc4 p)) ∈ V
    have hMap : preparedThinMap 0 (Q.bandStart k) (handleToEuc4 p) = handleToEuc4 p₀ :=
      preparedThinMap_product_eq_v3 0 _ _ _
    rw [hMap,W.extMap_eq]
    exact hCV ⟨p₀,⟨hp,hNorm⟩,rfl⟩
  obtain ⟨d,hd,hth⟩ := hDcpt.exists_thickening_subset_open hU hDsub
  refine ⟨d/2, half_pos hd, ?_⟩
  intro ρ hρ hρmax
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  change preparedThinMap ρ (Q.bandStart k) (handleToEuc4 p) ∈ U
  apply hth
  refine Metric.mem_thickening_iff.mpr ⟨preparedThinMap 0 (Q.bandStart k) (handleToEuc4 p),
    ⟨p,hp,rfl⟩, ?_⟩
  rw [dist_eq_norm]
  change ‖preparedThinMap ρ (Q.bandStart k) (euc2ProdToEuc4 ((p.1:Euc2),(p.2:Euc2))) -
      preparedThinMap 0 (Q.bandStart k) (euc2ProdToEuc4 ((p.1:Euc2),(p.2:Euc2)))‖ < d
  rw [preparedThinMap_product_eq_v3,preparedThinMap_product_eq_v3]
  let a := 2 * Q.bandStart k
  let s := 2 * ‖(p.1:Euc2)‖
  have hn := norm_euc2ProdToEuc4_sub_le (p.1:Euc2)
    (thinNormalScale ρ a s • (p.2:Euc2)) (p.1:Euc2)
    (thinNormalScale 0 a s • (p.2:Euc2))
  rw [sub_self,norm_zero,zero_add,← sub_smul,norm_smul,Real.norm_eq_abs] at hn
  have hle : |thinNormalScale ρ a s - thinNormalScale 0 a s| * ‖(p.2:Euc2)‖ ≤ ρ :=
    (mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp p.2.2)).trans
      (close3_thinNormalScale_sub_zero ρ a s hρ.le)
  exact (hn.trans hle).trans_lt (hρmax.trans_lt (by linarith))

/-- Exact base-only separation criterion for every fixed prepared input.
The forward implication holds for arbitrary sizes; the reverse uses
maximum sizes and small positive scales. -/
theorem close3_fixedBase_pairwise_iff
    (Q : P1APreparedStage3Output_piece η_fill P)
    (C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k) :
    (∃ (δ : ∀ k, (C k).Sizes)
      (ρ : ∀ k, ((C k).baseFamily (δ k)).Thinning),
      Pairwise (fun k l => Disjoint
        (((C k).baseFamily (δ k)).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j, (δ k).1 j ≤ ‖(p.1:Euc2)-(C k).u j‖}))
        (((C l).baseFamily (δ l)).F (ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j, (δ l).1 j ≤ ‖(p.1:Euc2)-(C l).u j‖})))) ↔
    Pairwise (fun k l => Disjoint (C k).close3ForcedBase (C l).close3ForcedBase) := by
  constructor
  · rintro ⟨δ,ρ,h⟩ k l hkl
    exact (h hkl).mono ((C k).close3ForcedBase_sub (δ k) _ (ρ k))
      ((C l).close3ForcedBase_sub (δ l) _ (ρ l))
  · intro h
    classical
    let hLC : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    let A (k : Q.S.κ) := (C k).close3ForcedBase
    have hSub (k : Q.S.κ) : A k ⊆ range (Q.S.whitney k).framing := image_subset_range _ _
    have hAK (k : Q.S.κ) : Disjoint (A k) (stage3WhitneyObstacle P Q.S.F') :=
      (Q.S.whitney k).disjoint_K.mono_left (hSub k)
    have hALF : LocallyFinite A := Q.S.whitney_lf.subset hSub
    have hSmall (k : Q.S.κ) : HasControlDiameter r
        (chainControlRadius (stage4LoopFillRadius_A3 η_fill) 3 (by omega)) (A k) := by
      apply hasControlDiameter_mono_radius ?_ ((Q.S.whitney_small k).mono (hSub k))
      intro t
      exact chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η_fill)
        (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) t
    obtain ⟨N,_,hAN,_,hNPW,_,_⟩ := exists_disjoint_controlled_compact_nbhds
      P.continuous_r P.proper_r Q.S.isClosed_obstacleW
      (fun k => (C k).close3ForcedBase_compact) hAK h hALF hSmall
    have hex (k : Q.S.κ) := (C k).close3_exists_width isOpen_interior (hAN k)
    choose ε hε hWidth using hex
    let δ (k : Q.S.κ) := (C k).close3MaxSizes
    let B (k : Q.S.κ) := (C k).baseFamily (δ k)
    let ρ (k : Q.S.κ) : (B k).Thinning :=
      ⟨min (ε k) (B k).ρmax, lt_min (hε k) (B k).ρmax_pos, min_le_right _ _⟩
    refine ⟨δ,ρ,?_⟩
    have hfit (k : Q.S.κ) :
        (B k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j, (δ k).1 j ≤ ‖(p.1:Euc2)-(C k).u j‖}) ⊆ N k :=
      (hWidth k (ρ k).1 (ρ k).2.1 (min_le_left _ _)).trans interior_subset
    intro k l hkl
    exact (hNPW hkl).mono (hfit k) (hfit l)

#print axioms close3_fixedBase_pairwise_iff
end Poincare4DModern.Core
