import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FiniteWhitneyHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WholeBandWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OuterSlotTransverse4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite full strict-interior actual hit set of the prepared mixed
Whitney disc. Compact inner lens plus the finite explicit outer
boundary-twist slots account for every hit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section WholeFinite

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

private lemma wholeLens_compact {ε : ℝ} (hε : 0 < ε) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0:Euc 2) 1) := by
  refine (isCompact_closedBall (0:Euc 2) 1).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε).continuousOn.mono ?_)
  intro u hu
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0:Fin 2)
  have hb : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1+ε^2
  rw [← sq_abs]; nlinarith [abs_nonneg (u 0),sq_pos_of_pos hε]

/-- The actual whole-interior sheet-labelled hit set is finite. This uses
the proven prepared output properties: all non-slot hits occur in a
compact strict interior subset; slot intersections have unique original
sphere parameters. -/
theorem wholeWhitney_finite_hits
    (k : D.κ) {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ) (hρlt : ρ < 1/4) (hρS : ρ ≤ D.stripRadius k)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ
      (Metric.thickening ρ parabLensBdry4D))
    (hΦbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]))
    (hlamε : 34 * W.lam_box < (3/4:ℝ)*W.ε)
    (hlamρ : 81 * W.lam_box < ρ/8)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (houterD : ∀ p ∈ parabLensInt2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1-W.ε^2/8) →
      ∀ i (x : ClosedD2), W.wCore p ≠ (S.F₁ i).core x)
    (houterG : ∀ p ∈ parabLensInt2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1-W.ε^2/8) →
      ∀ i (u : SphereS2), W.wCore p = (S.G₁ i).core u →
      i = (D.pair k).sphere ∧ ∃ j : Fin W.m.natAbs,
        p 0 = -(1/4:ℝ) + ((j.1:ℝ)+1/2)/(2*(W.m.natAbs:ℝ)) ∧
        p 1 = 1-(p 0)^2-W.lam_box) :
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite := by
  classical
  let A := lensInnerMap W.ε '' Metric.closedBall (0:Euc 2) 1
  have hA : IsCompact A := wholeLens_compact W.hε_pos
  have hεlt : W.ε < 1/4 := by linarith [W.hε_le.trans (min_le_right _ _)]
  have hAint : A ⊆ parabLensInt2D := by
    rintro p ⟨u,hu,rfl⟩
    exact lensInnerMap_mem_intLens W.hε_pos hεlt hu
  let E : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
  have hE : ContDiff ℝ ∞ E := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff
    · exact contDiff_const
  let V := E ⁻¹' Metric.thickening W.r_W parabLens4D
  have hV : IsOpen V := Metric.isOpen_thickening.preimage hE.continuous
  have hAV : A ⊆ V := by
    intro p hp
    have hh := parabLensInt2D_subset_parabLens2D (hAint hp)
    exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hh.1,hh.2.1,hh.2.2⟩
  have hsm : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ W.wCore V :=
    W.contMDiffOn_Ψ.comp hE.contMDiff.contMDiffOn (fun p hp => hp)
  have hAfinite := stage3_finite_actual_core_hits_on_compact S hA hV hAV hsm
    (fun p hp => htrD p (hAint hp)) (fun p hp => htrG p (hAint hp))
  let c (j : Fin W.m.natAbs) : ℝ := -(1/4:ℝ) + ((j.1:ℝ)+1/2)/(2*(W.m.natAbs:ℝ))
  let p_j (j : Fin W.m.natAbs) : Euc 2 := WithLp.toLp 2 ![c j,1-(c j)^2-W.lam_box]
  let q_j (j : Fin W.m.natAbs) : Euc 2 := WithLp.toLp 2 ![W.lam_box,c j]
  let slots : Set (Euc 2 × SheetDom ι) := Set.range
    (fun j : Fin W.m.natAbs => (p_j j,Sum.inr ((D.pair k).sphere,D.sphereStripParam k (q_j j))))
  have hslots : slots.Finite := Set.finite_range _
  refine (hAfinite.union hslots).subset ?_
  rintro ⟨p,a⟩ ⟨hp,he⟩
  change p ∈ A ∧ W.wCore p = sheetCore S.F₁ S.G₁ a ∨ (p,a) ∈ slots
  by_cases hpA : p ∈ A
  · exact Or.inl ⟨hpA,he⟩
  · have hpout : p ∉ lensInnerMap W.ε '' Metric.ball (0:Euc 2) (1-W.ε^2/8) := by
      intro h
      exact hpA (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε]))) h)
    rcases a with ⟨i,x⟩|⟨i,u⟩
    · exact False.elim (houterD p hp hpout i x he)
    · obtain ⟨_,j,hs,ht⟩ := houterG p hp hpout i u he
      have heq : p = p_j j := by
        ext z; fin_cases z
        · exact hs
        · change p 1 = 1-(c j)^2-W.lam_box
          exact ht.trans (by rw [show p 0 = c j from hs])
      obtain ⟨_,_,_,_,huniq,_⟩ := D.actual_outer_twist_slot k W
        hρ hρlt hρS hΦsm hΦbij hG hlamε hlamρ j
      have hnew : W.wCore (p_j j) = (S.G₁ i).core u := by rw [← heq]; exact he
      have hu := huniq i u hnew
      exact Or.inr ⟨j,Prod.ext heq.symm (congrArg Sum.inr hu)⟩

end Stage3MixedWhitneyArcs
end WholeFinite

#print axioms Stage3MixedWhitneyArcs.wholeWhitney_finite_hits
end Poincare4DModern.Core
