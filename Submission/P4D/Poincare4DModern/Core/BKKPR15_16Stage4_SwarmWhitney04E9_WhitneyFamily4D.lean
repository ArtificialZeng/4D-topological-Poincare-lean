import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E8_DPAvoidPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E9 — the Whitney disc family: seven of the fifteen Whitney fields

For the general-position A4 family `F : SwarmW04EGPFamily A` (Module 04E6) this module chooses, for
every Whitney pair `k`, the disc of Module 04E8 (`exists_whitney_unconditional`, level window
`(1/4, 1/2)`) and proves the two family fields that were still missing:

- `whitney_small`: the thickening is `stage4PieceRadius_A3`-small. It lies in A4's carrier, which is
  `p1aPreparedDiscWhitneyRadius`-small, plus finitely many Casson pieces `F'_l ∪ G'_l`, which are
  `p1aPreparedCassonRadius`-small. Each `F'_l` meets the carrier and each `G'_l` meets its `F'_l`
  (`diag`). The library star-union lemma `hasControlDiameter_star_union`, applied twice, closes
  the radius budget (`swarmW04E_discW_le_chain`, `swarmW04E_casson_le_chain2`).
- `whitney_lf`: local finiteness. Every disc is control-small and anchored in its A4 carrier (its
  boundary circle lies on the carrier), and the carriers are locally finite (`W_lf`). The library
  lemma `stage3_locallyFinite_anchored_carriers` applies.

**`SwarmW04EGPFamily.exists_whitneyFamily`** therefore produces, unconditionally and at the exact types
of `SwarmW02WhitneyDiscData`, the fields `b_W`, `whitney`, `whitney_small`, `whitney_lf`,
`whitney_bij_fderiv`, `whitney_dp_open` and `whitney_finite_dp`, together with the boundary formula
`x ↦ W.wCore (lensInnerMap ε (κ x))` used by the outer collar.

NOT done here: `b_W_pw`, `b_W_K`, `outerCollar`, `pair_in_collar` and the four collar bookkeeping
fields (see the report, §0000.7).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Radii

lemma swarmW04E_fine_le (x : ControlRadius) (t : HalfLine) : p1aFineStage3Radius x t ≤ x t := by
  refine (p1aFineStage3Radius_le_outer x t).trans ?_
  unfold p1aRebasedOuterRadius
  exact (chainControlRadius_le_self _ _ t).trans
    ((chainControlRadius_le_self _ _ t).trans (chainControlRadius_le_self _ _ t))

lemma swarmW04E_discW_le_chain (x : ControlRadius) (t : HalfLine) :
    p1aPreparedDiscWhitneyRadius x t ≤ chainControlRadius x 3 (by omega) t := by
  unfold p1aPreparedDiscWhitneyRadius
  exact chainControlRadius_mono_radius (swarmW04E_fine_le x) _ t

lemma swarmW04E_casson_le_chain2 (x : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius x t ≤
      chainControlRadius (chainControlRadius x 3 (by omega)) 3 (by omega) t := by
  unfold p1aPreparedCassonRadius stage3WhitneySourceRadius
  refine (chainControlRadius_le_self _ _ t).trans ?_
  refine (chainControlRadius_mono_radius (stage3WhitneyLoopRadius_le_self _) _ t).trans ?_
  exact chainControlRadius_mono_radius (swarmW04E_discW_le_chain x) _ t

end Radii

section Small

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}

/-- **Radius budget.** A set inside a `p1aPreparedDiscWhitneyRadius x`-small carrier plus Casson
pieces whose discs meet the carrier is `x`-small. -/
theorem swarmW04E_small_of_range {x : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius x)) {X : Set M}
    (hX : HasControlDiameter r (p1aPreparedDiscWhitneyRadius x) X) {I : Set ι}
    (hI : ∀ l ∈ I, (Set.range (A.F l).framing ∩ X).Nonempty) {S : Set M}
    (hS : S ⊆ X ∪ ⋃ l ∈ I, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing)) :
    HasControlDiameter r x S := by
  have hB : ∀ l : ι, HasControlDiameter r (chainControlRadius x 3 (by omega))
      (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
    intro l
    have hun := hasControlDiameter_star_union (ε := chainControlRadius x 3 (by omega))
      (A := Set.range (A.F l).framing) (B := fun _ : Unit => Set.range (A.G l).framing)
      (hasControlDiameter_mono_radius (swarmW04E_casson_le_chain2 x) (A.F_small l))
      (fun _ => hasControlDiameter_mono_radius (swarmW04E_casson_le_chain2 x) (A.G_small l))
      (fun _ => by
        obtain ⟨y, u, h⟩ := A.diag l
        exact ⟨(A.F l).core y, (A.F l).range_core_subset ⟨y, rfl⟩,
          h ▸ (A.G l).range_core_subset ⟨u, rfl⟩⟩)
    refine HasControlDiameter.mono ?_ hun
    rintro v (hv | hv)
    · exact Or.inl hv
    · exact Or.inr (mem_iUnion.mpr ⟨(), hv⟩)
  have hstar := hasControlDiameter_star_union (ε := x) (A := X)
    (B := fun l : I => Set.range (A.F l.1).framing ∪ Set.range (A.G l.1).framing)
    (hasControlDiameter_mono_radius (swarmW04E_discW_le_chain x) hX) (fun l => hB l.1)
    (fun l => by
      obtain ⟨m, hm1, hm2⟩ := hI l.1 l.2
      exact ⟨m, hm2, Or.inl hm1⟩)
  refine HasControlDiameter.mono ?_ hstar
  intro v hv
  rcases hS hv with h | h
  · exact Or.inl h
  · obtain ⟨l, hl, hvl⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hvl⟩)

/-- **The Whitney disc family** for the general-position A4 family: seven of the fifteen Whitney
fields of `SwarmW02WhitneyDiscData`, unconditionally, at the exact types. -/
theorem SwarmW04EGPFamily.exists_whitneyFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A) :
    ∃ (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (Wd : ∀ k, CInfFramedDisc (b_W k)) (κ : F.D.κ → ℝ),
      (∀ k, κ k ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) ∧
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap)
          (handleToEuc4 p))) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      (∀ k (x : ClosedD2), (x : Euc 2) ∈ BoundaryS1 →
        (Wd k).core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ k • (x : Euc 2)))) := by
  have hk : ∀ k : F.D.κ, ∃ κ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      ∃ (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)) (Wd : CInfFramedDisc b_W),
      SwarmW04EDiscBij Wd ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → Wd.core z₁ = Wd.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ Wd.core zz.1 = Wd.core zz.2}.Finite ∧
      (∀ x : ClosedD2, (x : Euc 2) ∈ BoundaryS1 →
        Wd.core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ • (x : Euc 2)))) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range Wd.framing) := by
    intro k
    have hε := swarmW04D_eps_lt (F.W k)
    have hε0 := (F.W k).hε_pos
    obtain ⟨κ, hκI, b_W, Wd, hb, hdo, hdf, hbd, I, -, hImeet, hr⟩ :=
      F.exists_whitney_unconditional k (κ₁ := 1 / 4) (κ₂ := 1 / 2) (by norm_num) (by norm_num)
        (by nlinarith)
    exact ⟨κ, hκI, b_W, Wd, hb, hdo, hdf, hbd,
      swarmW04E_small_of_range A (F.W k).small hImeet hr⟩
  choose κ hκ b_W Wd hb hdo hdf hbd hsmall using hk
  refine ⟨b_W, Wd, κ, hκ, hsmall, ?_, hb, hdo, hdf, hbd⟩
  -- local finiteness via the A4 carriers
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
    (B := fun k => (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) F.W_lf
    (fun k => ?_) (stage4PieceRadius_A3 η_fill) hsmall
  set x₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hx₀_def
  have hx₀n : ‖x₀‖ = 1 := by rw [hx₀_def, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hx₀D : x₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hx₀n.le
  have hx₀S : x₀ ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr hx₀n
  have hε := swarmW04D_eps_lt (F.W k)
  have hε0 := (F.W k).hε_pos
  have hpin : lensInnerMap (F.W k).ε (κ k • x₀) ∈ swarmW04InnerDisc (F.W k).ε := by
    refine ⟨κ k • x₀, mem_closedBall_zero_iff.mpr ?_, rfl⟩
    rw [norm_smul, hx₀n, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [(hκ k).1])]
    have := (hκ k).2
    nlinarith
  refine ⟨(Wd k).core ⟨x₀, hx₀D⟩, ?_, (Wd k).range_core_subset ⟨_, rfl⟩⟩
  rw [hbd k ⟨x₀, hx₀D⟩ hx₀S]
  exact ⟨_, Metric.self_subset_thickening (F.W k).hrW_pos _
    (swarmW04_inner_mem_lens hε0 hε hpin), rfl⟩

end Small

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_small_of_range
#print axioms Poincare4DModern.Core.SwarmW04EGPFamily.exists_whitneyFamily
