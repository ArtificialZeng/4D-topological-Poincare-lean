-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05C_StripBirths.lean (sha256 06332dabec67ee335a49091c91f7a99961d1e0f9c8671e14fba0d4fd51df3e4f), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_02A_BirthAdapted5D
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_03_ScheduledTwists
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_04A_CancelCore

/-!
# Swarm trade: placing the simultaneous births in the regular strip

Birth centers are lifted from the common four-dimensional level into
independently selected height intervals. Local finiteness and pairwise
disjointness of the birth domains follow from the actual strip product
and the finite radial anchor sublevels.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

theorem w2_swarm_place_strip_births_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (hr : Continuous r)
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {l c u : ℝ} (hlc : l < c) (hcu : c < u)
    (hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    (strip : W2SwarmStripProduct5D F hF X l c u hreg)
    {R D : ℝ}
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → |r (γ b) - r (γ a)| ≤ R)
    (a : ι → ℝ) (ha : ∀ s, {i : ι | a i ≤ s}.Finite)
    (y : ι → {x : M // F x = c}) (hy : Function.Injective y)
    (hyr : ∀ i, |r (y i).1 - a i| ≤ D)
    (h η : ι → ℝ) (hη : ∀ i, 0 < η i)
    (hh : ∀ i, l < h i - η i ∧ h i + η i < u)
    (O : ι → Set {x : M // F x = c}) (hO : ∀ i, IsOpen (O i)) (hyO : ∀ i, y i ∈ O i) :
    let p₀ := fun i => strip.Ψ (y i, h i)
    ∃ W : ι → Set M,
      (∀ i, IsOpen (W i)) ∧ (∀ i, p₀ i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
      (∀ i x, x ∈ W i → |F x - h i| < η i ∧ |r x - a i| < D + R + 1 ∧ strip.π_M4 x ∈ O i) ∧
      Nonempty (W2SwarmBirthData5D F X p₀ W η) := by
  intro p₀
  let _ : ChartedSpace Euc4 {x : M // F x = c} := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c} := (regular_level_is_smooth_4manifold hF hreg).1
  have hh' : ∀ i, h i ∈ Set.Ioo l u := fun i => ⟨by linarith [(hh i).1, hη i], by linarith [(hh i).2, hη i]⟩
  have hp₀F : ∀ i, F (p₀ i) = h i := fun i => (strip.hΨ_inv (y i) (h i) (hh' i)).2
  have hp₀π : ∀ i, strip.π_M4 (p₀ i) = y i := fun i => (strip.hΨ_inv (y i) (h i) (hh' i)).1
  have hp₀inj : Function.Injective p₀ := fun i j hij => hy (by
    rw [← hp₀π i, ← hp₀π j, hij])
  have hp₀rad : ∀ i, |r (p₀ i) - a i| ≤ R + D := by
    intro i
    have hs := strip.radial_spread ⟨hlc, hcu⟩ hband hspread (y i) (hh' i)
    calc
      |r (p₀ i) - a i| = |(r (p₀ i) - r (y i).1) + (r (y i).1 - a i)| := by ring_nf
      _ ≤ |r (p₀ i) - r (y i).1| + |r (y i).1 - a i| := abs_add_le _ _
      _ ≤ R + D := add_le_add hs (hyr i)
  let K : ι → Set M := fun i => {p₀ i}
  have hKc : ∀ i, IsCompact (K i) := fun _ => isCompact_singleton
  have hKlf : LocallyFinite K :=
    w2_swarm_locallyFinite_of_radial_bound hr ha (D := R + D) fun i x hx => by
      have he : x = p₀ i := hx
      rw [he]
      exact hp₀rad i
  have hKpw : Pairwise (Disjoint on K) := fun i j hij =>
    Set.disjoint_left.mpr fun x hx hx' => hij (hp₀inj ((show x = p₀ i from hx).symm.trans (show x = p₀ j from hx')))
  let U := {x : M | l < F x ∧ F x < u}
  have hU : IsOpen U := (isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)
  let W₀ : ι → Set M := fun i =>
    (U ∩ strip.π_M4 ⁻¹' O i) ∩
      {x : M | |F x - h i| < η i ∧ |r x - a i| < D + R + 1}
  have hW₀open : ∀ i, IsOpen (W₀ i) := fun i =>
    (strip.hπ_sm.continuousOn.isOpen_inter_preimage hU (hO i)).inter
      ((isOpen_lt (hF.continuous.sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hr.sub continuous_const).abs continuous_const))
  have hKsub : ∀ i, K i ⊆ W₀ i := fun i x hx => by
    have he : x = p₀ i := hx
    subst x
    refine ⟨⟨by change F (p₀ i) ∈ Set.Ioo l u; rw [hp₀F]; exact hh' i,
      by change strip.π_M4 (p₀ i) ∈ O i; rw [hp₀π]; exact hyO i⟩, ?_, ?_⟩
    · rw [hp₀F, sub_self, abs_zero]; exact hη i
    · linarith [hp₀rad i]
  obtain ⟨W,hWopen,hKW,hWW₀,hWpw⟩ := w2_swarm_disjoint_open_nhds_of_compact_lf hKc hKpw hKlf hW₀open hKsub
  have hpW : ∀ i, p₀ i ∈ W i := fun i => hKW i rfl
  have hWlf : LocallyFinite W :=
    w2_swarm_locallyFinite_of_radial_bound hr ha (D := D + R + 1)
      fun i x hx => (hWW₀ i hx).2.2.le
  have hpPos : ∀ i, 0 < X.lieDeriv F (p₀ i) := fun i => by
    apply hband
    · rw [hp₀F]; exact (hh' i).1
    · rw [hp₀F]; exact (hh' i).2
  exact ⟨W,hWopen,hpW,hWpw,hWlf,
    fun i x hx => ⟨(hWW₀ i hx).2.1,(hWW₀ i hx).2.2,(hWW₀ i hx).1.2⟩,
    w2_swarm_simultaneous_adapted_23_birth_5d hF hnn hpos p₀ hpPos W hWopen hpW hWpw hWlf η hη⟩

/-- Separate the complete circle images, not just their marked points.
This supplies the protected middle-level neighborhoods required when
placing the two birth families. -/
theorem w2_swarm_disjoint_circle_neighborhoods
    {N ι : Type} [MetricSpace N] {r : N → ℝ} (hr : Continuous r)
    (a : ι → ℝ) (ha : ∀ s, {i : ι | a i ≤ s}.Finite)
    {D : ℝ} (γ : ι → ℝ → N)
    (hγ : ∀ i, Continuous (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hrad : ∀ i t, |r (γ i t) - a i| ≤ D)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t) :
    ∃ O : ι → Set N, (∀ i, IsOpen (O i)) ∧
      (∀ i, Set.range (γ i) ⊆ O i) ∧
      Pairwise (Disjoint on O) ∧ LocallyFinite O ∧
      (∀ i x, x ∈ O i → |r x - a i| < D + 1) := by
  let K : ι → Set N := fun i => Set.range (γ i)
  have hKc : ∀ i, IsCompact (K i) := fun i => by
    have he := (hper i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0
    rw [← show γ i '' Set.Icc 0 (0 + 2 * Real.pi) = K i from he]
    exact isCompact_Icc.image (hγ i)
  have hKlf : LocallyFinite K :=
    w2_swarm_locallyFinite_of_radial_bound hr ha (D := D) fun i x hx => by
      obtain ⟨t, ht⟩ := hx
      rw [← ht]
      exact hrad i t
  have hKpw : Pairwise (Disjoint on K) := fun i j hij =>
    Set.disjoint_left.mpr (by rintro _ ⟨s, rfl⟩ ⟨t, ht⟩; exact hdisj i j hij s t ht.symm)
  let V : ι → Set N := fun i => {x | |r x - a i| < D + 1}
  have hV : ∀ i, IsOpen (V i) := fun i =>
    isOpen_lt (hr.sub continuous_const).abs continuous_const
  have hKV : ∀ i, K i ⊆ V i := fun i x hx => by
    obtain ⟨t, ht⟩ := hx
    change |r x - a i| < D + 1
    rw [← ht]
    linarith [hrad i t]
  obtain ⟨O, hO, hKO, hOV, hOpw⟩ :=
    w2_swarm_disjoint_open_nhds_of_compact_lf hKc hKpw hKlf hV hKV
  have hOlf := w2_swarm_locallyFinite_of_radial_bound hr ha (D := D + 1)
    (S := O) fun i x hx => (show |r x - a i| < D + 1 from hOV i hx).le
  exact ⟨O, hO, hKO, hOpw, hOlf, fun i x hx => hOV i hx⟩

#print axioms w2_swarm_place_strip_births_5d
#print axioms w2_swarm_disjoint_circle_neighborhoods
end Poincare4DModern.Outer.Close6
