import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade01C_BeltFamily
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade03_ScheduledTwists
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04B_LowerAndCancel
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05B_CollarFinalize
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05D_BirthBounds
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_BeltArcTransits
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05F_PreparedTwists

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm trade assembly: preparation of the shared middle level

This module establishes the simultaneous source, belt-circle and strip product
data needed by both directed trades. It does not assert the frontier theorem
before the two directed trades have actually been constructed.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-- Explicit small adapted Morse chart at every original critical.
The germs will be required both for trajectory non-stationarity audits
and for the final surviving-chart certificates. -/
def W2SwarmAdaptedMorseCharts5D (T : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  ∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p →
    ∃ (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (R : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ (CappedInterior U) ∧
      p ∈ φ.source ∧ φ p = 0 ∧ 0 < R ∧ Metric.closedBall 0 R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall 0 R,
        T.F_self (φ.symm y).1 = T.F_self p.1 + morseQuad (T.critIdx p).1 5 y) ∧
      (∀ y ∈ Metric.closedBall 0 R, chartVec φ T.X_self.toFun y = morseGrad2 (T.critIdx p).1 y)

/-- The retained adapted charts certify stationary criticals in
each direction, as required by the exact original belt-arc theorem. -/
theorem w2_swarm_adapted_chart_zero_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hcharts : W2SwarmAdaptedMorseCharts5D T) :
    (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.toFun (e x) = 0) ∧
    (∀ x : CappedInterior U, IsCriticalPt 5 ((W2DirectedMorseData5D.reverse T).F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.neg.toFun (e x) = 0) := by
  have hforward : ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
      ∃ e : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ (CappedInterior U) ∧ x ∈ e.source ∧
          chartVec e T.X_self.toFun (e x) = 0 := by
    intro x hx
    obtain ⟨φ,R,hφ,hsrc,hzero,hR,_,_,hX⟩ := hcharts x hx
    refine ⟨φ,hφ,hsrc,?_⟩
    rw [hzero,hX 0 (Metric.mem_closedBall_self hR.le)]
    unfold morseGrad2 morseGradVec
    ext j
    simp
  refine ⟨hforward,?_⟩
  intro x hx
  obtain ⟨e,he,hes,hz⟩ := hforward x ((w2_reverse_crit_iff T x).mp hx)
  refine ⟨e,he,hes,?_⟩
  have hn : chartVec e T.X_self.neg.toFun (e x) = -chartVec e T.X_self.toFun (e x) := by
    unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
    rw [e.left_inv hes,map_smul,map_smul,neg_one_smul]
  rw [hn,hz,neg_zero]

/-- The actual regular strip around the common middle level of a leveled
wall-trapped source. No change of the source function or field is made. -/
theorem w2_swarm_middle_strip_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel S.toBoundedSpread) :
    Nonempty (W2SwarmStripProduct5D (S.F_self ∘ Subtype.val) S.F_self_smooth_int
      S.X_self (9 / 4) (((2 : Fin 5).1 : ℝ) + 1 / 2) (11 / 4)
      (S.toBoundedSpread.regular_five_levels 2)) := by
  have hN : ∀ x : CappedInterior U, ∃ N : ℕ, S.r_sm x.1 < S.slabCut (2 * N + 2) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (S.r_sm x.1)
    refine ⟨N, ?_⟩
    have h := (S.slabCut_Ioo (2 * N + 2)).1
    push_cast at h
    linarith
  have hPos : ∀ x : CappedInterior U, (9 / 4 : ℝ) ≤ S.F_self x.1 →
      S.F_self x.1 ≤ 11 / 4 → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x := by
    intro x h1 h2
    apply (S.X_self_pos x).mpr
    intro hc
    have he := hSame x hc
    change S.F_self x.1 = ((S.critIdx x).1 : ℝ) at he
    have hn : (S.critIdx x).1 < 6 := (S.critIdx x).isLt
    have hnat : (S.critIdx x).1 ≤ 2 ∨ 3 ≤ (S.critIdx x).1 := by omega
    rcases hnat with h | h
    · have h' : ((S.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast h
      linarith
    · have h' : (3 : ℝ) ≤ ((S.critIdx x).1 : ℝ) := by exact_mod_cast h
      linarith
  have hmid : ∃ x : CappedInterior U,
      (S.F_self ∘ Subtype.val) x = (((2 : Fin 5).1 : ℝ) + 1 / 2) := by
    -- The vertical segment over any point of the top end is a path from
    -- the lower to the upper boundary.
    let u := eU.symm 0
    let γ : Path (cappedBottom U u.1) (cappedTop U u) :=
      { toFun := fun t => ⟨(u.1, t), by
          change _ ∨ u.1 ∈ U
          exact Or.inr u.2⟩
        continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk (fun _ => Or.inr u.2)
        source' := rfl
        target' := rfl }
    let f : unitInterval → ℝ := S.F_self ∘ γ
    have hf : Continuous f := S.F_self_continuous.comp γ.continuous
    have h0 : f 0 = -(1 / 2 : ℝ) := by simp [f, S.F_self_bot]
    have h1 : f 1 = (11 / 2 : ℝ) := by simp [f, S.F_self_top]
    have hconn : IsPreconnected (Set.range f) := isPreconnected_range hf
    have hmid_mem : (((2 : Fin 5).1 : ℝ) + 1 / 2) ∈ Set.range f :=
      hconn.ordConnected.out ⟨0, h0⟩ ⟨1, h1⟩ (by norm_num)
    obtain ⟨t, ht⟩ := hmid_mem
    have hInt := S.toBoundedSpread.mem_cappedInterior_of_F_Ioo
      (w := γ t) (by change -(1 / 2 : ℝ) < f t; rw [ht]; norm_num)
      (by change f t < (11 / 2 : ℝ); rw [ht]; norm_num)
    exact ⟨⟨γ t, hInt⟩, ht⟩
  exact w2_swarm_wallTrapped_strip_product_5d S.F_self_smooth_int S.r_sm_smooth_int
    S.slabCut_strictMono hN (fun k => (S.δ_wall_bounds k).1) S.X_self_walls
    (by norm_num) (by norm_num)
    (fun k => S.toBoundedSpread.compact_int_band_sublevel (S.slabCut k) _ _ (by norm_num) (by norm_num))
    hPos (S.toBoundedSpread.regular_five_levels 2) hmid

/-- Simultaneously adapt the source to the exact Morse charts and obtain the
two mutually disjoint families of belt-crossing circles. The same adapted
source provides the regular strip used in the subsequent collar twists. -/
theorem w2_swarm_adapted_belt_and_strip_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (hNo05 : W2No05 S.toBoundedSpread)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.F_self = S.F_self ∧ T.critIdx = S.critIdx ∧
      W2SwarmAdaptedMorseCharts5D T ∧
      let I₁ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 1}
      let I₄ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 4}
      ∃ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) i.1)
        (dataHi : ∀ j : I₄, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) j.1),
        (∀ i₁ i₂ : I₁, i₁ ≠ i₂ → ∀ θ₁ θ₂ : ℝ, (dataLo i₁).γ θ₁ ≠ (dataLo i₂).γ θ₂) ∧
        (∀ j₁ j₂ : I₄, j₁ ≠ j₂ → ∀ θ₁ θ₂ : ℝ, (dataHi j₁).γ θ₁ ≠ (dataHi j₂).γ θ₂) ∧
        (∀ (i : I₁) (j : I₄) (θ₁ θ₂ : ℝ), (dataLo i).γ θ₁ ≠ (dataHi j).γ θ₂) ∧
        Nonempty (W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int
          T.X_self (9 / 4) (((2 : Fin 5).1 : ℝ) + 1 / 2) (11 / 4)
          (T.toBoundedSpread.regular_five_levels 2)) := by
  obtain ⟨T, C', φ, R, hW, hr, _, _, hF, hi, hsrc, hzero, hsm, hsms, hquad, hR, hcb, _, hmodel⟩ :=
    exists_morseGrad2_adapted_structure_5d S C
  have hNo05' : W2No05 T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change (T.critIdx p).1 ≠ 0 ∧ (T.critIdx p).1 ≠ 5
    rw [hF] at hp
    rw [hi]
    exact hNo05 p hp
  have hSame' : W2SameLevel T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change T.F_self p.1 = ((T.critIdx p).1 : ℝ)
    rw [hF] at hp
    rw [hF, hi]
    exact hSame p hp
  let e : {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p} →
      {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} :=
    fun p => ⟨p.1, by rw [← hF]; exact p.2⟩
  obtain ⟨dataLo, dataHi, hlo, hhi, hcross⟩ := w2_swarm_belt_circle_family_5d T C' hNo05'
    (W2HasControlledEndPaths5D.congr_radius hEnd hr) hSame' (φ ∘ e) (R ∘ e)
    (fun p => hsrc (e p)) (fun p => hzero (e p)) (fun p => hsm (e p)) (fun p => hsms (e p))
    (fun p y hy => by
      change T.F_self ((φ (e p)).symm y).1 = T.F_self p.1.1 + morseQuad (T.critIdx p.1).1 5 y
      rw [congrFun hF ((φ (e p)).symm y).1, congrFun hF p.1.1, congrFun hi p.1]
      exact hquad (e p) y hy)
    (fun p => hR (e p)) (fun p => hcb (e p))
    (fun p y hy => by rw [hi]; exact hmodel (e p) y hy)
  have hcharts : W2SwarmAdaptedMorseCharts5D T := by
    intro p hp
    let q := e ⟨p,hp⟩
    have hsub : Metric.closedBall (0 : Euc 5) (R q / 2) ⊆ (φ q).target :=
      (Metric.closedBall_subset_closedBall (half_le_self (hR q).le)).trans (hcb q)
    refine ⟨φ q,R q/2,mem_maximalAtlas_of_contMDiffOn (φ q) (hsm q) (hsms q),
      hsrc q,hzero q,half_pos (hR q),hsub,?_,?_⟩
    · intro y hy
      rw [hF,hi]
      exact hquad q y (hsub hy)
    · intro y hy
      rw [hi]
      exact hmodel q y hy
  exact ⟨T, C', hW, hr, hF, hi, hcharts, dataLo, dataHi, hlo, hhi, hcross, w2_swarm_middle_strip_5d T hSame'⟩

/-- Instantiate the simultaneous adapted source, the complete belt
index families, the regular strip, both births, and the scheduled
twists from the original leveled source. The output retains the exact
transit data and protected sets needed for the cancellation engine. -/
theorem w2_swarm_adapted_belt_birth_twist_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (hNo05 : W2No05 S.toBoundedSpread)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.F_self = S.F_self ∧ T.critIdx = S.critIdx ∧
      W2SwarmAdaptedMorseCharts5D T ∧
      let I₁ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 1}
      let I₄ := {p : CappedInterior U // IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∧ (T.critIdx p).1 = 4}
      ∃ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) i.1)
        (dataHi : ∀ j : I₄, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) j.1)
        (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int
          T.X_self (9/4) (((2 : Fin 5).1 : ℝ)+1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2)),
        W2SwarmBeltBirthTwistOutput5D T strip I₁ I₄ Subtype.val Subtype.val dataLo dataHi := by
  obtain ⟨T,C',hW,hr,hF,hi,hcharts,dataLo,dataHi,hlo,hhi,hcross,⟨strip⟩⟩ :=
    w2_swarm_adapted_belt_and_strip_5d S C hNo05 hEnd hSame
  have hSame' : W2SameLevel T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change T.F_self p.1 = ((T.critIdx p).1 : ℝ)
    rw [hF] at hp
    rw [hF,hi]
    exact hSame p hp
  exact ⟨T,C',hW,hr,hF,hi,hcharts,dataLo,dataHi,strip,
    w2_swarm_belt_birth_twist_5d T hδ hSame' strip _ _ Subtype.val Subtype.val
      Subtype.val_injective Subtype.val_injective (fun i => i.2.1) (fun i => i.2.1)
      (fun i => i.2.2) (fun i => i.2.2) dataLo dataHi hlo hhi hcross⟩

#print axioms w2_swarm_adapted_chart_zero_5d
#print axioms w2_swarm_middle_strip_5d
#print axioms w2_swarm_adapted_belt_and_strip_5d
#print axioms w2_swarm_adapted_belt_birth_twist_5d
end Poincare4DModern.Outer
