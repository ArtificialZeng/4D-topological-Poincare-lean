import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscBottomCollar5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscProjection5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Descending actual trajectories from below a locally lowest index-one
saddle to the genuine bottom collar, with bounded radial displacement. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- In a compact radial window with no critical point below height `c`,
the actual descending flow from any point of the smaller window strictly
below `c` reaches the bottom collar after finite time. Appending its
vertical collar path gives a controlled bottom path staying below `c`. -/
theorem w2_exists_trade_descend_to_bottom_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (r₀ R c : ℝ) (hc₀ : -(1/2:ℝ) < c) (hc₁ : c < 11/2)
    (hNo : ∀ x : CappedInterior U, |S.r_sm x.1-r₀| ≤ R+4 →
      S.F_self x.1 < c → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (z : CappedInterior U) (hzr : |S.r_sm z.1-r₀| ≤ R) (hzF : S.F_self z.1 < c) :
    ∃ (x : P) (μ : Path z.1 (cappedBottom U x)),
      ∀ t, |S.r_sm (μ t)-r₀| ≤ R+4 ∧ S.F_self (μ t) < c := by
  obtain ⟨a,ha,hac,hBottom⟩ := w2_exists_trade_bottom_collar_paths_5d S C (r₀+R+4) c hc₀
  have hzr' : S.r_sm z.1 ≤ r₀+R+4 := by linarith [(abs_le.mp hzr).2]
  by_cases hzlow : S.F_self z.1 ≤ a
  · obtain ⟨μ,hμ⟩ := hBottom z.1 hzr' hzlow
    exact ⟨z.1.1.1,μ,fun t => ⟨by rw [(hμ t).1]; exact hzr.trans (by linarith), (hμ t).2⟩⟩
  let M := CappedInterior U
  let A := W2DirectedMorseData5D.reverse S
  let F : M → ℝ := A.F_self ∘ Subtype.val
  let r : M → ℝ := S.r_sm ∘ Subtype.val
  let A₀ : ℝ := 5-S.F_self z.1
  let B₀ : ℝ := 5-a
  have hA₀ : -(1/2:ℝ) < A₀ := by dsimp [A₀]; linarith [hc₁,hzF]
  have hB₀ : B₀ < 11/2 := by dsimp [B₀]; linarith
  have hAz : A₀ = F z := rfl
  have hAB : A₀ < B₀ := by dsimp [A₀,B₀]; linarith [lt_of_not_ge hzlow]
  obtain ⟨Y,W,Kcut,Φ,hK,hW,hKW,hWK,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hpos,hspread,htrap⟩ :=
    exists_w2_directed_annular_band_cutoff_flow_5d S A (w2_directed_reverse_spread S)
      r₀ R A₀ B₀ (A₀-1) (B₀+1) 1 (by norm_num) hA₀ hB₀ (by linarith) (by linarith)
  let K : Set M := {u | |r u-r₀| ≤ R+4 ∧ A₀ ≤ F u ∧ F u ≤ B₀}
  have hNoK (u : M) (hu : u ∈ K) : ¬ IsCriticalPt 5 F u := by
    have hr := hu.1
    have hFu := hu.2.1
    change |S.r_sm u.1-r₀| ≤ R+4 at hr
    change 5-S.F_self z.1 ≤ 5-S.F_self u.1 at hFu
    have hlow : S.F_self u.1 < c := lt_of_le_of_lt (by linarith) hzF
    have hn := hNo u hr hlow
    exact fun hc => hn ((w2_reverse_crit_iff S u).mp hc)
  have hFK : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F := A.F_self_smooth_int
  have hΦcont (t : ℝ) : Continuous (Φ t) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hder (t : ℝ) : HasDerivAt (fun s => F (Φ s z)) (Y.lieDeriv F (Φ t z)) t :=
    (hΦcurve z).hasDerivAt_comp isOpen_univ hFK (Set.mem_univ t)
  have hmono : Monotone (fun t => F (Φ t z)) := by
    apply monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt)
    intro t
    rw [(hder t).deriv]
    exact hnn _
  have hhit : ∃ T ≥ 0, F (Φ T z) = B₀ := by
    by_contra hn
    have hbd (t : ℝ) (ht : 0≤t) : F (Φ t z) ≤ B₀ := by
      by_contra hnot
      have hF0 : F (Φ 0 z) ≤ B₀ := by rw [hΦ0,←hAz]; exact hAB.le
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht (hFK.continuous.comp (htimecont z)).continuousOn
        ⟨hF0,(lt_of_not_ge hnot).le⟩
      exact hn ⟨s,hs.1,he⟩
    have htr (t : ℝ) (ht : 0≤t) : Φ t z ∈ K := by
      have hm := hmono ht
      change F (Φ 0 z) ≤ F (Φ t z) at hm
      rw [hΦ0,←hAz] at hm
      exact htrap z hzr t hm (hbd t ht)
    obtain ⟨p,hp,hpc,_⟩ := w2_exists_critical_cluster_of_compact_trap_5d Y F hFK hnn Φ hΦ0
      hΦadd hΦcont hΦcurve z B₀ hbd hK htr (fun p hp hn => hpos p (hKW hp) hn)
    exact hNoK p hp hpc
  obtain ⟨T,hT,hFT⟩ := hhit
  have htraj (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Φ t z ∈ K := by
    have hlo := hmono ht.1
    have hhi := hmono ht.2
    change F (Φ 0 z) ≤ F (Φ t z) at hlo
    change F (Φ t z) ≤ F (Φ T z) at hhi
    rw [hΦ0,←hAz] at hlo
    rw [hFT] at hhi
    exact htrap z hzr t hlo hhi
  let w := Φ T z
  have hwK : w ∈ K := htraj _ ⟨hT,le_rfl⟩
  have hwF : S.F_self w.1 = a := by
    change 5-S.F_self w.1 = 5-a at hFT
    linarith
  have hwr : S.r_sm w.1 ≤ r₀+R+4 := by
    have hh := (abs_le.mp hwK.1).2
    change S.r_sm w.1-r₀ ≤ R+4 at hh
    linarith
  obtain ⟨ν,hν⟩ := hBottom w.1 hwr hwF.le
  let α : Path z.1 w.1 := {
    toFun := fun t => (Φ (T*(t:ℝ)) z).1
    continuous_toFun := continuous_subtype_val.comp ((htimecont z).comp (continuous_const.mul continuous_subtype_val))
    source' := by simp [hΦ0]
    target' := by simp [w] }
  have hα (t : unitInterval) : |S.r_sm (α t)-r₀| ≤ R+4 ∧ S.F_self (α t) < c := by
    have htt : T*(t:ℝ) ∈ Set.Icc 0 T := by
      constructor
      · exact mul_nonneg hT t.2.1
      · calc T*(t:ℝ) ≤ T*1 := mul_le_mul_of_nonneg_left t.2.2 hT
            _ = T := mul_one _
    have hh := htraj _ htt
    refine ⟨hh.1,?_⟩
    have hlow := hh.2.1
    change 5-S.F_self z.1 ≤ 5-S.F_self (α t) at hlow
    linarith
  refine ⟨w.1.1.1,α.trans ν,?_⟩
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hα _
  · exact ⟨by rw [(hν _).1]; exact hwK.1,(hν _).2⟩

#print axioms w2_exists_trade_descend_to_bottom_5d
end Poincare4DModern.Outer
