import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorEnds5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Grounding the two families of compact downward chambers. The
cap-free descending slabs ground themselves; expanding an ascending
slab by its adjacent descending slabs gives a downward-trapping window
whose central trajectories to the bottom stay inside by the proper
control map. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- The cap-free property for the two descending families, stated for
the source radial cuts only. -/
def W2DescendingGround5D (S : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  (∀ w : CappedCylinder U, S.r_sm w ≤ S.slabCut 0 →
    (connectedComponentIn {z : CappedCylinder U | S.r_sm z ≤ S.slabCut 0} w ∩
      Set.range (cappedBottom U)).Nonempty) ∧
  (∀ k : ℕ, ∀ w : CappedCylinder U, S.slabCut (2*k+1) ≤ S.r_sm w →
    S.r_sm w ≤ S.slabCut (2*k+2) →
    (connectedComponentIn {z : CappedCylinder U |
      S.slabCut (2*k+1) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2*k+2)} w ∩
      Set.range (cappedBottom U)).Nonempty)

/-- The stated locations of consecutive radial cuts imply a strict
half-unit gap, stronger than their stored quarter-unit inequality. -/
theorem w2_slabCut_half_gap (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : ℕ) :
    S.slabCut j + 1/2 < S.slabCut (j+1) := by
  have hhi := (S.slabCut_Ioo j).2
  have hlo := (S.slabCut_Ioo (j+1)).1
  push_cast at hlo
  linarith

/-- Every point in a descending single chamber is already grounded. -/
theorem w2_grounded_single_descending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (n : ℕ) (heven : Even n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 0) :
    (connectedComponentIn (slabWindow S n 0) w ∩ Set.range (cappedBottom U)).Nonempty := by
  rcases heven with ⟨k,hk⟩
  by_cases hk0 : k=0
  · have hn : n=0 := by omega
    have hEq : slabWindow S 0 0 = {z : CappedCylinder U | S.r_sm z ≤ S.slabCut 0} := by
      ext x; simp [slabWindow]
    rw [hn,hEq] at hw ⊢
    exact H.1 w hw
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let j := k-1
    have hn : n=2*j+2 := by omega
    have hEq : slabWindow S (2*j+2) 0 =
        {z : CappedCylinder U | S.slabCut (2*j+1) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2*j+2)} := by
      ext x
      simp [slabWindow,show 2*j+2-1 = 2*j+1 by omega]
    rw [hn,hEq] at hw ⊢
    exact H.2 j w hw.1 hw.2

/-- The proper homotopy to the bottom moves the smoothed radius by less
than three eighths, uniformly along the entire path. -/
theorem w2_bottom_homotopy_radius_small
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm ((singleEndProperHCobordismOfCapped hU D eU).H₀ (w,t)) - S.r_sm w| < 3/8 := by
  let H₀ := (singleEndProperHCobordismOfCapped hU D eU).H₀
  have h := S.Wctrl.track_H₀ w t 0
  change dist (S.Wctrl.r (H₀ (w,t))) (S.Wctrl.r (H₀ (w,0))) <
      δ (S.Wctrl.r (H₀ (w,t))) at h
  rw [show H₀ (w,0)=w from (singleEndProperHCobordismOfCapped hU D eU).H₀_zero w] at h
  have hh : |(S.Wctrl.r (H₀ (w,t))).1 - (S.Wctrl.r w).1| < δ (S.Wctrl.r (H₀ (w,t))) := by
    simpa [Subtype.dist_eq,Real.dist_eq] using h
  have he₁ := S.r_sm_close (H₀ (w,t))
  have he₂ := S.r_sm_close w
  have hhδ := hδ (S.Wctrl.r (H₀ (w,t)))
  rw [abs_lt] at hh he₁ he₂ ⊢
  constructor <;> linarith

/-- Expanding an ascending chamber by one slab on either side yields a
grounded downward window. Points in its outer descending slabs use the
cap-free component condition. Points in the central slab are joined
to the bottom inside this window by the given proper homotopy.
This is an actual path construction, not a new grounding hypothesis. -/
theorem w2_grounded_expanded_ascending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (n : ℕ) (hn : Odd n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 1) :
    (connectedComponentIn (slabWindow S n 1) w ∩ Set.range (cappedBottom U)).Nonempty := by
  rcases hn with ⟨j,rfl⟩
  let n := 2*j+1
  let K := slabWindow S n 1
  have hn0 : n ≠ 0 := by dsimp [n]; omega
  by_cases hleft : S.r_sm w ≤ S.slabCut (n-1)
  · have hmem : w ∈ slabWindow S (n-1) 0 := by
      change ((n-1) ≤ 0 ∨ S.slabCut ((n-1)-0-1) ≤ S.r_sm w) ∧ S.r_sm w ≤ S.slabCut ((n-1)+0)
      refine ⟨?_,by simpa using hleft⟩
      rcases hw.1 with h | h
      · left; omega
      · change S.slabCut (n-1-1) ≤ S.r_sm w at h
        exact Or.inr (by simpa only [Nat.sub_zero] using h)
    have hsub : slabWindow S (n-1) 0 ⊆ K := by
      intro x hx
      refine ⟨?_,?_⟩
      · rcases hx.1 with h | h
        · left; omega
        · right; simpa [show (n-1)-0-1=n-1-1 by omega] using h
      · exact hx.2.trans (S.slabCut_strictMono.monotone (by omega))
    have heven : Even (n-1) := ⟨j,by dsimp [n];omega⟩
    obtain ⟨x,hx,hxb⟩ := w2_grounded_single_descending S H (n-1) heven w hmem
    exact ⟨x,connectedComponentIn_mono w hsub hx,hxb⟩
  · by_cases hright : S.slabCut n ≤ S.r_sm w
    · have hmem : w ∈ slabWindow S (n+1) 0 := by
        refine ⟨Or.inr ?_,?_⟩
        · simpa [show n+1-0-1=n by omega] using hright
        · simpa using hw.2
      have hsub : slabWindow S (n+1) 0 ⊆ K := by
        intro x hx
        refine ⟨?_,by simpa using hx.2⟩
        rcases hx.1 with h | h
        · omega
        · right
          exact (S.slabCut_strictMono.monotone (by omega)).trans h
      have heven : Even (n+1) := ⟨j+1,by dsimp [n];omega⟩
      obtain ⟨x,hx,hxb⟩ := w2_grounded_single_descending S H (n+1) heven w hmem
      exact ⟨x,connectedComponentIn_mono w hsub hx,hxb⟩
    · let H₀ := (singleEndProperHCobordismOfCapped hU D eU).H₀
      let f : unitInterval → CappedCylinder U := fun t => H₀ (w,t)
      have hf : Continuous f := H₀.continuous.comp (continuous_const.prodMk continuous_id)
      have hf0 : f 0 = w := (singleEndProperHCobordismOfCapped hU D eU).H₀_zero w
      have hf1 : f 1 = cappedBottom U (D.r₀ w) := by
        change D.R₀ (unitInterval.symm 1,w)=_
        rw [unitInterval.symm_one,D.R₀.apply_zero]; rfl
      have hwindow : ∀ t : unitInterval, f t ∈ K := by
        intro t
        have hdist := abs_lt.mp (w2_bottom_homotopy_radius_small S hδ w t)
        change -(3/8:ℝ) < S.r_sm (f t) - S.r_sm w ∧ S.r_sm (f t) - S.r_sm w < 3/8 at hdist
        have hR := w2_slabCut_half_gap S n
        refine ⟨?_,by linarith [lt_of_not_ge hright]⟩
        by_cases hsmall : n ≤ 1
        · exact Or.inl hsmall
        · right
          have hL := w2_slabCut_half_gap S (n-2)
          have hi : n-2+1=n-1 := by omega
          rw [hi] at hL
          have hi' : n-1-1=n-2 := by omega
          rw [hi']
          linarith [lt_of_not_ge hleft]
      have hRng : Set.range f ⊆ K := by rintro _ ⟨t,rfl⟩; exact hwindow t
      have hPre : IsPreconnected (Set.range f) := isPreconnected_range hf
      have hwR : w ∈ Set.range f := ⟨0,hf0⟩
      have hxR : cappedBottom U (D.r₀ w) ∈ Set.range f := ⟨1,hf1⟩
      exact ⟨cappedBottom U (D.r₀ w),hPre.subset_connectedComponentIn hwR hRng hxR,D.r₀ w,rfl⟩

/-- Every point lies in one of the two types of grounded downward
compact windows, with at most one adjacent slab on each side. -/
theorem w2_exists_grounded_downward_window
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8) (w : CappedCylinder U) :
    ∃ n R : ℕ, R ≤ 1 ∧ Even (n+R) ∧ w ∈ slabWindow S n R ∧
      ∀ x ∈ slabWindow S n R,
        (connectedComponentIn (slabWindow S n R) x ∩ Set.range (cappedBottom U)).Nonempty := by
  classical
  have hex : ∃ n : ℕ, S.r_sm w ≤ S.slabCut n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (S.r_sm w)
    exact ⟨n,by linarith [(S.slabCut_Ioo n).1]⟩
  let n := Nat.find hex
  have hhi : S.r_sm w ≤ S.slabCut n := Nat.find_spec hex
  have hlo : n = 0 ∨ S.slabCut (n-1) ≤ S.r_sm w := by
    by_cases h : n=0
    · exact Or.inl h
    · exact Or.inr (le_of_lt (not_le.mp (Nat.find_min hex (by omega : n-1<n))))
  have hw : w ∈ slabWindow S n 0 := ⟨by simpa using hlo,hhi⟩
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨n,0,by omega,by simpa using he,hw,
      fun x hx => w2_grounded_single_descending S H n he x hx⟩
  · exact ⟨n,1,le_rfl,ho.add_odd (by decide : Odd 1),
      slabWindow_mono S (by omega : 0≤1) hw,
      fun x hx => w2_grounded_expanded_ascending S H hδ n ho x hx⟩

/-- In particular every index-zero critical point has a genuine
one-handle merger in a grounded chamber of radius width at most four
cuts, on the same capped cylinder. -/
theorem exists_w2_merging_core_for_any_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    (H : W2DescendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (n R : ℕ) (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      R ≤ 1 ∧ Even (n+R) ∧ IsClopen C ∧
      (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
        (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCore5D S n R a b C := by
  obtain ⟨n,R,hR,he,hp,hground⟩ := w2_exists_grounded_downward_window S H hδ p.1
  obtain ⟨a,b,C,hpa,hC,hpC,hbot,hM⟩ := exists_w2_merging_core_of_min_in_grounded_slab
    S C_col he hground p hp hcrit hidx
  exact ⟨n,R,a,b,C,hpa,hR,he,hC,hpC,hbot,hM⟩

#print axioms w2_grounded_single_descending
#print axioms w2_bottom_homotopy_radius_small
#print axioms w2_grounded_expanded_ascending
#print axioms w2_exists_grounded_downward_window
#print axioms exists_w2_merging_core_for_any_min

end Poincare4DModern.Outer
