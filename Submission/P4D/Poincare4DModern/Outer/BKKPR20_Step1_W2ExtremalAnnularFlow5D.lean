import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredTraps5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact annular cutoff flows retain both radial spread and one-direction
wall trapping. These cutoffs are in genuinely bounded radial bands, not
successive enlarging sublevels whose family could fail local finiteness. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators
private abbrev Euc5 := Euc 5
open private w2_weak_upper_barrier_Icc from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- A complete compact cutoff of the actual bounded-spread gradient exists
in an arbitrarily buffered compact annular interior height band. The cutoff
agrees with the original field on the entire smaller closed annulus; its
trajectories starting in the inner radius stay there for *both* time
orientations as long as their height stays in the chosen band. -/
theorem exists_w2_annular_band_cutoff_flow_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (r₀ R a b a₀ b₀ ε : ℝ) (hε : 0 < ε)
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (ha₀ : a₀ < a) (hb₀ : b < b₀) :
    let F : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r₀| ≤ R+S.R_spread ∧ a ≤ F z ∧ F z ≤ b}
    let V := {z | |r z-r₀| < R+S.R_spread+ε ∧ a₀ < F z ∧ F z < b₀}
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = S.X_self.toFun z) ∧
      (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∃ η : CappedInterior U → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ z, η z ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, Y.toFun z = η z • S.X_self.toFun z)) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, ¬ IsCriticalPt 5 F z → 0 < Y.lieDeriv F z) ∧
      (∀ z t, |r (Φ t z)-r z| ≤ S.R_spread) ∧
      (∀ z, |r z-r₀| ≤ R → ∀ t, a ≤ F (Φ t z) → F (Φ t z) ≤ b → Φ t z ∈ K) := by
  intro F r K V
  have hr : Continuous r := S.r_sm_smooth_int.continuous
  have hF : Continuous F := S.F_self_smooth_int.continuous
  have hKclosed : IsClosed K :=
    (isClosed_le (hr.sub continuous_const).abs continuous_const).inter
      ((isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const))
  have hK : IsCompact K := (S.compact_int_band_sublevel (r₀+R+S.R_spread) a b ha hb).of_isClosed_subset
    hKclosed (fun z hz => ⟨by change r z ≤ _; linarith [(abs_le.mp hz.1).2],hz.2.1,hz.2.2⟩)
  have hV : IsOpen V :=
    (isOpen_lt (hr.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const hF).inter (isOpen_lt hF continuous_const))
  have hKV : K ⊆ V := fun _ hz => ⟨by linarith [hz.1],ha₀.trans_le hz.2.1,hz.2.2.trans_lt hb₀⟩
  obtain ⟨Y,W,K_cut,Φ,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve⟩ :=
      exists_w2_compact_cutoff_flow_5d S.X_self hK hV hKV
  have hnn (z : CappedInterior U) : 0 ≤ Y.lieDeriv F z := by
    unfold SmoothVectorField.lieDeriv
    rw [hYη,map_smul,smul_eq_mul]
    exact mul_nonneg (hηrng z).1 (S.X_self_nn z)
  have hpos (z : CappedInterior U) (hz : z ∈ W) (hc : ¬ IsCriticalPt 5 F z) : 0 < Y.lieDeriv F z := by
    unfold SmoothVectorField.lieDeriv
    rw [hYX z hz]
    exact (S.X_self_pos z).mpr hc
  have hspread (z : CappedInterior U) (t : ℝ) : |r (Φ t z)-r z| ≤ S.R_spread := by
    rcases le_total 0 t with ht | ht
    · have hh := w2_nonnegative_smul_flow_spread_5d η (fun x => (hηrng x).1) hYη r S.R_spread
        S.R_spread_pos.le S.X_self_spread Φ hΦ0 hΦadd hΦcurve z 0 t ht
      rwa [hΦ0] at hh
    · have hh := w2_nonnegative_smul_flow_spread_5d η (fun x => (hηrng x).1) hYη r S.R_spread
        S.R_spread_pos.le S.X_self_spread Φ hΦ0 hΦadd hΦcurve z t 0 ht
      rwa [hΦ0,abs_sub_comm] at hh
  refine ⟨Y,W,K_cut,Φ,hK,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hpos,hspread,?_⟩
  intro z hz t htz htz'
  refine ⟨?_,htz,htz'⟩
  calc |r (Φ t z)-r₀| ≤ |r (Φ t z)-r z| + |r z-r₀| := abs_sub_le _ _ _
    _ ≤ S.R_spread+R := add_le_add (hspread z t) hz
    _ = R+S.R_spread := add_comm _ _

/-- Multiplying a wall-trapped ascent field by a nonnegative cutoff preserves
its strict radial confinement in every original descending chamber, even
though the cutoff vanishes outside a compact set. -/
theorem w2_scaled_flow_descending_chamber_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U)) (η : CappedInterior U → ℝ)
    (hη : ∀ z, 0 ≤ η z) (hY : ∀ z, Y.toFun z = η z • S.X_self.toFun z)
    (Φ : ℝ → CappedInterior U → CappedInterior U)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    {n R : ℕ} (heven : Even (n+R)) (x : CappedInterior U)
    (hx : x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)) :
    ∀ t ≥ 0, Φ (-t) x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R) := by
  let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
  let g : ℝ → ℝ := fun t => r (Φ (-t) x)
  have hg : Continuous g := S.r_sm_smooth_int.continuous.comp
    ((continuousOn_univ.mp (hΦcurve x).1).comp continuous_neg)
  have hg0 : g 0 = r x := by simp [g,hΦ0]
  have hder (t : ℝ) : HasDerivAt g (-(Y.lieDeriv r (Φ (-t) x))) t := by
    have hh := ((hΦcurve x).hasDerivAt_comp isOpen_univ S.r_sm_smooth_int (Set.mem_univ (-t))).comp t (hasDerivAt_neg t)
    simpa [g,r,Function.comp_def] using hh
  have hYlie (z : CappedInterior U) : Y.lieDeriv r z = η z * S.X_self.lieDeriv r z := by
    unfold SmoothVectorField.lieDeriv
    rw [hY,map_smul,smul_eq_mul]
  have hright (k : ℕ) (hstart : r x < S.slabCut (2*k)) (T : ℝ) (hT : 0 ≤ T) :
      r (Φ (-T) x) < S.slabCut (2*k) := by
    refine w2_weak_upper_barrier_Icc hT (S.δ_wall_bounds (2*k)).1 hg.continuousOn
      (fun t _ hw => ⟨-(Y.lieDeriv r (Φ (-t) x)),?_,hder t⟩)
      (by rwa [hg0]) T ⟨hT,le_rfl⟩
    rw [hYlie]
    apply neg_nonpos.mpr
    apply mul_nonneg (hη _)
    exact (S.X_self_walls.1 k _ hw).le
  have hleft (k : ℕ) (hstart : S.slabCut (2*k+1) < r x) (T : ℝ) (hT : 0 ≤ T) :
      S.slabCut (2*k+1) < r (Φ (-T) x) := by
    have hh := w2_weak_upper_barrier_Icc (g := fun t => -g t) (L := -S.slabCut (2*k+1))
      hT (S.δ_wall_bounds (2*k+1)).1 hg.neg.continuousOn
      (fun t _ hw => ⟨-(-(Y.lieDeriv r (Φ (-t) x))),?_,(hder t).neg⟩)
      (neg_lt_neg (show S.slabCut (2*k+1) < g 0 by rwa [hg0])) T ⟨hT,le_rfl⟩
    · exact neg_lt_neg_iff.mp hh
    · rw [neg_neg,hYlie]
      apply mul_nonpos_of_nonneg_of_nonpos (hη _)
      have hw' : |r (Φ (-t) x) - S.slabCut (2*k+1)| ≤ S.δ_wall (2*k+1) := by
        change |-g t - (-S.slabCut (2*k+1))| ≤ _ at hw
        rw [show -g t-(-S.slabCut (2*k+1)) = -(g t-S.slabCut (2*k+1)) by ring,abs_neg] at hw
        exact hw
      exact (S.X_self_walls.2 k _ hw').le
  intro t ht
  have hhi : ∃ k : ℕ, n+R=2*k := by obtain ⟨k,hk⟩ := heven; exact ⟨k,by omega⟩
  obtain ⟨k,hk⟩ := hhi
  cases hLo : slabWindowLo n R with
  | none =>
    simp only [hLo,openWallWindow] at hx ⊢
    rw [hk] at hx ⊢
    exact hright k hx t ht
  | some l =>
    have hlodd := slabWindowLo_odd_of_even heven hLo
    obtain ⟨j,hj⟩ := hlodd
    simp only [hLo,openWallWindow] at hx ⊢
    rw [hk,hj] at hx ⊢
    exact ⟨hleft j hx.1 t ht,hright k hx.2 t ht⟩

/-- Closed descending radial chambers are compact on a closed interior height
strip, including all their critical points. -/
theorem w2_isCompact_descending_chamber_band_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) {a b : ℝ}
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2) :
    IsCompact {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b} := by
  have hcl : IsClosed {z : CappedInterior U | z.1 ∈ slabWindow S n R} :=
    (isClosed_slabWindow S n R).preimage continuous_subtype_val
  have hF := S.F_self_smooth_int.continuous
  exact (S.toBoundedSpread.compact_int_band_sublevel (S.slabCut (n+R)) a b ha hb).of_isClosed_subset
    (hcl.inter ((isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)))
    (fun _ hw => ⟨hw.1.2,hw.2.1,hw.2.2⟩)

#print axioms exists_w2_annular_band_cutoff_flow_5d
#print axioms w2_scaled_flow_descending_chamber_5d
#print axioms w2_isCompact_descending_chamber_band_5d

end Poincare4DModern.Outer
