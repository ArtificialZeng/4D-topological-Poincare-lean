import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalAnnularConnector5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2DirectedSlabRegular5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direction-independent annular cutoff and chamber trapping. The reverse
height and negative vector field are on the same capped cylinder. -/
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

/-- Directed spread for the actual forward field. -/
theorem w2_directed_forward_spread (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → CappedInterior U)
    (hγ : IsPosCollinearCurve (W2DirectedMorseData5D.forward S).X_self γ a b) :
    |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4 := wallTrapped_posCollinear_spread_le_four S hab hγ

/-- Directed spread is identical for the actual reverse field by time reversal. -/
theorem w2_directed_reverse_spread (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → CappedInterior U)
    (hγ : IsPosCollinearCurve (W2DirectedMorseData5D.reverse S).X_self γ a b) :
    |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4 := S.toBoundedSpread.X_self_spread_neg hab hγ

/-- Directed height derivative is nonnegative everywhere, including at a
critical point where its differential vanishes. -/
theorem w2_directed_lieDeriv_nn (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (z : CappedInterior U) :
    0 ≤ Dg.X_self.lieDeriv (Dg.F_self ∘ Subtype.val) z := by
  by_cases hc : IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z
  · unfold SmoothVectorField.lieDeriv
    rw [(mfderivReal_eq_zero_iff 5 (Dg.F_self ∘ Subtype.val) z).mpr hc,ContinuousLinearMap.zero_apply]
  · exact ((Dg.X_self_pos z).mpr hc).le

/-- A complete compact cutoff of the actual bounded-spread gradient exists
in an arbitrarily buffered compact annular interior height band. The cutoff
agrees with the original field on the entire smaller closed annulus; its
trajectories starting in the inner radius stay there for *both* time
orientations as long as their height stays in the chosen band. -/
theorem exists_w2_directed_annular_band_cutoff_flow_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (hspreadX : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    (r₀ R a b a₀ b₀ ε : ℝ) (hε : 0 < ε)
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (ha₀ : a₀ < a) (hb₀ : b < b₀) :
    let F : CappedInterior U → ℝ := Dg.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r₀| ≤ R+(4:ℝ) ∧ a ≤ F z ∧ F z ≤ b}
    let V := {z | |r z-r₀| < R+(4:ℝ)+ε ∧ a₀ < F z ∧ F z < b₀}
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = Dg.X_self.toFun z) ∧
      (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∃ η : CappedInterior U → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ z, η z ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, Y.toFun z = η z • Dg.X_self.toFun z)) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, ¬ IsCriticalPt 5 F z → 0 < Y.lieDeriv F z) ∧
      (∀ z t, |r (Φ t z)-r z| ≤ (4:ℝ)) ∧
      (∀ z, |r z-r₀| ≤ R → ∀ t, a ≤ F (Φ t z) → F (Φ t z) ≤ b → Φ t z ∈ K) := by
  intro F r K V
  have hr : Continuous r := S.r_sm_smooth_int.continuous
  have hF : Continuous F := Dg.F_self_smooth_int.continuous
  have hKclosed : IsClosed K :=
    (isClosed_le (hr.sub continuous_const).abs continuous_const).inter
      ((isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const))
  let Kc : Set (CappedCylinder U) := {w | |S.r_sm w-r₀| ≤ R+4 ∧ a ≤ Dg.F_self w ∧ Dg.F_self w ≤ b}
  have hKcClosed : IsClosed Kc := (isClosed_le (S.r_sm_continuous.sub continuous_const).abs continuous_const).inter
    ((isClosed_le continuous_const Dg.F_self_continuous).inter (isClosed_le Dg.F_self_continuous continuous_const))
  have hKc : IsCompact Kc := (S.toBoundedSpread.sublevel_compact (r₀+R+4)).of_isClosed_subset hKcClosed (fun w hw => by
    change S.r_sm w ≤ _
    linarith [(abs_le.mp hw.1).2])
  have heq : (Subtype.val : CappedInterior U → CappedCylinder U) '' K = Kc := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hw
      have hint : w ∈ CappedInterior U := mem_w2_directed_interior_band Dg.F_self_bot Dg.F_self_top
        (ha.trans_le hw.2.1) (hw.2.2.trans_lt hb)
      exact ⟨⟨w,hint⟩,hw,rfl⟩
  have hK : IsCompact K := Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (by rwa [heq])
  have hV : IsOpen V :=
    (isOpen_lt (hr.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const hF).inter (isOpen_lt hF continuous_const))
  have hKV : K ⊆ V := fun _ hz => ⟨by linarith [hz.1],ha₀.trans_le hz.2.1,hz.2.2.trans_lt hb₀⟩
  obtain ⟨Y,W,K_cut,Φ,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve⟩ :=
      exists_w2_compact_cutoff_flow_5d Dg.X_self hK hV hKV
  have hDgnn (z : CappedInterior U) : 0 ≤ Dg.X_self.lieDeriv F z := w2_directed_lieDeriv_nn S Dg z
  have hnn (z : CappedInterior U) : 0 ≤ Y.lieDeriv F z := by
    unfold SmoothVectorField.lieDeriv
    rw [hYη,map_smul,smul_eq_mul]
    exact mul_nonneg (hηrng z).1 (hDgnn z)
  have hpos (z : CappedInterior U) (hz : z ∈ W) (hc : ¬ IsCriticalPt 5 F z) : 0 < Y.lieDeriv F z := by
    unfold SmoothVectorField.lieDeriv
    rw [hYX z hz]
    exact (Dg.X_self_pos z).mpr hc
  have hspread (z : CappedInterior U) (t : ℝ) : |r (Φ t z)-r z| ≤ (4:ℝ) := by
    rcases le_total 0 t with ht | ht
    · have hh := w2_nonnegative_smul_flow_spread_5d η (fun x => (hηrng x).1) hYη r (4:ℝ)
        (by norm_num) hspreadX Φ hΦ0 hΦadd hΦcurve z 0 t ht
      rwa [hΦ0] at hh
    · have hh := w2_nonnegative_smul_flow_spread_5d η (fun x => (hηrng x).1) hYη r (4:ℝ)
        (by norm_num) hspreadX Φ hΦ0 hΦadd hΦcurve z t 0 ht
      rwa [hΦ0,abs_sub_comm] at hh
  refine ⟨Y,W,K_cut,Φ,hK,hW,hKW,hWKcut,hKcut,hKcutV,hYX,hYzero,
    ⟨η,hη,hηrng,hYη⟩,hΦ0,hΦadd,hΦsm,hΦcurve,hnn,hpos,hspread,?_⟩
  intro z hz t htz htz'
  refine ⟨?_,htz,htz'⟩
  calc |r (Φ t z)-r₀| ≤ |r (Φ t z)-r z| + |r z-r₀| := abs_sub_le _ _ _
    _ ≤ (4:ℝ)+R := add_le_add (hspread z t) hz
    _ = R+(4:ℝ) := add_comm _ _

/-- The outward signs of a directed descending chamber yield a backwards
invariant open chamber for any nonnegative compact cutoff of the field. -/
theorem w2_scaled_directed_flow_descending_chamber_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (Dg : W2DirectedMorseData5D S)
    {n R : ℕ} (hWall : W2DirectedSlabWallSigns S n R Dg.X_self)
    (Y : SmoothVectorField 5 (CappedInterior U)) (η : CappedInterior U → ℝ)
    (hη : ∀ z, 0 ≤ η z) (hY : ∀ z, Y.toFun z = η z • Dg.X_self.toFun z)
    (Φ : ℝ → CappedInterior U → CappedInterior U)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    (x : CappedInterior U)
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
  have hYlie (z : CappedInterior U) : Y.lieDeriv r z = η z * Dg.X_self.lieDeriv r z := by
    unfold SmoothVectorField.lieDeriv
    rw [hY,map_smul,smul_eq_mul]
  have hright (hstart : r x < S.slabCut (n+R)) (T : ℝ) (hT : 0 ≤ T) :
      r (Φ (-T) x) < S.slabCut (n+R) := by
    refine w2_weak_upper_barrier_Icc hT (S.δ_wall_bounds (n+R)).1 hg.continuousOn
      (fun t _ hw => ⟨-(Y.lieDeriv r (Φ (-t) x)),?_,hder t⟩)
      (by rwa [hg0]) T ⟨hT,le_rfl⟩
    rw [hYlie]
    exact neg_nonpos.mpr (mul_nonneg (hη _) (hWall.1 _ hw).le)
  have hleft (l : ℕ) (hl : slabWindowLo n R = some l)
      (hstart : S.slabCut l < r x) (T : ℝ) (hT : 0 ≤ T) : S.slabCut l < r (Φ (-T) x) := by
    have hh := w2_weak_upper_barrier_Icc (g := fun t => -g t) (L := -S.slabCut l)
      hT (S.δ_wall_bounds l).1 hg.neg.continuousOn
      (fun t _ hw => ⟨-(-(Y.lieDeriv r (Φ (-t) x))),?_,(hder t).neg⟩)
      (neg_lt_neg (show S.slabCut l < g 0 by rwa [hg0])) T ⟨hT,le_rfl⟩
    · exact neg_lt_neg_iff.mp hh
    · rw [neg_neg,hYlie]
      apply mul_nonpos_of_nonneg_of_nonpos (hη _)
      change |-g t-(-S.slabCut l)| ≤ _ at hw
      rw [show -g t-(-S.slabCut l) = -(g t-S.slabCut l) by ring,abs_neg] at hw
      exact (hWall.2 l hl _ hw).le
  intro t ht
  cases hLo : slabWindowLo n R with
  | none =>
    simp only [hLo,openWallWindow] at hx ⊢
    exact hright hx t ht
  | some l =>
    simp only [hLo,openWallWindow] at hx ⊢
    exact ⟨hleft l hLo hx.1 t ht,hright hx.2 t ht⟩

#print axioms w2_directed_forward_spread
#print axioms w2_directed_reverse_spread
#print axioms w2_directed_lieDeriv_nn
#print axioms exists_w2_directed_annular_band_cutoff_flow_5d
#print axioms w2_scaled_directed_flow_descending_chamber_5d
end Poincare4DModern.Outer
