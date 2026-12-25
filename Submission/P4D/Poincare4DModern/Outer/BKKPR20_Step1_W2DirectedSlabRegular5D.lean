import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorGap5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelFull5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Genuine endpoint-duality for the compact sublevel retraction. Rather
than swapping the non-homeomorphic boundary manifolds, reverse the
Morse height and its field on the actual capped cylinder. The geometry
of the same radial chambers is retained, and only the two outward wall
signs enter the deformation argument. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

open private revEuc5 morseQuad_revEuc5 isCriticalPt_and_isMorse_affine_5d neg_vf_lieDeriv_neg_5d
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- The geometric data used by a directed-height sublevel sweep, with
both ends outside the regular interior-height bands. The reverse
instance below is produced from the actual wall-trapped source. -/
structure W2DirectedMorseData5D (S : WallTrappedSelfIndexedStructure hU D eU δ) where
  F_self : CappedCylinder U → ℝ
  X_self : SmoothVectorField 5 (CappedInterior U)
  critIdx : CappedInterior U → Fin 6
  F_self_continuous : Continuous F_self
  F_self_bot : ∀ x : P, F_self (cappedBottom U x) = -(1/2:ℝ) ∨ F_self (cappedBottom U x) = 11/2
  F_self_top : ∀ u : U, F_self (cappedTop U u) = -(1/2:ℝ) ∨ F_self (cappedTop U u) = 11/2
  F_self_int_bounds : ∀ w : CappedInterior U, -(1/2:ℝ) < F_self w.1 ∧ F_self w.1 < 11/2
  F_self_smooth_int : ContMDiff (𝓘(ℝ,Euc 5)) 𝓘(ℝ,ℝ) ∞ (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  F_self_isMorse : IsMorse 5 (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  crit_in_sublevel_finite : ∀ k : ℕ,
    {w : CappedInterior U | IsCriticalPt 5 (F_self ∘ Subtype.val) w ∧ S.r_sm w.1 ≤ S.slabCut k}.Finite
  crit_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    ∀ k : ℕ, S.δ_wall k < |S.r_sm w.1-S.slabCut k|
  chart_ex : ∀ p : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) p →
    ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc 5)) (𝓘(ℝ,Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc 5)) (𝓘(ℝ,Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, F_self (φ.symm y).1 = F_self p.1 + morseQuad (critIdx p).1 5 y
  self_indexed : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    F_self w.1 ∈ Set.Ioo (((critIdx w).1:ℝ)-1/4) (((critIdx w).1:ℝ)+1/4)
  X_self_pos : ∀ w : CappedInterior U, 0 < X_self.lieDeriv (F_self ∘ Subtype.val) w ↔
    ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w

def W2DirectedMorseData5D.forward (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    W2DirectedMorseData5D S where
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  F_self_continuous := S.F_self_continuous
  F_self_bot := fun x => Or.inl (S.F_self_bot x)
  F_self_top := fun u => Or.inr (S.F_self_top u)
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := S.crit_in_sublevel_finite
  crit_no_wall := S.crit_no_wall
  chart_ex := fun p hp => by
    obtain ⟨k,hk,φ,hps,hzero,hφ,hφs,hquad⟩ := exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse p hp
    have hi := S.critIdx_unique p hp k hk φ hps hzero (hφ.of_le (by simp)) (hφs.of_le (by simp)) hquad
    exact ⟨φ,hps,hzero,hφ,hφs,fun y hy => by simpa [hi] using hquad y hy⟩
  self_indexed := S.self_indexed
  X_self_pos := S.X_self_pos

/-- Reflection of heights: the critical set is unchanged, indices become
`5-index`, and the exact ascent derivative is unchanged for the negated field. -/
def W2DirectedMorseData5D.reverse (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    W2DirectedMorseData5D S := by
  let g : CappedInterior U → ℝ := fun w => 5-S.F_self w.1
  have hEq : g = fun z => (-1:ℝ) * (S.F_self ∘ Subtype.val) z + 5 := by funext z; simp [g,Function.comp_def]; ring
  have haff := isCriticalPt_and_isMorse_affine_5d S.F_self_smooth_int (a := -1) (b := 5) (by norm_num)
  have hcrit : ∀ w : CappedInterior U, IsCriticalPt 5 g w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    rw [hEq]; exact haff.1
  have hsm : ContMDiff (𝓘(ℝ,Euc 5)) 𝓘(ℝ,ℝ) ∞ g := contMDiff_const.sub S.F_self_smooth_int
  have hLie (w : CappedInterior U) : S.X_self.neg.lieDeriv g w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w := by
    have he : mfderivReal 5 g w = mfderivReal 5 (fun z => -(S.F_self ∘ Subtype.val) z) w := by
      ext v
      have hnsm : ContMDiff (𝓘(ℝ,Euc 5)) 𝓘(ℝ,ℝ) ∞
          (fun z : CappedInterior U => -(S.F_self ∘ Subtype.val) z) := S.F_self_smooth_int.neg
      rw [mfderivReal_eq_localRep ((hsm w).mdifferentiableAt (by simp)),
        mfderivReal_eq_localRep ((hnsm w).mdifferentiableAt (by simp))]
      have hloc : localRep 5 g w = fun y => localRep 5 (fun z => -(S.F_self ∘ Subtype.val) z) w y + 5 := by
        funext y
        simp [localRep,g,Function.comp_def]
        ring
      rw [hloc,fderiv_add_const]
    change mfderivReal 5 g w (S.X_self.neg.toFun w) = _
    rw [he]
    exact neg_vf_lieDeriv_neg_5d S.X_self S.F_self_smooth_int w
  refine {
    F_self := fun w => 5-S.F_self w
    X_self := S.X_self.neg
    critIdx := fun w => ⟨5-(S.critIdx w).1,by omega⟩
    F_self_continuous := continuous_const.sub S.F_self_continuous
    F_self_bot := fun x => Or.inr (by rw [S.F_self_bot]; norm_num)
    F_self_top := fun u => Or.inl (by rw [S.F_self_top]; norm_num)
    F_self_int_bounds := fun w => ⟨by linarith [(S.F_self_int_bounds w).2],by linarith [(S.F_self_int_bounds w).1]⟩
    F_self_smooth_int := hsm
    F_self_isMorse := by change IsMorse 5 g;rw [hEq];exact haff.2 S.F_self_isMorse
    crit_in_sublevel_finite := fun k => (S.crit_in_sublevel_finite k).subset fun w hw => ⟨(hcrit w).mp hw.1,hw.2⟩
    crit_no_wall := fun w hw => S.crit_no_wall w ((hcrit w).mp hw)
    chart_ex := fun p hp => by
      obtain ⟨φ,hps,hzero,hφ,hφs,hquad⟩ := (W2DirectedMorseData5D.forward S).chart_ex p ((hcrit p).mp hp)
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ.transHomeomorph revEuc5.toHomeomorph
      refine ⟨φ',hps,by change revEuc5 (φ p)=0;rw [hzero,map_zero],
        revEuc5.contDiff.contMDiff.comp_contMDiffOn hφ,
        hφs.comp (revEuc5.symm.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),fun y hy => ?_⟩
      change 5-S.F_self (φ.symm (revEuc5.symm y)).1 = 5-S.F_self p.1 + morseQuad (5-(S.critIdx p).1) 5 y
      have hq := hquad (revEuc5.symm y) hy
      change S.F_self (φ.symm (revEuc5.symm y)).1 = S.F_self p.1 + morseQuad (S.critIdx p).1 5 (revEuc5.symm y) at hq
      have hrev := morseQuad_revEuc5 (Nat.le_of_lt_succ (S.critIdx p).2) (revEuc5.symm y)
      rw [revEuc5.apply_symm_apply y] at hrev
      linarith
    self_indexed := fun w hw => by
      have h := S.self_indexed w ((hcrit w).mp hw)
      change 5-S.F_self w.1 ∈ Set.Ioo ((↑(5-(S.critIdx w).1):ℝ)-1/4) ((↑(5-(S.critIdx w).1):ℝ)+1/4)
      rw [Nat.cast_sub (Nat.le_of_lt_succ (S.critIdx w).2)]
      norm_num
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
    X_self_pos := fun w => by change 0 < S.X_self.neg.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w; rw [hLie w,hcrit w]; exact S.X_self_pos w }

@[simp] theorem w2_reverse_height (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (w : CappedCylinder U) : (W2DirectedMorseData5D.reverse S).F_self w = 5-S.F_self w := rfl

@[simp] theorem w2_reverse_idx (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (w : CappedInterior U) : ((W2DirectedMorseData5D.reverse S).critIdx w).1 = 5-(S.critIdx w).1 := rfl

@[simp] theorem w2_reverse_field (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    (W2DirectedMorseData5D.reverse S).X_self = S.X_self.neg := rfl

theorem w2_reverse_crit_iff (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) :
    IsCriticalPt 5 ((W2DirectedMorseData5D.reverse S).F_self ∘ Subtype.val) w ↔
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  have he : ((W2DirectedMorseData5D.reverse S).F_self ∘ Subtype.val : CappedInterior U → ℝ) =
      fun z => (-1:ℝ) * (S.F_self ∘ Subtype.val) z+5 := by
    funext z
    change 5-S.F_self z.1 = _
    simp [Function.comp_def]; ring
  rw [he]
  exact (isCriticalPt_and_isMorse_affine_5d S.F_self_smooth_int (a := -1) (b := 5) (by norm_num)).1 w

private theorem w2_revEuc5_norm (y : Euc 5) : ‖revEuc5 y‖ = ‖y‖ := by
  have hsq : ‖revEuc5 y‖^2 = ‖y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 5, ‖y (Fin.rev i)‖^2 = ∑ i : Fin 5, ‖y i‖^2
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin 5 => ‖y i‖^2)
  nlinarith [norm_nonneg (revEuc5 y),norm_nonneg y]

private theorem w2_revEuc5_morseGrad2 {k : ℕ} (hk : k ≤ 5) (y : Euc 5) :
    revEuc5 (-morseGrad2 k y) = morseGrad2 (5-k) (revEuc5 y) := by
  ext i
  have hmg (m : ℕ) (z : Euc 5) (j : Fin 5) :
      morseGrad2 m z j = (if j.1 < m then -2 else 2)*z j := by
    unfold morseGrad2 morseGradVec
    change 2 * (if j.1<m then -z j else z j) = _
    split_ifs <;> ring
  change -(morseGrad2 k y (Fin.rev i)) = morseGrad2 (5-k) (revEuc5 y) i
  rw [hmg,hmg]
  change -((if (Fin.rev i).1 < k then (-2:ℝ) else 2)*y (Fin.rev i)) =
    (if i.1 < 5-k then (-2:ℝ) else 2)*y (Fin.rev i)
  have hv := i.2
  rw [Fin.val_rev]
  split_ifs <;> first | omega | ring

/-- Exact reverse Morse balls, including the actual gradient field and
identical image of the whole coordinate ball. The coordinate reversal
preserves radius and swaps the positive and negative subspaces. -/
theorem w2_reverse_exact_morse_ball_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ,Euc 5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (p : M) {k : ℕ} (hk : k ≤ 5)
    (φ : OpenPartialHomeomorph M (Euc 5))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ M)
    (hp : p ∈ φ.source) (hzero : φ p = 0)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc 5) R ⊆ φ.target)
    (hquad : ∀ y ∈ Metric.closedBall (0:Euc 5) R, F (φ.symm y) = F p + morseQuad k 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc 5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ ψ : OpenPartialHomeomorph M (Euc 5),
      ψ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ M ∧ p ∈ ψ.source ∧ ψ p = 0 ∧ ψ.symm 0 = p ∧
      Metric.closedBall (0:Euc 5) R ⊆ ψ.target ∧
      ψ.symm '' Metric.closedBall (0:Euc 5) R = φ.symm '' Metric.closedBall (0:Euc 5) R ∧
      (∀ y ∈ Metric.closedBall (0:Euc 5) R,
        5-F (ψ.symm y) = 5-F p + morseQuad (5-k) 5 y) ∧
      ∀ y ∈ Metric.closedBall (0:Euc 5) R, chartVec ψ X.neg.toFun y = morseGrad2 (5-k) y := by
  let ψ := φ.trans revEuc5.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hψ,hsrc,htgt,happly,hsymm,hcv⟩ := compose_chart_cle_5d φ hφ revEuc5
  have hinv (y : Euc 5) : ‖revEuc5.symm y‖ = ‖y‖ := by
    rw [← w2_revEuc5_norm (revEuc5.symm y),revEuc5.apply_symm_apply]
  have hsy (y : Euc 5) (hy : y ∈ Metric.closedBall (0:Euc 5) R) :
      revEuc5.symm y ∈ Metric.closedBall (0:Euc 5) R := by
    rw [Metric.mem_closedBall,dist_zero_right] at hy ⊢
    rwa [hinv]
  have hcb' : Metric.closedBall (0:Euc 5) R ⊆ ψ.target := by
    intro y hy
    change y ∈ (φ.trans revEuc5.toHomeomorph.toOpenPartialHomeomorph).target
    rw [htgt]
    exact ⟨revEuc5.symm y,hcb (hsy y hy),revEuc5.apply_symm_apply y⟩
  have hp' : p ∈ ψ.source := by change p ∈ (φ.trans revEuc5.toHomeomorph.toOpenPartialHomeomorph).source; rw [hsrc]; exact hp
  have hzero' : ψ p = 0 := by rw [happly,hzero,map_zero]
  have hsymm0 : ψ.symm 0 = p := by rw [← hzero',ψ.left_inv hp']
  refine ⟨ψ,hψ,hp',hzero',hsymm0,hcb',?_,?_,?_⟩
  · ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨revEuc5.symm y,hsy y hy,(hsymm y).symm⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨revEuc5 z,?_,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
        rwa [w2_revEuc5_norm]
      · rw [hsymm,revEuc5.symm_apply_apply]
  · intro y hy
    rw [hsymm,hquad _ (hsy y hy)]
    have hq := morseQuad_revEuc5 hk (revEuc5.symm y)
    rw [revEuc5.apply_symm_apply] at hq
    linarith
  · intro y hy
    rw [hcv X.neg y (hcb' hy)]
    have hneg (z : Euc 5) : chartVec φ X.neg.toFun z = -chartVec φ X.toFun z := by
      rw [SmoothVectorField.chartVec_eq_raw,SmoothVectorField.chartVec_eq_raw]
      change (mfderiv (𝓘(ℝ,Euc 5)) (𝓘(ℝ,Euc 5)) φ (φ.symm z))
        ((-1:ℝ) • X.toFun (φ.symm z)) = _
      rw [map_smul,neg_one_smul]; rfl
    rw [hneg,hmodel _ (hsy y hy),w2_revEuc5_morseGrad2 hk,revEuc5.apply_symm_apply]

/-- Outward radial signs at the two boundaries of a compact directed chamber. -/
def W2DirectedSlabWallSigns (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (X : SmoothVectorField 5 (CappedInterior U)) : Prop :=
  (∀ w : CappedInterior U, |S.r_sm w.1-S.slabCut (n+R)| ≤ S.δ_wall (n+R) →
    0 < X.lieDeriv (S.r_sm ∘ Subtype.val) w) ∧
  (∀ l : ℕ, slabWindowLo n R = some l → ∀ w : CappedInterior U,
    |S.r_sm w.1-S.slabCut l| ≤ S.δ_wall l → X.lieDeriv (S.r_sm ∘ Subtype.val) w < 0)

theorem w2_directed_forward_wall_signs (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (he : Even (n+R)) : W2DirectedSlabWallSigns S n R (W2DirectedMorseData5D.forward S).X_self := by
  constructor
  · intro w hw
    rcases he with ⟨k,hk⟩
    have h := S.X_self_walls.1 k w (by simpa [show 2*k=n+R by omega] using hw)
    simpa [W2DirectedMorseData5D.forward,show 2*k=n+R by omega] using h
  · intro l hl w hw
    rcases slabWindowLo_odd_of_even he hl with ⟨k,rfl⟩
    exact S.X_self_walls.2 k w hw

theorem w2_directed_reverse_wall_signs (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (ho : Odd (n+R)) : W2DirectedSlabWallSigns S n R (W2DirectedMorseData5D.reverse S).X_self := by
  have hX : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall false S.X_self.neg := S.X_self_walls.neg
  constructor
  · intro w hw
    obtain ⟨k,hk⟩ := ho
    have h := hX.2 k w (by simpa [show 2*k+1=n+R by omega] using hw)
    simpa [W2DirectedMorseData5D.reverse,show 2*k+1=n+R by omega] using h
  · intro l hl w hw
    have hel : Even l := by
      unfold slabWindowLo at hl
      split at hl
      · contradiction
      · have hle : l = n-R-1 := (Option.some.inj hl).symm
        obtain ⟨k,hk⟩ := ho
        refine ⟨k-R,?_⟩
        omega
    obtain ⟨k,hk⟩ := hel
    have h := hX.1 k w (by simpa [show 2*k=l by omega] using hw)
    simpa [W2DirectedMorseData5D.reverse,show 2*k=l by omega] using h

lemma mem_w2_directed_interior_band
    {g : CappedCylinder U → ℝ}
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1/2:ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1/2:ℝ) ∨ g (cappedTop U u) = 11/2)
    {w : CappedCylinder U} (hlo : -(1/2:ℝ) < g w) (hhi : g w < 11/2) : w ∈ CappedInterior U := by
  rw [cappedInterior_eq_compl_ends]
  rintro (⟨x,rfl⟩|⟨u,rfl⟩)
  · rcases hg_bot x with h|h <;> linarith
  · rcases hg_top u with h|h <;> linarith

lemma isCompact_w2_directed_slab_band
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1 / 2 : ℝ) ∨ g (cappedTop U u) = 11/2)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    IsCompact {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ a ≤ g w ∧ g w ≤ b}
  have hK_cyl_cl : IsClosed K_cyl :=
    (isClosed_slabWindow S n R).inter
      ((isClosed_le continuous_const hg_cont).inter (isClosed_le hg_cont continuous_const))
  have hK_cyl_sub : K_cyl ⊆ S.r_sm ⁻¹' Set.Iic (S.slabCut (n + R)) := fun w hw => hw.1.2
  have hK_cyl_cpt : IsCompact K_cyl := (S.sublevel_compact (n + R)).of_isClosed_subset hK_cyl_cl hK_cyl_sub
  have hK_eq : Subtype.val '' {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b} =
      K_cyl := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, K_cyl]
    constructor
    · rintro ⟨w', hw', rfl⟩; exact hw'
    · intro hw
      have hint : w ∈ CappedInterior U :=
        mem_w2_directed_interior_band hg_bot hg_top (lt_of_lt_of_le ha hw.2.1) (lt_of_le_of_lt hw.2.2 hb)
      exact ⟨⟨w, hint⟩, hw, rfl⟩
  rw [Topology.IsInducing.isCompact_iff (Topology.IsInducing.subtypeVal'), hK_eq]
  exact hK_cyl_cpt

theorem exists_w2_directed_regular_sublevel_retraction
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ}
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (g ∘ Subtype.val : CappedInterior U → ℝ))
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1 / 2 : ℝ) ∨ g (cappedTop U u) = 11/2)
    (X : SmoothVectorField 5 (CappedInterior U))
    (hX_walls : W2DirectedSlabWallSigns S n R X)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < 11 / 2)
    (hX_pos : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R → a ≤ g w.1 → g w.1 ≤ b →
      0 < X.lieDeriv (g ∘ Subtype.val) w) :
    let X_lo : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ a}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ b}
    let hsub : X_lo ⊆ X_hi := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
    (∃ H : C(unitInterval × X_hi, X_hi),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x)).1 ∈ X_lo) ∧
      (∀ t x, x.1 ∈ X_lo → H (t, x) = x)) := by
  intro X_lo X_hi hsub
  let K_reg : Set (CappedInterior U) := {w | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b}
  let U_reg : Set (CappedInterior U) := {w | 0 < X.lieDeriv (g ∘ Subtype.val) w}
  have hK_cpt : IsCompact K_reg :=
    isCompact_w2_directed_slab_band S n R hg_cont hg_bot hg_top ha hb
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const (X.contMDiff_lieDeriv hg_sm).continuous
  have hKU : K_reg ⊆ U_reg := fun w hw => hX_pos w hw.1 hw.2.1 hw.2.2
  obtain ⟨X_norm, W, K_supp, Φ_norm, hW_open, hKW, hWK, _, hKsupp_U,
    _, hXn_col, hXn_g, hΦ0, hΦ_add, _, hΦ_sm, _, hΦ_deriv⟩ :=
    exists_compact_normalized_collinear_flow_5d hg_sm X hK_cpt hU_open hKU fun _ hw => hw
  have hXn_wall_hi : ∀ w ∈ W, |S.r_sm w.1 - S.slabCut (n + R)| ≤ S.δ_wall (n + R) →
      0 < X_norm.lieDeriv (S.r_sm ∘ Subtype.val) w := fun w hw habs => by
    change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_norm.toFun w)
    rw [hXn_col w hw, map_smul, smul_eq_mul]
    have hwall := hX_walls.1 w habs
    exact mul_pos (inv_pos.mpr (hKsupp_U (hWK hw))) hwall
  have hXn_wall_lo : ∀ l : ℕ, slabWindowLo n R = some l → ∀ w ∈ W,
      |S.r_sm w.1 - S.slabCut l| ≤ S.δ_wall l →
      X_norm.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := fun l hl w hw habs => by
    change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_norm.toFun w) < 0
    rw [hXn_col w hw, map_smul, smul_eq_mul]
    have hwall := hX_walls.2 l hl w habs
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hKsupp_U (hWK hw))) hwall
  have hK_W : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R),
      a ≤ g w.1 → g w.1 ≤ b → w ∉ (∅ : Set (CappedInterior U)) → w ∈ W := fun w hw ha' hb' _ =>
    hKW ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R w).mpr hw, ha', hb'⟩
  -- For any `p = (t, x) ∈ unitInterval × X_hi` with `a ≤ g x.1`, backward flow stays in `X_hi`!
  have hflow_mem : ∀ (t : unitInterval) (x : X_hi) (hge : a ≤ g x.1),
      let hint : x.1 ∈ CappedInterior U :=
        mem_w2_directed_interior_band hg_bot hg_top (lt_of_lt_of_le ha hge) (lt_of_le_of_lt x.2.2 hb)
      let τ : ℝ := -(t : ℝ) * (g x.1 - a)
      (Φ_norm τ ⟨x.1, hint⟩).1 ∈ X_hi ∧ g (Φ_norm τ ⟨x.1, hint⟩).1 = g x.1 + τ := by
    intro t x hge hint τ
    have hcl : (⟨x.1, hint⟩ : CappedInterior U) ∈
        closedWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) :=
      (mem_slabWindow_iff_mem_closedWallWindow S n R ⟨x.1, hint⟩).mp x.2.1
    have hT_le0 : -(g x.1 - a) ≤ 0 := by linarith
    have hτ_Icc : τ ∈ Set.Icc (-(g x.1 - a)) 0 := by
      dsimp only [τ]
      constructor
      · nlinarith [t.2.2, hge]
      · nlinarith [t.2.1, hge]
    have hres := selfTrappingClosedWindow_backward_avoiding S.r_sm_smooth_int
      (fun k => (S.δ_wall_bounds k).1) hg_sm hΦ0 hΦ_add hΦ_sm.continuous hΦ_deriv
      hW_open hXn_g hXn_wall_hi hXn_wall_lo hK_W hcl x.2.2 hT_le0
      (by change a ≤ g x.1 + -(g x.1 - a); linarith)
      (fun _ _ => Set.notMem_empty _) τ hτ_Icc
    have hres_g : g (Φ_norm τ ⟨x.1, hint⟩).1 = g x.1 + τ := hres.2.1
    exact ⟨⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr hres.1,
      by rw [hres_g]; linarith [hτ_Icc.2, x.2.2]⟩, hres_g⟩
  let Hfun : unitInterval × X_hi → X_hi := fun p =>
    if h : a ≤ g p.2.1 then
      let hint : p.2.1 ∈ CappedInterior U :=
        mem_w2_directed_interior_band hg_bot hg_top (lt_of_lt_of_le ha h) (lt_of_le_of_lt p.2.2.2 hb)
      ⟨(Φ_norm (-(p.1 : ℝ) * (g p.2.1 - a)) ⟨p.2.1, hint⟩).1, (hflow_mem p.1 p.2 h).1⟩
    else p.2
  have hH_cont : Continuous Hfun := by
    let C₁ : Set (unitInterval × X_hi) := {p | g p.2.1 ≤ a}
    let C₂ : Set (unitInterval × X_hi) := {p | a ≤ g p.2.1}
    have hC₁ : IsClosed C₁ := isClosed_le (hg_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const (hg_cont.comp (continuous_subtype_val.comp continuous_snd))
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, C₁, C₂, Set.mem_ofPred_eq]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂
    · refine continuous_snd.continuousOn.congr fun p hp => ?_
      dsimp only [Hfun]
      by_cases h : a ≤ g p.2.1
      · simp only [h, ↓reduceDIte]
        have hEq : g p.2.1 = a := le_antisymm hp h
        have h0 : -(p.1 : ℝ) * (g p.2.1 - a) = 0 := by rw [hEq, sub_self, mul_zero]
        apply Subtype.ext
        change (Φ_norm (-(p.1 : ℝ) * (g p.2.1 - a)) _).1 = p.2.1
        rw [h0, hΦ0]
      · simp only [h, ↓reduceDIte]
    · have hC₂_int : ∀ p ∈ C₂, p.2.1 ∈ CappedInterior U := fun p hp =>
        mem_w2_directed_interior_band hg_bot hg_top (lt_of_lt_of_le ha hp) (lt_of_le_of_lt p.2.2.2 hb)
      have hval_cont : ContinuousOn (fun p : unitInterval × X_hi => (Hfun p).1) C₂ := by
        rw [continuousOn_iff_continuous_domRestrict]
        let toInt : C₂ → CappedInterior U := fun p => ⟨p.1.2.1, hC₂_int p.1 p.2⟩
        have htoInt_cont : Continuous toInt :=
          continuous_induced_rng.mpr (show Continuous (fun p : C₂ => p.1.2.1) from
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have htime_cont : Continuous (fun p : C₂ => -(p.1.1 : ℝ) * (g p.1.2.1 - a)) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).neg.mul
            ((hg_cont.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub continuous_const)
        have hcomp : Continuous (fun p : C₂ => (Φ_norm (-(p.1.1 : ℝ) * (g p.1.2.1 - a)) (toInt p)).1) :=
          continuous_subtype_val.comp (hΦ_sm.continuous.comp (htime_cont.prodMk htoInt_cont))
        refine hcomp.congr fun p => ?_
        change (Φ_norm (-(p.1.1 : ℝ) * (g p.1.2.1 - a)) (toInt p)).1 = (Hfun p.1).1
        dsimp only [Hfun]
        have hp2 : a ≤ g p.1.2.1 := p.2
        simp only [hp2, ↓reduceDIte]
        rfl
      exact continuousOn_iff_continuous_domRestrict.mpr
        (continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hval_cont))
  let H : C(unitInterval × X_hi, X_hi) := ⟨Hfun, hH_cont⟩
  have hH0 : ∀ x : X_hi, H (0, x) = x := fun x => by
    apply Subtype.ext
    change (Hfun (0, x)).1 = x.1
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      have h0 : -((0 : unitInterval) : ℝ) * (g x.1 - a) = 0 := by simp
      change (Φ_norm (-((0 : unitInterval) : ℝ) * (g x.1 - a)) _).1 = x.1
      rw [h0, hΦ0]
    · simp only [h, ↓reduceDIte]
  have hH1 : ∀ x : X_hi, (H (1, x)).1 ∈ X_lo := fun x => by
    change (Hfun (1, x)).1 ∈ X_lo
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      refine ⟨(hflow_mem 1 x h).1.1, ?_⟩
      have hg1 := (hflow_mem 1 x h).2
      change g (Φ_norm (-((1 : unitInterval) : ℝ) * (g x.1 - a)) _).1 ≤ a
      rw [hg1]
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1]; linarith
    · simp only [h, ↓reduceDIte]; exact ⟨x.2.1, le_of_not_ge h⟩
  have hHfix : ∀ t (x : X_hi), x.1 ∈ X_lo → H (t, x) = x := fun t x hx => by
    apply Subtype.ext
    change (Hfun (t, x)).1 = x.1
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      have hEq : g x.1 = a := le_antisymm hx.2 h
      have h0 : -(t : ℝ) * (g x.1 - a) = 0 := by rw [hEq, sub_self, mul_zero]
      change (Φ_norm (-(t : ℝ) * (g x.1 - a)) _).1 = x.1
      rw [h0, hΦ0]
    · simp only [h, ↓reduceDIte]
  exact ⟨H, hH0, hH1, hHfix⟩


#print axioms W2DirectedMorseData5D.reverse
#print axioms w2_reverse_exact_morse_ball_5d
#print axioms exists_w2_directed_regular_sublevel_retraction

end Poincare4DModern.Outer
