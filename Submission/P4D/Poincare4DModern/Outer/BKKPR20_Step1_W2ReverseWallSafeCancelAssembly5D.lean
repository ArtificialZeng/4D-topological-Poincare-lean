import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallSafeCancelAssembly5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reverse-height form of wall-safe cancellation assembly. The end manifolds are
unchanged; only the height and its vector field are reflected. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

open private isCriticalPt_and_isMorse_affine_5d neg_vf_lieDeriv_neg_5d
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Raw cancellation of the reflected height 5-F with field -X assembles back
to the original boundary orientation, retaining all controls and wall signs. -/
theorem w2_wallTrapped_of_reverse_wallSafe_cancellation_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (W K K_field : Set (CappedInterior U)) (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hKfield : IsCompact K_field)
    (hKfieldK : K_field ⊆ K)
    (hKfield_wall : ∀ w ∈ K_field, ∀ k : ℕ,
      S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_out : ∀ x ∉ K, g x = 5 - S.F_self x.1)
    (hY_out : ∀ x ∉ K_field, Y.toFun x = S.X_self.neg.toFun x)
    (hW_nc : ∀ x ∈ W, ¬ IsCriticalPt 5 g x)
    (hg_morse : IsMorse 5 g)
    (hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (T.F_self ∘ Subtype.val) = (fun x => 5 - g x) ∧ T.X_self = Y.neg ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_field, T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ x ∉ W) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        T.F_self x.1 = S.F_self x.1 ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ x ∈ V ∧
          ∀ z ∈ V, T.F_self z.1 = S.F_self z.1 ∧ T.X_self.toFun z = S.X_self.toFun z) := by
  let g' : CappedInterior U → ℝ := fun x => 5 - g x
  have hsim : g' = fun x => (-1 : ℝ) * g x + 5 := by
    funext x
    dsimp [g']
    ring
  have haff := isCriticalPt_and_isMorse_affine_5d hg (a := -1) (b := 5) (by norm_num)
  have hcrit (x : CappedInterior U) : IsCriticalPt 5 g' x ↔ IsCriticalPt 5 g x := by
    rw [hsim]
    exact haff.1 x
  have hg' : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g' := contMDiff_const.sub hg
  have hg'_out (x : CappedInterior U) (hx : x ∉ K) : g' x = S.F_self x.1 := by
    dsimp [g']
    rw [hg_out x hx]
    ring
  have hY'_out (x : CappedInterior U) (hx : x ∉ K_field) :
      Y.neg.toFun x = S.X_self.toFun x := by
    change (-1 : ℝ) • Y.toFun x = S.X_self.toFun x
    rw [hY_out x hx]
    change (-1 : ℝ) • ((-1 : ℝ) • S.X_self.toFun x) = _
    simp [neg_one_smul]
  have hLie (x : CappedInterior U) : Y.neg.lieDeriv g' x = Y.lieDeriv g x := by
    have he : mfderivReal 5 g' x = mfderivReal 5 (fun z => -g z) x := by
      ext v
      rw [mfderivReal_eq_localRep ((hg' x).mdifferentiableAt (by simp)),
        mfderivReal_eq_localRep ((hg.neg x).mdifferentiableAt (by simp))]
      have hloc : localRep 5 g' x = fun y => localRep 5 (fun z => -g z) x y + 5 := by
        funext y
        simp [localRep,g',Function.comp_def]
        ring
      rw [hloc,fderiv_add_const]
    change mfderivReal 5 g' x (Y.neg.toFun x) = _
    rw [he]
    exact neg_vf_lieDeriv_neg_5d Y hg x
  exact w2_wallTrapped_of_wallSafe_cancellation_5d S C hDistinct W K K_field hW hK hKW hKfield hKfieldK hKfield_wall
    g' Y.neg hg' hg'_out hY'_out
    (fun x hx hc => hW_nc x hx ((hcrit x).mp hc))
    (by rw [hsim]; exact haff.2 hg_morse)
    (fun x => by rw [hLie]; exact hY_nn x)
    (fun x => by rw [hLie,hcrit]; exact hY_pos x)

#print axioms w2_wallTrapped_of_reverse_wallSafe_cancellation_5d
end Poincare4DModern.Outer
