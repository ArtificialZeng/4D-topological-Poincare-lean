import Poincare4DModern.Core.BKKPR15_16Stage3GuideTaggedSources4D
import Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereMixedDeletion4D

/-! Exact old mixed crossings in the full source rectangle of an active
guide. The current paired arc system covers every non-distinguished
mixed crossing. Separation of the horizontal strip heights excludes
every other pending label throughout the moving rectangle. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section OldHits
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)
namespace Stage3MixedWhitneyArcs

theorem sphereStripParam_not_crossBad (k : D.κ) (q : Euc 2)
    (h1 : |q 1| ≤ 1+D.stripRadius k) (h0 : |q 0| ≤ D.stripRadius k) :
    D.sphereStripParam k q ∉ S.sphereCrossBad (D.pair k).sphere := by
  have hd : D.stripRadius k ≤ D.sphereMargin k := (min_le_right _ _).trans (min_le_right _ _)
  apply D.sphereRect k (stage3ArcAffine (D.sphereY k) true q)
  · change |q 1/4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [D.stripRadius_pos k]
  · change |D.sphereY k+q 0-D.sphereY k| ≤ _
    rw [add_sub_cancel_left]
    exact h0.trans hd

/-- The full current guide rectangle contains exactly the two chosen
mixed crossing sources, whenever it extends beyond both endpoints. -/
theorem sphereStripParam_old_mixed_hit (k : D.κ) (q : Euc 2)
    (h1 : |q 1| ≤ 1+D.stripRadius k) (h0 : |q 0| ≤ D.stripRadius k)
    (i : ι) (x : ClosedD2)
    (he : (S.F₁ i).core x = (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q)) :
    i=(D.pair k).disc ∧ ∃ e : Bool, (x,D.sphereStripParam k q)=
      ((D.pair k).discPoint e,(D.pair k).spherePoint e) := by
  let u := D.sphereStripParam k q
  have hbad := D.sphereStripParam_not_crossBad k q h1 h0
  obtain ⟨l,e,hd,hg⟩ := D.covers i (D.pair k).sphere x u he (by
    intro hi heq
    have hh : u=(S.diag_dual_pt (D.pair k).sphere).1.2 := by
      subst i; exact congrArg Prod.snd heq
    exact hbad (Or.inr (Set.mem_singleton_iff.mpr hh)))
  have hij : (D.pair l).sphere=(D.pair k).sphere := congrArg Prod.fst hg
  have hu : D.β l (endParam e)=u := by rw [D.β_end]; exact congrArg Prod.snd hg
  have hcoord : stripLine (D.sphereY l) (endParam e)=stage3ArcAffine (D.sphereY k) true q := by
    obtain ⟨hmap,hnorth,hR⟩ := D.sphereMap_same l k hij
    have hv := congrArg Subtype.val hu
    change sphereReflectTo (D.sphereNorth l)
        (sphereS2HemispherePlus (D.sphereRadius l • D.sphereMap l (stripLine (D.sphereY l) (endParam e)))) =
      sphereReflectTo (D.sphereNorth k)
        (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stage3ArcAffine (D.sphereY k) true q))) at hv
    rw [hmap,hnorth,hR] at hv
    have hh := congrArg (sphereReflectTo (D.sphereNorth k)) hv
    rw [sphereReflectTo_involutive,sphereReflectTo_involutive] at hh
    have hsm := sphereS2HemispherePlus_injective hh
    apply (D.sphereMap k).injective
    have h' := congrArg (fun u : Euc 2 => (D.sphereRadius k)⁻¹ • u) hsm
    simpa only [smul_smul,inv_mul_cancel₀ (D.sphereRadius_pos k).ne',one_smul] using h' 
  have hlk : l=k := by
    by_contra hne
    have hsep := D.sphereSep k l (Ne.symm hne) hij.symm
    have hY := congrArg (fun v : Euc 2 => v 1) hcoord
    change D.sphereY l = D.sphereY k + q 0 at hY
    have heq : D.sphereY k-D.sphereY l = -q 0 := by linarith
    rw [heq,abs_neg] at hsep
    have hb : D.stripRadius k≤D.sphereMargin k := (min_le_right _ _).trans (min_le_right _ _)
    linarith [D.sphereMargin_pos k]
  subst l
  exact ⟨(congrArg Prod.fst hd).symm,e,
    Prod.ext (congrArg Prod.snd hd).symm (congrArg Prod.snd hg).symm⟩

theorem sphereStripParam_end (k : D.κ) (e : Bool) :
    D.sphereStripParam k (stripSphereEndpoint e)=(D.pair k).spherePoint e := by
  apply Subtype.ext
  change sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereStripBase k (stripSphereEndpoint e))) = _
  unfold sphereStripBase
  have h : stage3ArcAffine (D.sphereY k) true (stripSphereEndpoint e) =
      WithLp.toLp 2 ![(if e then 1/4 else -(1/4) : ℝ), D.sphereY k] := by
    cases e <;> ext j <;> fin_cases j <;> norm_num [stripSphereEndpoint,stage3ArcAffine]
  rw [h]
  cases e
  · exact D.sphereLo k
  · exact D.sphereHi k

/-- No old sphere-family double point can use a source in the selected
guide rectangle. This is the exact old-patch premise of GG replacement. -/
theorem sphereStripParam_old_GG_hit_impossible (k : D.κ) (q : Euc 2)
    (h1 : |q 1|≤1+D.stripRadius k) (h0 : |q 0|≤D.stripRadius k)
    (i : ι) (u : SphereS2)
    (hne : ((D.pair k).sphere,D.sphereStripParam k q)≠(i,u)) :
    (S.G₁ (D.pair k).sphere).core (D.sphereStripParam k q)≠(S.G₁ i).core u := by
  intro he
  exact D.sphereStripParam_not_crossBad k q h1 h0 (Or.inl ⟨i,u,hne,he⟩)

end Stage3MixedWhitneyArcs
end OldHits
#print axioms Stage3MixedWhitneyArcs.sphereStripParam_old_mixed_hit
#print axioms Stage3MixedWhitneyArcs.sphereStripParam_end
#print axioms Stage3MixedWhitneyArcs.sphereStripParam_old_GG_hit_impossible
end Poincare4DModern.Core
