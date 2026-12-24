import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MovingSphereMixedDeletion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GuideTaggedSources4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An arbitrarily narrow positive rectangular moving sphere strip contains
exactly its own mixed endpoint labels and no old same-family coincidence,
including the distinguished diagonal label. This is a property of the
actual current mixed-arc family (after protected rebasing), not a new
universal local-move assumption. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

lemma moving_sphere_param_endpoint (k : D.κ) (b : Bool) :
    D.sphereStripParam k (stripSphereEndpoint b) = (D.pair k).spherePoint b := by
  apply Subtype.ext
  change sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereStripBase k (stripSphereEndpoint b))) = _
  unfold sphereStripBase
  have h (b : Bool) : stage3ArcAffine (D.sphereY k) true (stripSphereEndpoint b) =
      WithLp.toLp 2 ![(if b then 1/4 else -(1/4) : ℝ), D.sphereY k] := by
    cases b <;> ext j <;> fin_cases j <;> norm_num [stripSphereEndpoint,stage3ArcAffine]
  rw [h]
  cases b
  · exact D.sphereLo k
  · exact D.sphereHi k

lemma moving_sphere_param_not_bad (k : D.κ) (q : Euc 2)
    (h0 : |q 0| ≤ D.stripRadius k) (h1 : |q 1| ≤ 1 + D.stripRadius k) :
    D.sphereStripParam k q ∉ S.sphereCrossBad (D.pair k).sphere := by
  have hd : D.stripRadius k ≤ D.sphereMargin k := (min_le_right _ _).trans (min_le_right _ _)
  apply D.sphereRect k (stage3ArcAffine (D.sphereY k) true q)
  · change |q 1 / 4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [D.stripRadius_pos k]
  · change |D.sphereY k + q 0 - D.sphereY k| ≤ _
    rw [add_sub_cancel_left]
    exact h0.trans hd

/-- A selected moving strip can meet the source endpoints of a different
pair on its sphere only if that pair has the same Whitney label. -/
theorem moving_sphere_param_endpoint_label (k l : D.κ) (b : Bool) (q : Euc 2)
    (h0 : |q 0| ≤ D.stripRadius k)
    (hi : (D.pair l).sphere = (D.pair k).sphere)
    (he : (D.pair l).spherePoint b = D.sphereStripParam k q) : l = k := by
  obtain ⟨hMap,hNorth,hRadius⟩ := D.sphereMap_same l k hi
  have hv := congrArg Subtype.val he
  rw [← D.moving_sphere_param_endpoint l b] at hv
  change sphereReflectTo (D.sphereNorth l)
    (sphereS2HemispherePlus (D.sphereRadius l • D.sphereMap l
      (stage3ArcAffine (D.sphereY l) true (stripSphereEndpoint b)))) =
    sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k
      (stage3ArcAffine (D.sphereY k) true q))) at hv
  rw [hMap,hNorth,hRadius] at hv
  have hc := congrArg (sphereReflectTo (D.sphereNorth k)) hv
  rw [sphereReflectTo_involutive,sphereReflectTo_involutive] at hc
  have hsm := sphereS2HemispherePlus_injective hc
  have hvec : stage3ArcAffine (D.sphereY l) true (stripSphereEndpoint b) =
      stage3ArcAffine (D.sphereY k) true q := by
    apply (D.sphereMap k).injective
    have h' := congrArg (fun v : Euc 2 => (D.sphereRadius k)⁻¹ • v) hsm
    simpa only [smul_smul,inv_mul_cancel₀ (D.sphereRadius_pos k).ne',one_smul] using h'
  have hy : D.sphereY l = D.sphereY k + q 0 := by
    have h := congrArg (fun u : Euc 2 => u 1) hvec
    cases b <;> simpa [stage3ArcAffine,stripSphereEndpoint] using h
  by_contra hne
  have hSep := D.sphereSep k l (Ne.symm hne) hi.symm
  rw [hy,show D.sphereY k-(D.sphereY k+q 0) = -q 0 by ring,abs_neg] at hSep
  have hd : D.stripRadius k ≤ D.sphereMargin k := (min_le_right _ _).trans (min_le_right _ _)
  linarith [D.sphereMargin_pos k]

/-- The actual model moving rectangle in the sphere source. -/
def movingPatchSource (k : D.κ) (t s : ℝ) : Set SphereS2 :=
  D.sphereStripParam k '' {q : Euc 2 | |q 0| ≤ t ∧ |q 1| ≤ s}

/-- Exactly the local old-source prerequisites of the signed sphere move. -/
theorem movingPatch_old_labels (k : D.κ) {t s : ℝ}
    (ht : 0 < t) (hs : 1 < s)
    (htle : t ≤ D.stripRadius k) (hsle : s ≤ 1 + D.stripRadius k) :
    let i₀ := (D.pair k).disc
    let j₀ := (D.pair k).sphere
    let a := ((D.pair k).discPoint true,(D.pair k).spherePoint true)
    let b := ((D.pair k).discPoint false,(D.pair k).spherePoint false)
    let A := D.movingPatchSource k t s
    a ∈ S.excessMixed i₀ j₀ ∧ b ∈ S.excessMixed i₀ j₀ ∧
    a.2 ∈ A ∧ b.2 ∈ A ∧
    fgLocalSign S.F₁ S.G₁ i₀ j₀ a = 1 ∧ fgLocalSign S.F₁ S.G₁ i₀ j₀ b = -1 ∧
    (∀ i (x : ClosedD2) (u : SphereS2), u ∈ A →
      (S.F₁ i).core x = (S.G₁ j₀).core u → i = i₀ ∧ (x,u) ∈ ({a,b} : Set _)) ∧
    (∀ i j, ∀ p ∈ ggLocalSet S.G₁ i j,
      ¬(i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A)) := by
  let i₀ := (D.pair k).disc
  let j₀ := (D.pair k).sphere
  let a := ((D.pair k).discPoint true,(D.pair k).spherePoint true)
  let b := ((D.pair k).discPoint false,(D.pair k).spherePoint false)
  let A := D.movingPatchSource k t s
  have hEx (e : Bool) : ((D.pair k).discPoint e,(D.pair k).spherePoint e) ∈ S.excessMixed i₀ j₀ :=
    ⟨(D.pair k).same_image e,fun _ h => (D.pair k).disc_away_diag e (congrArg Prod.fst h)⟩
  have hA (e : Bool) : (D.pair k).spherePoint e ∈ A := by
    refine ⟨stripSphereEndpoint e,?_,D.moving_sphere_param_endpoint k e⟩
    cases e <;> constructor <;> simp [stripSphereEndpoint] <;> linarith
  have hBad (u : SphereS2) (hu : u ∈ A) : u ∉ S.sphereCrossBad j₀ := by
    obtain ⟨q,hq,rfl⟩ := hu
    exact D.moving_sphere_param_not_bad k q (hq.1.trans htle) (hq.2.trans hsle)
  refine ⟨hEx true,hEx false,hA true,hA false,?_,?_,?_,?_⟩
  · exact (D.pair k).signed true
  · exact (D.pair k).signed false
  · intro i x u hu hEq
    have hRest : i = j₀ → (x,u) ≠ (S.diag_dual_pt i).1 := by
      intro hi h
      subst i
      apply hBad u hu
      exact Or.inr (Set.mem_singleton_iff.mpr (congrArg Prod.snd h))
    obtain ⟨l,e,hd,hg⟩ := D.covers i j₀ x u hEq hRest
    obtain ⟨q,hq,hqu⟩ := hu
    have hl : l = k := D.moving_sphere_param_endpoint_label k l e q
      (hq.1.trans htle) (congrArg Prod.fst hg)
      ((congrArg Prod.snd hg).trans hqu.symm)
    subst l
    have hi : i = i₀ := (congrArg Prod.fst hd).symm
    refine ⟨hi,?_⟩
    have hp : ((D.pair k).discPoint e,(D.pair k).spherePoint e) = (x,u) :=
      Prod.ext (congrArg (fun z : ι × ClosedD2 => z.2) hd) (congrArg (fun z : ι × SphereS2 => z.2) hg)
    cases e
    · exact Or.inr (Set.mem_singleton_iff.mpr hp.symm)
    · exact Or.inl hp.symm
  · intro i j p hp
    constructor
    · rintro ⟨hi,hpA⟩
      subst i
      exact hBad p.1 hpA (Or.inl ⟨j,p.2,hp.1,hp.2⟩)
    · rintro ⟨hj,hpA⟩
      subst j
      exact hBad p.2 hpA (Or.inl ⟨i,p.1,fun h => hp.1 h.symm,hp.2.symm⟩)

end Stage3MixedWhitneyArcs
end
#print axioms Stage3MixedWhitneyArcs.movingPatch_old_labels
end Poincare4DModern.Core
