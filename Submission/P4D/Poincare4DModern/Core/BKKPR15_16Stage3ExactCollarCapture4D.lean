import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarCapture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Capture the two actual local sheet patches in the selected collar chart
by shrinking its width. The capture is proved by compactness and explicit
inverse strip coordinates, avoiding an unsupported ambient separation
claim for arbitrary sheets. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ExactCapture
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

private def discStripInv (k : D.κ) (b : Bool) (x : ClosedD2) : Euc 2 :=
  let q := (D.discMap k).symm x.1
  flipEuc2 b (WithLp.toLp 2 ![4 * q 0,q 1 - D.discY k])

private lemma discStripInv_cont (k : D.κ) (b : Bool) :
    Continuous (D.discStripInv k b) := by
  have hq : Continuous (fun x : ClosedD2 => (D.discMap k).symm x.1) :=
    (D.discMap k).symm.continuous.comp continuous_subtype_val
  have h : Continuous (fun x : ClosedD2 => (WithLp.toLp 2
      ![4 * ((D.discMap k).symm x.1) 0, ((D.discMap k).symm x.1) 1 - D.discY k] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hq)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hq).sub continuous_const
  exact (flipEuc2_contDiff b).continuous.comp h

private lemma discStripInv_α (k : D.κ) (b : Bool) (t : unitInterval) :
    D.discStripInv k b (D.α k t) = WithLp.toLp 2 ![(2 * (t:ℝ) - 1),0] := by
  change flipEuc2 b (WithLp.toLp 2 ![4 * ((D.discMap k).symm (D.discMap k (stripLine (D.discY k) t))) 0,
    ((D.discMap k).symm (D.discMap k (stripLine (D.discY k) t))) 1 - D.discY k]) = _
  rw [(D.discMap k).symm_apply_apply]
  cases b <;> ext j <;> fin_cases j <;> simp [flipEuc2,stripLine] <;> ring

private lemma discStripInv_core (k : D.κ) (b : Bool) (x : ClosedD2) :
    D.orientedDiscStripMap k b
      (euc2ProdToEuc4 (D.discStripInv k b x,0)) = (S.F₁ (D.pair k).disc).core x := by
  unfold orientedDiscStripMap discStripMap stage3StripBaseLift
  simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
  unfold discStripInv
  rw [flipEuc2_involutive]
  unfold discStripBase
  simp only [Function.comp_apply]
  have hcoord : stage3ArcAffine (D.discY k) false
      (WithLp.toLp 2 ![4 * ((D.discMap k).symm x.1) 0,((D.discMap k).symm x.1) 1 - D.discY k]) =
      (D.discMap k).symm x.1 := by
    ext j; fin_cases j <;> simp [stage3ArcAffine] <;> ring
  rw [hcoord,(D.discMap k).apply_symm_apply]
  exact (S.F₁ (D.pair k).disc).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)

private def sphereReflected (k : D.κ) (u : SphereS2) : SphereS2 :=
  ⟨sphereReflectTo (D.sphereNorth k) u.1, sphereReflectTo_mem_sphere _ u.2⟩

private def sphereGood (k : D.κ) : Set SphereS2 :=
  {u | -(1:ℝ) < (D.sphereReflected k u).1 2}

private lemma sphereGood_open (k : D.κ) : IsOpen (D.sphereGood k) :=
  isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((continuous_sphereReflectTo (D.sphereNorth k)).comp continuous_subtype_val))

private def sphereStripInv (k : D.κ) (u : SphereS2) : Euc 2 :=
  let q := (D.sphereMap k).symm ((D.sphereRadius k)⁻¹ • sphereUPlus (D.sphereReflected k u))
  WithLp.toLp 2 ![q 1 - D.sphereY k,4 * q 0]

private lemma sphereStripInv_contOn (k : D.κ) :
    ContinuousOn (D.sphereStripInv k) (D.sphereGood k) := by
  intro u hu
  have href : Continuous (fun x : SphereS2 => (D.sphereReflected k x).1) :=
    (continuous_sphereReflectTo (D.sphereNorth k)).comp continuous_subtype_val
  have hcoord (i : Fin 3) : Continuous (fun x : SphereS2 => (D.sphereReflected k x).1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp href
  have hden : 1 + (D.sphereReflected k u).1 2 ≠ 0 := by
    change -(1:ℝ) < (D.sphereReflected k u).1 2 at hu
    linarith
  have hc : ContinuousAt (fun x : SphereS2 => sphereUPlus (D.sphereReflected k x)) u := by
    unfold sphereUPlus
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun j => ?_)
    fin_cases j
    · exact (hcoord 0).continuousAt.div (continuousAt_const.add (hcoord 2).continuousAt) hden
    · exact (hcoord 1).continuousAt.div (continuousAt_const.add (hcoord 2).continuousAt) hden
  have hmap : ContinuousAt (fun x : SphereS2 =>
      (D.sphereMap k).symm ((D.sphereRadius k)⁻¹ • sphereUPlus (D.sphereReflected k x))) u :=
    (D.sphereMap k).symm.continuous.continuousAt.comp (hc.const_smul ((D.sphereRadius k)⁻¹))
  apply ContinuousAt.continuousWithinAt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun j => ?_)
  fin_cases j
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt).comp hmap).sub continuousAt_const
  · exact continuousAt_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt).comp hmap)

private lemma sphereReflected_β (k : D.κ) (t : unitInterval) :
    D.sphereReflected k (D.β k t) =
      ⟨sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) t)),
        sphereS2HemispherePlus_mem_sphere _⟩ := by
  apply Subtype.ext
  change sphereReflectTo (D.sphereNorth k) (sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) t)))) = _
  rw [sphereReflectTo_involutive]

private lemma sphereGood_β (k : D.κ) (t : unitInterval) : D.β k t ∈ D.sphereGood k := by
  change -(1:ℝ) < (D.sphereReflected k (D.β k t)).1 2
  rw [D.sphereReflected_β]
  change -(1:ℝ) < (1 - (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) t)) 0 ^ 2 -
    (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) t)) 1 ^ 2) / _
  rw [lt_div_iff₀ (stereoDenom_pos _)]
  unfold stereoDenom
  ring_nf
  norm_num

private lemma sphereStripInv_β (k : D.κ) (t : unitInterval) :
    D.sphereStripInv k (D.β k t) = WithLp.toLp 2 ![(0:ℝ),2 * (t:ℝ) - 1] := by
  unfold sphereStripInv
  rw [D.sphereReflected_β,sphereUPlus_sphereS2HemispherePlus,smul_smul,
    inv_mul_cancel₀ (D.sphereRadius_pos k).ne',one_smul,(D.sphereMap k).symm_apply_apply]
  ext j; fin_cases j <;> simp [stripLine] <;> ring

private lemma sphereStripInv_core (k : D.κ) (u : SphereS2) (hu : u ∈ D.sphereGood k) :
    D.sphereStripMap k (euc2ProdToEuc4 (D.sphereStripInv k u,0)) =
      (S.G₁ (D.pair k).sphere).core u := by
  unfold sphereStripMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hflip (q : Euc 2) : flipEuc2 false q = q := by ext j; fin_cases j <;> simp [flipEuc2]
  rw [hflip]
  unfold sphereStripBase sphereStripInv
  let q := (D.sphereMap k).symm ((D.sphereRadius k)⁻¹ • sphereUPlus (D.sphereReflected k u))
  have hcoord : stage3ArcAffine (D.sphereY k) true (WithLp.toLp 2 ![q 1 - D.sphereY k,4 * q 0]) = q := by
    ext j; fin_cases j <;> simp [stage3ArcAffine] <;> ring
  change (S.G₁ (D.pair k).sphere).extMap (sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k
      (stage3ArcAffine (D.sphereY k) true (WithLp.toLp 2 ![q 1 - D.sphereY k,4 * q 0])))),0) = _
  rw [hcoord]
  dsimp [q]
  rw [(D.sphereMap k).apply_symm_apply,smul_smul,mul_inv_cancel₀ (D.sphereRadius_pos k).ne',one_smul]
  have hparam : sphereS2HemispherePlus (sphereUPlus (D.sphereReflected k u)) = (D.sphereReflected k u).1 :=
    sphereS2HemispherePlus_uPlus hu
  rw [hparam]
  change (S.G₁ (D.pair k).sphere).extMap
    (sphereReflectTo (D.sphereNorth k) (sphereReflectTo (D.sphereNorth k) u.1),0) = _
  rw [sphereReflectTo_involutive]
  exact (S.G₁ (D.pair k).sphere).extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩

private lemma core_model_decomp (p : Euc 2) :
    (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
  ext j; fin_cases j <;> rfl

/-- Every preimage of an original sheet in a sufficiently thin chosen
collar is exactly in the corresponding parabolic model sheet. No other
input sheet can meet the thin collar. The proof captures actual source
parameters, then uses injectivity of the original (larger) collar chart. -/
theorem exists_exact_shrunken_collar {k : D.κ} {b : Bool} {ρ : ℝ}
    (hρ : 0 < ρ) {Φ : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D, ∀ i (x : ClosedD2),
        Φ z = (S.F₁ i).core x →
        i = (D.pair k).disc ∧ ∃ p : Euc 2, z = parabSheetF p ∧
          D.orientedDiscStripMap k b (euc2ProdToEuc4 (p,0)) = (S.F₁ i).core x) ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D, ∀ i (u : SphereS2),
        Φ z = (S.G₁ i).core u →
        i = (D.pair k).sphere ∧ ∃ p : Euc 2, z = parabSheetG p ∧
          D.sphereStripMap k (euc2ProdToEuc4 (p,0)) = (S.G₁ i).core u) := by
  let A_F : Set (Euc 2) := {p | |p 0| < 1+ρ/4 ∧ |p 1| < ρ/4} ∩
    parabSheetF ⁻¹' Metric.thickening ρ parabLensBdry4D
  let A_G : Set (Euc 2) := {p | |p 1| < 1+ρ/4 ∧ |p 0| < ρ/4} ∩
    parabSheetG ⁻¹' Metric.thickening ρ parabLensBdry4D
  have hFopen : IsOpen A_F :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)).inter
      (Metric.isOpen_thickening.preimage parabSheetF_contDiff.continuous)
  have hGopen : IsOpen A_G :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const)).inter
      (Metric.isOpen_thickening.preimage parabSheetG_contDiff.continuous)
  let U_F : Set ClosedD2 := D.discStripInv k b ⁻¹' A_F
  let U_G : Set SphereS2 := D.sphereGood k ∩ D.sphereStripInv k ⁻¹' A_G
  have hUF : IsOpen U_F := hFopen.preimage (D.discStripInv_cont k b)
  have hUG : IsOpen U_G :=
    (D.sphereStripInv_contOn k).isOpen_inter_preimage (D.sphereGood_open k) hGopen
  have hAF (s : ℝ) (hs : |s| ≤ 1) : (WithLp.toLp 2 ![s,(0:ℝ)] : Euc 2) ∈ A_F := by
    refine ⟨⟨by change |s| < _; linarith, by change |(0:ℝ)| < _; rw [abs_zero]; positivity⟩,
      Metric.self_subset_thickening hρ parabLensBdry4D ?_⟩
    exact ⟨rfl,rfl,hs,Or.inl rfl⟩
  have hAG (s : ℝ) (hs : |s| ≤ 1) : (WithLp.toLp 2 ![(0:ℝ),s] : Euc 2) ∈ A_G := by
    refine ⟨⟨by change |s| < _; linarith, by change |(0:ℝ)| < _; rw [abs_zero]; positivity⟩,
      Metric.self_subset_thickening hρ parabLensBdry4D ?_⟩
    exact ⟨rfl,rfl,hs,Or.inr rfl⟩
  have hFarc : Set.range (D.α k) ⊆ U_F := by
    rintro _ ⟨t,rfl⟩
    change D.discStripInv k b (D.α k t) ∈ A_F
    rw [D.discStripInv_α]
    exact hAF _ (abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩)
  have hGarc : Set.range (D.β k) ⊆ U_G := by
    rintro _ ⟨t,rfl⟩
    refine ⟨D.sphereGood_β k t,?_⟩
    change D.sphereStripInv k (D.β k t) ∈ A_G
    rw [D.sphereStripInv_β]
    exact hAG _ (abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩)
  obtain ⟨V,hV,hIV,hVF,hVG⟩ := D.exists_open_collar_capture k hUF hUG hFarc hGarc
  have hboundary : Φ '' parabLensBdry4D ⊆ D.image k := by
    rintro _ ⟨z,hz,rfl⟩
    let s := z 1
    have hs : s ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hz.2.2.1
    rcases hz.2.2.2 with hzb|hzt
    · have heq : z = parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)]) := by
        ext j; fin_cases j
        · exact hz.1
        · rfl
        · exact hzb
        · exact hz.2.1
      rw [heq,hF s 0 (by linarith [hz.2.2.1]) (by rw [abs_zero]; positivity),D.orientedDiscStripMap_on_arc]
      exact Or.inl ⟨stripClock s hs,(D.discStripMap_on_arc k s hs).symm⟩
    · have heq : z = parabSheetG (WithLp.toLp 2 ![(0:ℝ),s]) := by
        ext j; fin_cases j
        · exact hz.1
        · rfl
        · exact hzt
        · exact hz.2.1
      rw [heq,hG 0 s (by linarith [hz.2.2.1]) (by rw [abs_zero]; positivity)]
      exact Or.inr ⟨stripClock s hs,(D.sphereStripMap_on_arc k s hs).symm⟩
  let O := Metric.thickening ρ parabLensBdry4D ∩ Φ ⁻¹' V
  have hO : IsOpen O := hsm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hV
  have hsub : parabLensBdry4D ⊆ O := fun z hz =>
    ⟨Metric.self_subset_thickening hρ _ hz,hIV (hboundary ⟨z,hz,rfl⟩)⟩
  obtain ⟨d,hd,hds⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hO hsub
  let ρ' := min ρ d
  have hd' : Metric.thickening ρ' parabLensBdry4D ⊆ O :=
    (Metric.thickening_mono (min_le_right ρ d) _).trans hds
  refine ⟨ρ',lt_min hρ hd,min_le_left _ _,?_,?_⟩
  · intro z hz i x he
    have hzO := hd' hz
    obtain ⟨hi,hx⟩ := hVF i x (he ▸ hzO.2)
    subst i
    let p := D.discStripInv k b x
    have hp : p ∈ A_F := hx
    have hc := D.discStripInv_core k b x
    have hv : Φ (parabSheetF p) = (S.F₁ (D.pair k).disc).core x := by
      have hp_eq : (WithLp.toLp 2 ![p 0,p 1] : Euc 2) = p := by ext j; fin_cases j <;> rfl
      have h := hF (p 0) (p 1) hp.1.1.le hp.1.2
      rw [hp_eq,core_model_decomp] at h
      exact h.trans hc
    exact ⟨rfl,p,hinj hzO.1 hp.2 (he.trans hv.symm),hc⟩
  · intro z hz i u he
    have hzO := hd' hz
    obtain ⟨hi,hu⟩ := hVG i u (he ▸ hzO.2)
    subst i
    let p := D.sphereStripInv k u
    have hp : p ∈ A_G := hu.2
    have hc := D.sphereStripInv_core k u hu.1
    have hv : Φ (parabSheetG p) = (S.G₁ (D.pair k).sphere).core u := by
      have hp_eq : (WithLp.toLp 2 ![p 0,p 1] : Euc 2) = p := by ext j; fin_cases j <;> rfl
      have h := hG (p 0) (p 1) hp.1.1.le hp.1.2
      rw [hp_eq,core_model_decomp] at h
      exact h.trans hc
    exact ⟨rfl,p,hinj hzO.1 hp.2 (he.trans hv.symm),hc⟩

/-- The two guiding source arcs have arbitrarily narrow open source
neighborhoods represented by the actual normalized strip maps. In particular
their complements are closed subsets of the compact source surfaces. -/
theorem exists_guiding_source_patches (k : D.κ) (b : Bool)
    {a : ℝ} (ha : 0 < a) :
    ∃ U_F : Set ClosedD2, ∃ U_G : Set SphereS2,
      IsOpen U_F ∧ IsOpen U_G ∧ Set.range (D.α k) ⊆ U_F ∧ Set.range (D.β k) ⊆ U_G ∧
      (∀ x ∈ U_F, ∃ p : Euc 2, |p 0| < 1+a ∧ |p 1| < a ∧
        D.orientedDiscStripMap k b (euc2ProdToEuc4 (p,0)) =
          (S.F₁ (D.pair k).disc).core x) ∧
      (∀ u ∈ U_G, ∃ p : Euc 2, |p 1| < 1+a ∧ |p 0| < a ∧
        D.sphereStripMap k (euc2ProdToEuc4 (p,0)) =
          (S.G₁ (D.pair k).sphere).core u) := by
  let A_F : Set (Euc 2) := {p | |p 0| < 1+a ∧ |p 1| < a}
  let A_G : Set (Euc 2) := {p | |p 1| < 1+a ∧ |p 0| < a}
  have hFopen : IsOpen A_F :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const))
  have hGopen : IsOpen A_G :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const))
  let U_F : Set ClosedD2 := D.discStripInv k b ⁻¹' A_F
  let U_G : Set SphereS2 := D.sphereGood k ∩ D.sphereStripInv k ⁻¹' A_G
  have hUF : IsOpen U_F := hFopen.preimage (D.discStripInv_cont k b)
  have hUG : IsOpen U_G :=
    (D.sphereStripInv_contOn k).isOpen_inter_preimage (D.sphereGood_open k) hGopen
  refine ⟨U_F,U_G,hUF,hUG,?_,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    change D.discStripInv k b (D.α k t) ∈ A_F
    rw [D.discStripInv_α]
    have hs : |2 * (t : ℝ)-1| ≤ 1 := abs_le.mpr
      ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
    exact ⟨by change |2*(t:ℝ)-1| < 1+a; linarith,
      by change |(0:ℝ)| < a; simpa⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨D.sphereGood_β k t,?_⟩
    change D.sphereStripInv k (D.β k t) ∈ A_G
    rw [D.sphereStripInv_β]
    have hs : |2 * (t : ℝ)-1| ≤ 1 := abs_le.mpr
      ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
    exact ⟨by change |2*(t:ℝ)-1| < 1+a; linarith,
      by change |(0:ℝ)| < a; simpa⟩
  · intro x hx
    exact ⟨D.discStripInv k b x,hx.1,hx.2,D.discStripInv_core k b x⟩
  · intro u hu
    exact ⟨D.sphereStripInv k u,hu.2.1,hu.2.2,D.sphereStripInv_core k u hu.1⟩

#print axioms Stage3MixedWhitneyArcs.exists_guiding_source_patches

end Stage3MixedWhitneyArcs
end ExactCapture

#print axioms Stage3MixedWhitneyArcs.exists_exact_shrunken_collar
end Poincare4DModern.Core
