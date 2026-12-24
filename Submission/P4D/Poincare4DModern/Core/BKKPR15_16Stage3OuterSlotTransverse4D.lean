import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TransverseTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The explicit boundary-twist slot intersection is an actual transverse
intersection with the selected original sphere, and not merely a hit in
the model coordinates. It avoids all other sphere preimages and every
original sphere guiding arc. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section Slots
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

private lemma slotCenter_lt {m : ℤ} (j : Fin m.natAbs) :
    |(-(1/4:ℝ) + ((j.1:ℝ) + 1/2)/(2*(m.natAbs:ℝ)))| < 1/4 := by
  have hn : 0 < (m.natAbs:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hbound : (j.1:ℝ) + 1 ≤ (m.natAbs:ℝ) := by exact_mod_cast j.isLt
  have hp : 0 < ((j.1:ℝ)+1/2)/(2*(m.natAbs:ℝ)) := by positivity
  have hq : ((j.1:ℝ)+1/2)/(2*(m.natAbs:ℝ)) < 1/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*(m.natAbs:ℝ))]
    linarith
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private lemma slotEmbed_smooth :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4)) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff
  · exact contDiff_const

private lemma lensInner_closedImage_compact {ε : ℝ} (hε : 0 < ε) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1) := by
  refine (isCompact_closedBall (0:Euc 2) 1).image_of_continuousOn ((lensInnerMap_contDiffOn hε).continuousOn.mono ?_)
  intro u hu
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0:Fin 2)
  have hb : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1 + ε ^ 2
  rw [← sq_abs]
  nlinarith [abs_nonneg (u 0),sq_pos_of_pos hε]

/-- Every explicit twist slot lies strictly outside the compact inner lens
image. The actual margin (34\lambda<3\varepsilon/4) is exported by the band
gluing construction. This gives a genuine open neighborhood on which the
actual Whitney core agrees with its twisted collar formula. -/
private lemma slot_outer_open {ε lam c : ℝ}
    (hε : 0 < ε) (hεlt : ε < 1/4) (hlam : lam < (3/4:ℝ)*ε)
    (hc : |c| < 1/4) :
    (WithLp.toLp 2 ![c,1-c^2-lam] : Euc 2) ∉ lensInnerMap ε '' Metric.closedBall (0:Euc 2) 1 := by
  rintro ⟨u,hu,he⟩
  have hcoord : (lensInnerMap ε u) 0 = c := congrArg (fun p : Euc 2 => p 0) he
  have hmargin := lensInnerMap_top_margin hε hεlt hu (by rw [hcoord]; linarith)
  have hsecond : (lensInnerMap ε u) 1 = 1-c^2-lam := congrArg (fun p : Euc 2 => p 1) he
  rw [hcoord,hsecond] at hmargin
  linarith

/-- The actual source point of a selected sphere-strip coordinate lying
strictly inside its regular rectangle is not an old sphere-sphere
intersection, and can coincide with no other original sphere source. -/
theorem sphereStripParam_unique_core (k : D.κ) (q : Euc 2)
    (h0 : |q 0| ≤ D.sphereMargin k) (h1 : |q 1| ≤ 1)
    (i : ι) (u : SphereS2)
    (heq : D.sphereStripCore k q = (S.G₁ i).core u) :
    ((D.pair k).sphere,D.sphereStripParam k q) = (i,u) := by
  have hrect : D.sphereStripParam k q ∉ S.sphereCrossBad (D.pair k).sphere := by
    apply D.sphereRect k (stage3ArcAffine (D.sphereY k) true q)
    · change |q 1 / 4| ≤ _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith [D.sphereMargin_pos k]
    · change |D.sphereY k + q 0 - D.sphereY k| ≤ _
      rwa [add_sub_cancel_left]
  by_contra hn
  apply hrect
  apply Or.inl
  refine ⟨i,u,hn,?_⟩
  rwa [D.sphereStripCore_param] at heq

private lemma slot_sphereArc_avoid (k : D.κ) {c lam : ℝ}
    (hlam : 0 < lam) (hlamM : lam ≤ D.sphereMargin k) (hc : |c| < 1/4)
    (l : D.κ) (t : unitInterval) :
    D.sphereStripCore k (WithLp.toLp 2 ![lam,c]) ≠ D.sphereArc l t := by
  intro he
  let q : Euc 2 := WithLp.toLp 2 ![lam,c]
  have h := D.sphereArc_core_hit (j := (D.pair k).sphere)
    (x := D.sphereStripParam k q) (by rw [← D.sphereStripCore_param]; exact he.symm)
  have hi : (D.pair l).sphere = (D.pair k).sphere := congrArg Prod.fst h
  have hu : D.β l t = D.sphereStripParam k q := congrArg Prod.snd h
  obtain ⟨hmap,hnorth,hR⟩ := D.sphereMap_same l k hi
  have hv := congrArg Subtype.val hu
  change sphereReflectTo (D.sphereNorth l)
      (sphereS2HemispherePlus (D.sphereRadius l • D.sphereMap l (stripLine (D.sphereY l) t))) =
    sphereReflectTo (D.sphereNorth k)
      (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stage3ArcAffine (D.sphereY k) true q))) at hv
  rw [hmap,hnorth,hR] at hv
  have hh := congrArg (sphereReflectTo (D.sphereNorth k)) hv
  rw [sphereReflectTo_involutive,sphereReflectTo_involutive] at hh
  have hsm := sphereS2HemispherePlus_injective hh
  have hcoords : stripLine (D.sphereY l) t = stage3ArcAffine (D.sphereY k) true q := by
    apply (D.sphereMap k).injective
    have h' := congrArg (fun u : Euc 2 => (D.sphereRadius k)⁻¹ • u) hsm
    simpa only [smul_smul,inv_mul_cancel₀ (D.sphereRadius_pos k).ne',one_smul] using h'
  have hy : D.sphereY l = D.sphereY k + lam := congrArg (fun u : Euc 2 => u 1) hcoords
  have hne : k ≠ l := by intro hk; rw [← hk] at hy; linarith
  have hsep := D.sphereSep k l hne hi.symm
  rw [hy,show D.sphereY k - (D.sphereY k + lam) = -lam by ring,abs_neg,abs_of_pos hlam] at hsep
  linarith

/-- Actual transverse slot intersection, with explicit source point,
uniqueness of the original sphere preimage, and avoidance of every selected
sphere guiding arc. The only additional inputs are the numerical margins
of the verified band gluing construction. -/
theorem actual_outer_twist_slot
    (k : D.κ) {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ) (hρlt : ρ < 1/4) (hρS : ρ ≤ D.stripRadius k)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ
      (Metric.thickening ρ parabLensBdry4D))
    (hΦbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]))
    (hlamε : 34 * W.lam_box < (3/4:ℝ)*W.ε)
    (hlamρ : 81 * W.lam_box < ρ/8)
    (j : Fin W.m.natAbs) :
    let c := -(1/4:ℝ) + ((j.1:ℝ)+1/2)/(2*(W.m.natAbs:ℝ))
    let p : Euc 2 := WithLp.toLp 2 ![c,1-c^2-W.lam_box]
    let q : Euc 2 := WithLp.toLp 2 ![W.lam_box,c]
    let u := D.sphereStripParam k q
    p ∈ parabLensInt2D ∧
    p ∉ lensInnerMap W.ε '' Metric.closedBall (0:Euc 2) 1 ∧
    W.wCore p = (S.G₁ (D.pair k).sphere).core u ∧
    IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) u)
      p (sphereLocalCoord4D u) ∧
    (∀ i (v : SphereS2), W.wCore p = (S.G₁ i).core v → ((D.pair k).sphere,u) = (i,v)) ∧
    (∀ l (t : unitInterval), W.wCore p ≠ D.sphereArc l t) := by
  intro c p q u
  have hc : |c| < 1/4 := slotCenter_lt j
  have hc2 : c^2 < 1/16 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hlam0 := W.hlam_pos
  have hlam1 := W.hlam_lt
  have hlamε : W.lam_box < (3/4:ℝ)*W.ε := by linarith
  have hlamρ : W.lam_box < ρ/4 := by linarith
  have hεlt : W.ε < 1/4 := by linarith [W.hε_le.trans (min_le_right _ _)]
  have hp : p ∈ parabLensInt2D := by
    refine ⟨?_,?_,?_⟩
    · change |c| < 1; linarith
    · change c^2-1 < 1-c^2-W.lam_box; linarith
    · change 1-c^2-W.lam_box < 1-c^2; linarith
  have hpout := slot_outer_open W.hε_pos hεlt hlamε hc
  let f : Euc 2 → Euc4 := fun v => collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0:ℝ),v 0,v 1,0])
  let g : Euc 2 → Euc4 := parabSheetG
  obtain ⟨hfg,htr_model⟩ := collarTwistMap_core_transverse_parabSheetG W.m W.hlam_pos W.hlam_lt j
  have heqmodel : f p = g q := hfg
  have htr : LinearMap.range (fderiv ℝ f p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ g q).toLinearMap = ⊤ := htr_model
  let z_p : Euc4 := WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
  let z_q : Euc4 := WithLp.toLp 2 ![(0:ℝ),c,1-c^2,0]
  have hq_bdry : z_q ∈ parabLensBdry4D := ⟨rfl,rfl,by change |c| ≤ 1; linarith,Or.inr rfl⟩
  have hp_thick : z_p ∈ Metric.thickening ρ parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q,hq_bdry,?_⟩
    have hsq : dist z_p z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp [z_p,z_q,p,Real.norm_eq_abs,sq_abs] <;> ring
    nlinarith [show 0 ≤ dist z_p z_q from dist_nonneg,hlamρ]
  have hg_thick : g q ∈ Metric.thickening ρ parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q,hq_bdry,?_⟩
    have hsq : dist (g q) z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp [g,z_q,q,parabSheetG,Real.norm_eq_abs,sq_abs]
    nlinarith [show 0 ≤ dist (g q) z_q from dist_nonneg,hlamρ]
  have hf_thick : f p ∈ Metric.thickening ρ parabLensBdry4D := heqmodel.symm ▸ hg_thick
  let V : Set Euc4 := Metric.thickening ρ parabLensBdry4D ∩
    {z | -(W.lam_box / 8) < 1 - z 1 ^ 2 - z 2}
  have hVopen : IsOpen V :=
    Metric.isOpen_thickening.inter (isOpen_lt continuous_const
      ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 4)).continuous.pow 2)).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 4)).continuous))
  have hzV : z_p ∈ V := by
    refine ⟨hp_thick,?_⟩
    change -(W.lam_box/8) < 1-c^2-(1-c^2-W.lam_box)
    linarith
  have hct_sm : ContDiffOn ℝ ∞ (collarTwistMap W.m W.lam_box) V :=
    (collarTwistMap_contDiffOn W.m W.hlam_pos hρlt).mono
    (show V ⊆ _ from fun z hz => ⟨hz.1,fun _ _ => hz.2⟩)
  have hf_sm : DifferentiableAt ℝ f p := by
    have hh : ContDiffAt ℝ ∞ (collarTwistMap W.m W.lam_box) z_p :=
      hct_sm.contDiffAt (hVopen.mem_nhds hzV)
    change DifferentiableAt ℝ ((collarTwistMap W.m W.lam_box) ∘
      (fun v : Euc 2 => (WithLp.toLp 2 ![(0:ℝ),v 0,v 1,0] : Euc4))) p
    exact (hh.comp p slotEmbed_smooth.contDiffAt).differentiableAt (by simp)
  have hW_ev : W.wCore =ᶠ[𝓝 p] Φ ∘ f := by
    let A := lensInnerMap W.ε '' Metric.closedBall (0:Euc 2) 1
    have hA : IsCompact A := lensInner_closedImage_compact W.hε_pos
    have hopen : IsOpen (parabLensInt2D ∩ Aᶜ) := isOpen_parabLensInt2D.inter hA.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds ⟨hp,hpout⟩] with t ht
    exact W.core_outer_eq_collarTwist t (parabLensInt2D_subset_parabLens2D ht.1)
      (fun h => ht.2 (Set.image_mono ((Metric.ball_subset_closedBall).trans
        (Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε]))) h))
  have hG_ev : D.sphereStripCore k =ᶠ[𝓝 q] Φ ∘ g := by
    let R : Set (Euc 2) := {v | |v 1| < 1+ρ/4 ∧ |v 0| < ρ/4}
    have hR : IsOpen R :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const)
    have hqR : q ∈ R := by
      refine ⟨?_,?_⟩
      · change |c| < 1+ρ/4; linarith
      · change |W.lam_box| < ρ/4; rwa [abs_of_pos hlam0]
    filter_upwards [hR.mem_nhds hqR] with v hv
    have hv' : (WithLp.toLp 2 ![v 0,v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
    have he := hG (v 0) (v 1) hv.1.le hv.2
    rw [hv'] at he
    exact he.symm
  have htr_strip := stage3_model_transverse_transport heqmodel
    (hΦsm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hf_thick))
    (hΦbij _ hf_thick) hf_sm (parabSheetG_contDiff.differentiable (by simp) q)
    hW_ev hG_ev htr
  have hhit : W.wCore p = D.sphereStripCore k q := by
    have h1 := hW_ev.self_of_nhds
    have h2 := hG_ev.self_of_nhds
    change W.wCore p = Φ (f p) at h1
    change D.sphereStripCore k q = Φ (g q) at h2
    rw [h1,h2,heqmodel]
  have hlamM : W.lam_box ≤ D.sphereMargin k :=
    hlamρ.le.trans ((by linarith : ρ/4 ≤ ρ).trans
      (hρS.trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨hp,hpout,hhit.trans (D.sphereStripCore_param k q),D.sphereStripCore_transverse_original k htr_strip,?_,?_⟩
  · intro i v he
    exact D.sphereStripParam_unique_core k q (by change |W.lam_box| ≤ _; rwa [abs_of_pos hlam0])
      (by change |c| ≤ 1; linarith) i v (hhit.symm.trans he)
  · intro l t he
    exact D.slot_sphereArc_avoid k hlam0 hlamM hc l t (hhit.symm.trans he)

end Stage3MixedWhitneyArcs
end Slots

#print axioms Stage3MixedWhitneyArcs.sphereStripParam_unique_core
#print axioms Stage3MixedWhitneyArcs.actual_outer_twist_slot
end Poincare4DModern.Core
