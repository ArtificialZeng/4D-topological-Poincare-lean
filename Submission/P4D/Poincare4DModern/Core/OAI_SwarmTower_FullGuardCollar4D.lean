import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_GenericStage3_4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A fixed re-rooted collar whose complete normal disk agrees with
the recovered incoming product guard. The full normal width of the
old collar is restored before its far half; only the new seam is
thinned. The collar is a genuine topological embedding with open
interior, exactly as the frozen interface requires. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

def swarmGuardRadius (t r : ℝ) : ℝ :=
  if r ≤ t/2 then 3/4 + (t-3/4)*(r-1/4)/(t/2-1/4) else 2*r

theorem swarmGuardRadius_near (t r : ℝ) (ht : 3/4 < t) (hr : t/2 ≤ r) :
    swarmGuardRadius t r = 2*r := by
  by_cases h : r ≤ t/2
  · have he : r = t/2 := le_antisymm h hr
    subst r
    rw [swarmGuardRadius,ite_eq_left le_rfl]
    have hn : t/2-1/4 ≠ 0 := by linarith
    rw [mul_div_cancel_right₀ _ hn]
    ring
  · rw [swarmGuardRadius,ite_eq_right h]

theorem swarmGuardRadius_strictMono {t : ℝ} (ht : 3/4 < t) :
    StrictMono (swarmGuardRadius t) := by
  have hp : 0 < (t-3/4)/(t/2-1/4) := div_pos (by linarith) (by linarith)
  intro a b hab
  by_cases ha : a ≤ t/2
  · by_cases hb : b ≤ t/2
    · simp only [swarmGuardRadius,ite_eq_left ha,ite_eq_left hb]
      have h := mul_lt_mul_of_pos_left (show a-1/4 < b-1/4 by linarith) hp
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at h
      linarith
    · rw [swarmGuardRadius,ite_eq_left ha,swarmGuardRadius,ite_eq_right hb]
      have h := mul_le_mul_of_nonneg_left (show a-1/4 ≤ t/2-1/4 by linarith) hp.le
      rw [div_mul_cancel₀ _ (by linarith : t/2-1/4 ≠ 0),div_mul_eq_mul_div] at h
      exact lt_of_le_of_lt (show (3/4 : ℝ) + (t-3/4)*(a-1/4)/(t/2-1/4) ≤ t by linarith)
        (show t < 2*b by linarith)
  · have hb : ¬ b ≤ t/2 := by linarith
    simp only [swarmGuardRadius,ite_eq_right ha,ite_eq_right hb]
    linarith

theorem swarmGuardRadius_cont {t : ℝ} (ht : 3/4 < t) :
    Continuous (swarmGuardRadius t) := by
  have hcl : IsClosed {r : ℝ | r ≤ t/2} := isClosed_Iic
  apply Continuous.if
  · intro r hr
    have hr' : r = t/2 := by
      change r ∈ frontier (Iic (t/2)) at hr
      rwa [frontier_Iic,mem_singleton_iff] at hr
    subst r
    have h := swarmGuardRadius_near t (t/2) ht le_rfl
    rwa [swarmGuardRadius,ite_eq_left le_rfl] at h
  · exact continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
  · exact continuous_const.mul continuous_id

theorem swarmGuardRadius_bounds {t r : ℝ} (ht : 3/4 < t) (ht1 : t < 1)
    (hr : 1/4 ≤ r) (hr' : r ≤ 1/2) : 3/4 ≤ swarmGuardRadius t r ∧ swarmGuardRadius t r ≤ 1 := by
  have h1 : swarmGuardRadius t (1/4) = 3/4 := by
    rw [swarmGuardRadius,ite_eq_left (by linarith)]
    simp
  have h2 : swarmGuardRadius t (1/2) = 1 := by
    rw [swarmGuardRadius_near t _ ht (by linarith)]
    norm_num
  exact ⟨h1 ▸ (swarmGuardRadius_strictMono ht).monotone hr,
    h2 ▸ (swarmGuardRadius_strictMono ht).monotone hr'⟩

def swarmGuardNormalScale (R r : ℝ) : ℝ :=
  2*R + (1-2*R)*min 1 (max 0 (4*(r-1/2)))

theorem swarmGuardNormalScale_bounds {R : ℝ} (hR : 0 < R) (hR1 : 2*R ≤ 1) (r : ℝ) :
    0 < swarmGuardNormalScale R r ∧ swarmGuardNormalScale R r ≤ 1 := by
  have h0 : 0 ≤ min 1 (max 0 (4*(r-1/2))) := le_min (by norm_num) (le_max_left _ _)
  have h1 := min_le_left (1:ℝ) (max 0 (4*(r-1/2)))
  unfold swarmGuardNormalScale
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hR1) h0,
    mul_nonneg (sub_nonneg.mpr hR1) (sub_nonneg.mpr h1)]

theorem swarmGuardNormalScale_cont (R : ℝ) : Continuous (swarmGuardNormalScale R) :=
  continuous_const.add (continuous_const.mul (continuous_const.min
    (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))))

theorem swarmGuardNormalScale_seam (R : ℝ) : swarmGuardNormalScale R (1/2) = 2*R := by
  norm_num [swarmGuardNormalScale]

theorem swarmGuardNormalScale_far (R r : ℝ) (hr : 3/4 ≤ r) :
    swarmGuardNormalScale R r = 1 := by
  unfold swarmGuardNormalScale
  have h : (1:ℝ) ≤ max 0 (4*(r-1/2)) := le_trans (by linarith) (le_max_right _ _)
  rw [min_eq_left h]
  ring

section Collar
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b b' : FramedDiskBoundary M K}

set_option maxHeartbeats 0 in
theorem swarm_exists_fullGuard_fixedCollar
    (S : SmoothModelSurfaceStage4D b') (C₀ : OuterWhitneyCollar4D b' b)
    {A : Set M} (hSA : S.toThickened.thickening ⊆ A)
    (hCA : range C₀.collarMap ⊆ A) (hAK : Disjoint A K)
    (hClear : Disjoint (S.toThickened.thickening \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf))
    {t R : ℝ} (ht : 3/4 < t) (ht1 : t < 1) (hR : 0 < R) (hR1 : 2*R ≤ 1) :
    ∃ (b'' : FramedDiskBoundary M K) (C : OuterWhitneyCollar4D b'' b),
      range C.collarMap ⊆ A ∧
      (∀ p : outerCollarAnnulus, t/2 ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
        C.collarMap p = S.baseMap (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,(2*R) • p.1.2.1))) ∧
      (∀ p : outerCollarAnnulus, 3/4 ≤ ‖(p.1.1 : Euc2)‖ → C.collarMap p = C₀.collarMap p) ∧
      C.collarMap '' outerCollarClosedHalf ⊆ C₀.collarMap '' outerCollarClosedHalf ∧
      (∀ p : outerCollarAnnulus, 1/2 < ‖(p.1.1 : Euc2)‖ →
        ∃ q : outerCollarAnnulus, 1/2 < ‖(q.1.1 : Euc2)‖ ∧ C.collarMap p = C₀.collarMap q) := by
  classical
  let rad (p : outerCollarAnnulus) := ‖(p.1.1 : Euc2)‖
  have hrad : Continuous rad := (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
  have hradpos (p : outerCollarAnnulus) : 0 < rad p := by
    have hp : 1/4 ≤ rad p := p.2
    linarith
  let uIn (p : outerCollarAnnulus) : Euc2 := (swarmGuardRadius t (rad p) / rad p) • p.1.1.1
  let vIn (p : outerCollarAnnulus) : Euc2 := (2*R) • p.1.2.1
  have huInCont : Continuous uIn :=
    (((swarmGuardRadius_cont ht).comp hrad).div hrad (fun p => (hradpos p).ne')).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hvInCont : Continuous vIn := by
    change Continuous (fun p : outerCollarAnnulus => (2*R:ℝ) • p.1.2.1)
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val) :
      Continuous (fun p : outerCollarAnnulus => p.1.2.1)).const_smul (2*R)
  have huInNorm (p : outerCollarAnnulus) (hp : rad p ≤ 1/2) : ‖uIn p‖ = swarmGuardRadius t (rad p) := by
    have h := swarmGuardRadius_bounds ht ht1 p.2 hp
    dsimp only [uIn]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith [h.1]) (hradpos p).le)]
    change swarmGuardRadius t (rad p) / rad p * rad p = _
    exact div_mul_cancel₀ _ (hradpos p).ne'
  have hvInNorm (p : outerCollarAnnulus) : ‖vIn p‖ ≤ 1 := by
    dsimp [vIn]
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)]
    nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
  let cIn (p : outerCollarAnnulus) := S.baseMap (euc2ProdToEuc4 (uIn p,vIn p))
  have hInSrc (p : outerCollarAnnulus) (hp : rad p ≤ 1/2) :
      euc2ProdToEuc4 (uIn p,vIn p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have hn := swarmGuardRadius_bounds ht ht1 p.2 hp
    let q : StandardHandle :=
      (⟨uIn p,mem_closedBall_zero_iff.mpr ((huInNorm p hp).symm ▸ hn.2)⟩,
        ⟨vIn p,mem_closedBall_zero_iff.mpr (hvInNorm p)⟩)
    refine ⟨q,?_,rfl⟩
    intro j
    have h1 := norm_sub_norm_le (uIn p) (punctureCenter S.toThickened.genus j)
    have h2 := punctureCenter_norm_add_radius_lt_quarter S.genus_pos j
    change punctureRadius S.toThickened.genus ≤ ‖uIn p-punctureCenter S.toThickened.genus j‖
    rw [huInNorm p hp] at h1
    linarith [hn.1]
  have hInCont : ContinuousOn cIn {p | rad p ≤ 1/2} :=
    S.contMDiffOn_baseMap.continuousOn.comp
      (continuous_euc2ProdToEuc4.comp (huInCont.prodMk hvInCont)).continuousOn
      (fun p hp => S.base_subset_dom (hInSrc p hp))
  have hInBody (p : outerCollarAnnulus) (hp : rad p ≤ 1/2) :
      cIn p ∈ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact Or.inl ⟨_,hInSrc p hp,rfl⟩
  have hInNotB (p : outerCollarAnnulus) (hp : rad p < 1/2) :
      cIn p ∉ range b'.map := by
    rintro ⟨q,hq⟩
    have hbSrc := swarm_stage_boundary_sub_base S (mem_range_self q)
    have hqSrc : handleToEuc4 q.1 ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
      refine ⟨q.1,?_,rfl⟩
      intro j
      have hn := mem_sphere_zero_iff_norm.mp q.2
      have hlt := punctureCenter_norm_add_radius_lt_quarter S.genus_pos j
      have htr := norm_sub_norm_le q.1.1.1 (punctureCenter S.toThickened.genus j)
      linarith
    have he := S.injOn_base (hInSrc p hp.le) hqSrc (hq.symm.trans (S.agrees_b q).symm)
    have hu := congrArg (norm ∘ Prod.fst ∘ euc4ToEuc2Prod) he
    simp only [Function.comp_apply,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,huInNorm p hp.le,mem_sphere_zero_iff_norm.mp q.2] at hu
    have hlt := swarmGuardRadius_strictMono ht hp
    rw [swarmGuardRadius_near t (1/2) ht (by linarith),show (2:ℝ)*(1/2)=1 by norm_num] at hlt
    linarith
  let outCoord (p : outerCollarAnnulus) : outerCollarAnnulus :=
    ⟨(p.1.1,⟨swarmGuardNormalScale R (rad p) • p.1.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (swarmGuardNormalScale_bounds hR hR1 _).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2)
        (swarmGuardNormalScale_bounds hR hR1 _).1.le).trans
        (by simpa using (swarmGuardNormalScale_bounds hR hR1 (rad p)).2))⟩),p.2⟩
  have hOutCont : Continuous outCoord := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact ((swarmGuardNormalScale_cont R).comp hrad).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  let cOut := C₀.collarMap ∘ outCoord
  have hAtSeam (p : outerCollarAnnulus) (hp : rad p = 1/2) : cIn p = cOut p := by
    have hu : uIn p = (2:ℝ) • p.1.1.1 := by
      dsimp only [uIn]
      rw [swarmGuardRadius_near t _ ht (by linarith),mul_div_cancel_right₀ _ (hradpos p).ne']
    have hn : ‖uIn p‖ = 1 := by rw [huInNorm p hp.le, hp,swarmGuardRadius_near t _ ht (by linarith)]; norm_num
    let q : attachingRegion :=
      ⟨(⟨uIn p,mem_closedBall_zero_iff.mpr hn.le⟩,⟨vIn p,mem_closedBall_zero_iff.mpr (hvInNorm p)⟩),mem_sphere_zero_iff_norm.mpr hn⟩
    have he : oaiSeamPoint q = outCoord p := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change (1/2:ℝ) • uIn p = p.1.1.1
        rw [hu,smul_smul]; norm_num
      · apply Subtype.ext
        change vIn p = swarmGuardNormalScale R (rad p) • p.1.2.1
        rw [hp,swarmGuardNormalScale_seam]
    have hseam : C₀.collarMap (oaiSeamPoint q) = b'.map q := C₀.seam_eq q
    change S.baseMap (handleToEuc4 q.1) = C₀.collarMap (outCoord p)
    rw [← he,hseam]
    exact S.agrees_b q
  let c (p : outerCollarAnnulus) := if rad p ≤ 1/2 then cIn p else cOut p
  have hcCont : Continuous c := by
    apply continuous_if
    · intro p hp
      have hp1 : rad p ≤ 1/2 := (show IsClosed {p : outerCollarAnnulus | rad p ≤ 1/2} from isClosed_le hrad continuous_const).closure_subset (frontier_subset_closure hp)
      have hp2 : 1/2 ≤ rad p := by
        have hsub : ({q : outerCollarAnnulus | rad q ≤ 1/2} : Set outerCollarAnnulus)ᶜ ⊆
            {q | 1/2 ≤ rad q} := by
          intro q hq
          change ¬ rad q ≤ 1/2 at hq
          exact (lt_of_not_ge hq).le
        have hpcl : p ∈ closure ({q : outerCollarAnnulus | rad q ≤ 1/2} : Set outerCollarAnnulus)ᶜ := by
          rw [frontier_eq_closure_inter_closure] at hp
          exact hp.2
        exact closure_minimal hsub (isClosed_le continuous_const hrad) hpcl
      exact hAtSeam p (le_antisymm hp1 hp2)
    · exact hInCont.mono (isClosed_le hrad continuous_const).closure_subset
    · exact (C₀.isEmbedding.continuous.comp hOutCont).continuousOn
  have hCIn (p : outerCollarAnnulus) (hp : rad p ≤ 1/2) : c p = cIn p := by
    change (if rad p ≤ 1/2 then cIn p else cOut p) = _
    rw [ite_eq_left hp]
  have hCOut (p : outerCollarAnnulus) (hp : 1/2 ≤ rad p) : c p = cOut p := by
    rcases hp.eq_or_lt with he | he
    · rw [hCIn p he.ge,hAtSeam p he.symm]
    · change (if rad p ≤ 1/2 then cIn p else cOut p) = _
      rw [ite_eq_right (not_le_of_gt he)]
  have hOutInj : Function.Injective cOut := by
    intro p q h
    have he := C₀.isEmbedding.injective h
    have hu := congrArg (fun p : outerCollarAnnulus => p.1.1.1) he
    have hr : rad p = rad q := congrArg norm hu
    have hv := congrArg (fun p : outerCollarAnnulus => p.1.2.1) he
    change swarmGuardNormalScale R (rad p) • p.1.2.1 = swarmGuardNormalScale R (rad q) • q.1.2.1 at hv
    rw [hr] at hv
    apply Subtype.ext
    exact Prod.ext (Subtype.ext hu)
      (Subtype.ext (smul_right_injective Euc2 (swarmGuardNormalScale_bounds hR hR1 _).1.ne' hv))
  have hInInj : InjOn cIn {p | rad p ≤ 1/2} := by
    intro p hp q hq he
    have h := S.injOn_base (hInSrc p hp) (hInSrc q hq) he
    have h1 := congrArg (Prod.fst ∘ euc4ToEuc2Prod) h
    have h2 := congrArg (Prod.snd ∘ euc4ToEuc2Prod) h
    simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hn := congrArg norm h1
    rw [huInNorm p hp,huInNorm q hq] at hn
    have hr := (swarmGuardRadius_strictMono ht).injective hn
    change (swarmGuardRadius t (rad p) / rad p) • p.1.1.1 =
      (swarmGuardRadius t (rad q) / rad q) • q.1.1.1 at h1
    rw [hr] at h1
    have hp' := swarmGuardRadius_bounds ht ht1 q.2 hq
    have huv := smul_right_injective Euc2 (div_ne_zero (by linarith [hp'.1]) (hradpos q).ne') h1
    have hv := smul_right_injective Euc2 (by positivity : (2*R:ℝ) ≠ 0) h2
    exact Subtype.ext (Prod.ext (Subtype.ext huv) (Subtype.ext hv))
  have hcInj : Function.Injective c := by
    intro p q he
    by_cases hp : 1/2 ≤ rad p
    · by_cases hq : 1/2 ≤ rad q
      · exact hOutInj ((hCOut p hp).symm.trans (he.trans (hCOut q hq)))
      · have hq' := lt_of_not_ge hq
        rw [hCOut p hp,hCIn q hq'.le] at he
        exact (disjoint_left.mp hClear ⟨hInBody q hq'.le,hInNotB q hq'⟩
          ⟨outCoord p,hp,he⟩).elim
    · have hp' := lt_of_not_ge hp
      by_cases hq : 1/2 ≤ rad q
      · rw [hCIn p hp'.le,hCOut q hq] at he
        exact (disjoint_left.mp hClear ⟨hInBody p hp'.le,hInNotB p hp'⟩
          ⟨outCoord q,hq,he.symm⟩).elim
      · have hq' := lt_of_not_ge hq
        have he' : cIn p = cIn q := by rwa [hCIn p hp'.le,hCIn q hq'.le] at he
        exact hInInj hp'.le hq'.le he'
  have hcA : range c ⊆ A := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : rad p ≤ 1/2
    · rw [hCIn p hp]; exact hSA (hInBody p hp)
    · exact hCA ⟨outCoord p, (hCOut p (le_of_lt (lt_of_not_ge hp))).symm⟩
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1/4:ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hEmb : IsEmbedding c := (hcCont.isClosedEmbedding hcInj).isEmbedding
  have hDisj := hAK.mono_left hcA
  let bb : FramedDiskBoundary M K :=
    { map := c ∘ oaiSeamPoint
      isEmbedding := hEmb.comp oaiSeamPoint_embedding
      disjoint_obstacle := hDisj.mono_left (range_comp_subset_range _ _) }
  let U : Set Euc4 := euc4ToEuc2Prod ⁻¹' {p : Euc2 × Euc2 |
      (1/4 : ℝ) < ‖p.1‖ ∧ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))).preimage continuous_euc4ToEuc2Prod
  let qOf (z : U) : outerCollarAnnulus :=
    ⟨(⟨(euc4ToEuc2Prod z.1).1,mem_closedBall_zero_iff.mpr z.2.2.1.le⟩,
      ⟨(euc4ToEuc2Prod z.1).2,mem_closedBall_zero_iff.mpr z.2.2.2.le⟩),z.2.1.le⟩
  have hqCont : Continuous qOf := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_fst.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)).subtype_mk _
    · exact (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)).subtype_mk _
  have hqInj : Injective qOf := by
    intro z w he
    apply Subtype.ext
    have hu := congrArg (fun p : outerCollarAnnulus => p.1.1.1) he
    have hv := congrArg (fun p : outerCollarAnnulus => p.1.2.1) he
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z.1,← euc2ProdToEuc4_euc4ToEuc2Prod w.1]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu hv)
  have hcOpen : IsOpen (c '' {p : outerCollarAnnulus | (1/4:ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}) := by
    have he : range (c ∘ qOf) =
        c '' {p : outerCollarAnnulus | (1/4:ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨qOf z,z.2,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        have hm : handleToEuc4 p.1 ∈ U := by
          change euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1.1,p.1.2.1)) ∈
            {q : Euc2 × Euc2 | (1/4:ℝ) < ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ ‖q.2‖ < 1}
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact hp
        refine ⟨⟨handleToEuc4 p.1,hm⟩,congrArg c ?_⟩
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;>
          simp [qOf,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← he]
    exact isOpen_range_of_continuous_injective_manifold hU (hcCont.comp hqCont) (hcInj.comp hqInj)
  have hFar (p : outerCollarAnnulus) (hp : 3/4 ≤ rad p) : c p = C₀.collarMap p := by
    rw [hCOut p (by linarith)]
    apply congrArg C₀.collarMap
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change swarmGuardNormalScale R (rad p) • p.1.2.1 = p.1.2.1
      rw [swarmGuardNormalScale_far R _ hp,one_smul]
  let C : OuterWhitneyCollar4D bb b :=
    { hK_sub := Subset.rfl
      collarMap := c
      isEmbedding := hEmb
      isOpen_collarInt := hcOpen
      seam_eq := fun _ => rfl
      outer_eq := fun p => (hFar _ (by change (3/4:ℝ) ≤ ‖(p.1.1:Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)).trans (C₀.outer_eq p)
      disjoint_K := hDisj }
  refine ⟨bb,C,hcA,?_,hFar,?_,?_⟩
  · intro p hp hq
    change c p = _
    rw [hCIn p hq]
    have hu : uIn p = (2:ℝ) • p.1.1.1 := by
      dsimp only [uIn]
      rw [swarmGuardRadius_near t _ ht hp,mul_div_cancel_right₀ _ (hradpos p).ne']
    rw [show cIn p = S.baseMap (euc2ProdToEuc4 (uIn p,vIn p)) from rfl,hu]
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨outCoord p,hp,(hCOut p hp).symm⟩
  · intro p hp
    exact ⟨outCoord p,hp,hCOut p hp.le⟩

end Collar
#print axioms swarmGuardRadius_near
#print axioms swarmGuardRadius_strictMono
#print axioms swarmGuardRadius_cont
#print axioms swarmGuardRadius_bounds
#print axioms swarmGuardNormalScale_bounds
#print axioms swarmGuardNormalScale_cont
#print axioms swarmGuardNormalScale_seam
#print axioms swarmGuardNormalScale_far
#print axioms swarm_exists_fullGuard_fixedCollar
end Poincare4DModern.Core
