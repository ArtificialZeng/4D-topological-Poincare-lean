import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIThinAnnularCoordinates4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Construct the arbitrarily thin annular adapter family from a single
product collar crossing an inward parallel seam. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology Metric
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- The standard seam at radius 1/2. -/
def oaiSeamPoint (p : attachingRegion) : outerCollarAnnulus :=
  ⟨(⟨(1/2 : ℝ) • p.1.1.1, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
      mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩,p.1.2), by
    change (1/4 : ℝ) ≤ ‖(1/2 : ℝ) • p.1.1.1‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mem_sphere_zero_iff_norm.mp p.2]
    norm_num⟩

lemma oaiSeamPoint_norm (p : attachingRegion) :
    ‖((oaiSeamPoint p).1.1 : Euc2)‖ = 1/2 := by
  change ‖(1/2 : ℝ) • p.1.1.1‖ = 1/2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mem_sphere_zero_iff_norm.mp p.2]
  norm_num

lemma oaiSeamPoint_embedding : IsEmbedding oaiSeamPoint := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hu : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      exact hu.const_smul (1/2 : ℝ)
    · exact continuous_snd.comp continuous_subtype_val
  · intro p q he
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have he' := congrArg (fun w : outerCollarAnnulus => w.1.1.1) he
      exact smul_right_injective Euc2 (by norm_num : (1/2 : ℝ) ≠ 0) he'
    · exact congrArg (fun w : outerCollarAnnulus => w.1.2) he

/-- One fixed thick collar, in a specified common product parametrization
near its inward seam. There is no family of variable-radius collars in
this input. The far outward part contains the specified old inner collar. -/
structure OAIWhitneyFixedCollar {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M)
    (C : OAIInwardTowerChart M) where
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  collar_sub : range collar.collarMap ⊆ A
  clear : Disjoint (collar.collarMap '' outerCollarOuterHalf) C.inwardImage
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1/2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
    ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    ∃ h : C.tower.attachingBoundary.chart
      ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
      collar.collarMap p = C.lift ⟨_,h⟩
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}

/-- Construct all annular adapters by compressing the inner radial half
and thinning normal fibers, with the original outer framing fixed. -/
theorem OAIWhitneyFixedCollar.exists_adapter
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} {C : OAIInwardTowerChart M}
    (F : OAIWhitneyFixedCollar b A oldInner C) {ρ : ℝ}
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2) (hρR : ρ ≤ F.R) (hρt : ρ ≤ 1 - 2*F.t₀) :
    Nonempty (OAIWhitneyAnnularAdapter b A oldInner C ρ) := by
  let H := oaiCollarCompress ρ F.R hρ hρhalf F.R_pos hρR
  let c := F.collar.collarMap ∘ H
  have hc_emb : IsEmbedding c := F.collar.isEmbedding.comp
    (oaiCollarCompress_embedding hρ hρhalf F.R_pos hρR)
  have hc_sub : range c ⊆ A := (range_comp_subset_range H F.collar.collarMap).trans F.collar_sub
  have hc_open : IsOpen (c '' oaiCollarInterior) := by
    rw [image_comp]
    let S := H '' oaiCollarInterior
    have hS := oaiCollarCompress_image_interior_open hρ hρhalf F.R_pos hρR
    have hSsub := oaiCollarCompress_interior_subset hρ hρhalf F.R_pos hρR
    obtain ⟨O,hOo,hpre⟩ := F.collar.isEmbedding.isInducing.isOpen_iff.mp hS
    have hpre' : F.collar.collarMap ⁻¹' O = S := hpre
    have heq : F.collar.collarMap '' S = O ∩ (F.collar.collarMap '' oaiCollarInterior) := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        refine ⟨?_,⟨p,hSsub hp,rfl⟩⟩
        have hh : p ∈ F.collar.collarMap ⁻¹' O := hpre'.symm ▸ hp
        exact hh
      · rintro ⟨hy,⟨p,hp,rfl⟩⟩
        have hh : p ∈ F.collar.collarMap ⁻¹' O := hy
        exact ⟨p,hpre' ▸ hh,rfl⟩
    change IsOpen (F.collar.collarMap '' S)
    rw [heq]
    exact hOo.inter F.collar.isOpen_collarInt
  let bn : FramedDiskBoundary M K :=
    { map := c ∘ oaiSeamPoint
      isEmbedding := hc_emb.comp oaiSeamPoint_embedding
      disjoint_obstacle := F.collar.disjoint_K.mono_left
        (by intro x hx; rcases hx with ⟨p,rfl⟩; exact ⟨H (oaiSeamPoint p),rfl⟩) }
  let cn : OuterWhitneyCollar4D bn b :=
    { hK_sub := Subset.rfl
      collarMap := c
      isEmbedding := hc_emb
      isOpen_collarInt := hc_open
      seam_eq := fun p => rfl
      outer_eq := fun p => by
        have hp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        let q : outerCollarAnnulus := ⟨p.1, by change (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [hp]; norm_num⟩
        change F.collar.collarMap (H q) = b.map p
        have hq : (3/4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ := by change (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [hp]; norm_num
        have hfix : H q = q := oaiCollarCompress_fixed_far hρ hρhalf F.R_pos hρR q hq
        rw [hfix]
        exact F.collar.outer_eq p
      disjoint_K := F.collar.disjoint_K.mono_left (range_comp_subset_range _ _) }
  have hClear : Disjoint (cn.collarMap '' outerCollarOuterHalf) C.inwardImage := by
    apply F.clear.mono_left
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨H p,oaiCollarCompress_outer hρ hρhalf F.R_pos hρR hp,rfl⟩
  -- Coordinate agreement for the whole compressed inner half.
  have hlow (p : outerCollarAnnulus) : F.t₀ ≤ ‖((H p).1.1 : Euc2)‖ := by
    rw [oaiCollarCompress_norm]
    have hh := (oaiCollarRadius_strictMono hρ).monotone
      (show (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from p.2)
    rw [oaiCollarRadius_quarter] at hh
    linarith
  have hhi (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc2)‖ ≤ 1/2) :
      ‖((H p).1.1 : Euc2)‖ ≤ 1/2 := by
    rw [oaiCollarCompress_norm, ← oaiCollarRadius_half ρ]
    exact (oaiCollarRadius_strictMono hρ).monotone hp
  have hnormal (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc2)‖ ≤ 1/2) :
      F.R • oaiEuc2Iso (H p).1.2.1 = ρ • oaiEuc2Iso p.1.2.1 := by
    change F.R • oaiEuc2Iso (oaiCollarNormal ρ F.R ‖(p.1.1 : Euc2)‖ • p.1.2.1) =
      ρ • oaiEuc2Iso p.1.2.1
    rw [oaiCollarNormal_leHalf hp, map_smul,smul_smul]
    have heq : F.R * (ρ/F.R) = ρ := by field_simp [F.R_pos.ne']
    rw [heq]
  refine ⟨{ narrowBoundary := bn
            collar := cn
            collar_sub := hc_sub
            clear := hClear
            boundary_eq := ?_
            inner_eq := ?_
            old_inner_sub := ?_ }⟩
  · intro p
    let q := oaiSeamPoint p
    have hq : ‖(q.1.1 : Euc2)‖ = 1/2 := oaiSeamPoint_norm p
    obtain ⟨hw,he⟩ := F.product_eq (H q) (hlow q) (hhi q hq.le)
    have hn := hnormal q hq.le
    have hu : (2 : ℝ) • oaiEuc2Iso (H q).1.1.1 = oaiEuc2Iso p.1.1.1 := by
      change (2 : ℝ) • oaiEuc2Iso
        ((oaiCollarRadius ρ ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • q.1.1.1) = _
      rw [hq,oaiCollarRadius_half,div_self (by norm_num : (1/2 : ℝ) ≠ 0),one_smul]
      change (2 : ℝ) • oaiEuc2Iso ((1/2 : ℝ) • p.1.1.1) = _
      rw [map_smul,smul_smul]
      norm_num
    have hpair : ((2 : ℝ) • oaiEuc2Iso (H q).1.1.1, F.R • oaiEuc2Iso (H q).1.2.1) =
        oaiThinParam ρ p.1 := Prod.ext hu hn
    refine ⟨hpair ▸ hw,?_⟩
    change F.collar.collarMap (H q) = _
    rw [he]
    exact congrArg C.lift (Subtype.ext (congrArg C.tower.attachingBoundary.chart hpair))
  · rintro y ⟨p,hp,rfl⟩
    have hp' : (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1/2 ∧ ‖(p.1.2 : Euc2)‖ < 1 := hp
    have hlt : ‖((H p).1.1 : Euc2)‖ < 1/2 := by
      rw [oaiCollarCompress_norm,← oaiCollarRadius_half ρ]
      exact oaiCollarRadius_strictMono hρ hp'.2.1
    let q : StandardHandle := (⟨(2 : ℝ) • (H p).1.1.1, by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      linarith⟩,p.1.2)
    have hqu : ‖(q.1 : Euc2)‖ = 2 * ‖((H p).1.1 : Euc2)‖ := by
      change ‖(2 : ℝ) • (H p).1.1.1‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have hqlo : 1-ρ ≤ ‖(q.1 : Euc2)‖ := by
      rw [hqu,oaiCollarCompress_norm]
      have hh := (oaiCollarRadius_strictMono hρ).monotone
        (show (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from p.2)
      rw [oaiCollarRadius_quarter] at hh
      linarith
    obtain ⟨hw,he⟩ := F.product_eq (H p) (hlow p) hlt.le
    have hn := hnormal p hp'.2.1.le
    have hu : (2 : ℝ) • oaiEuc2Iso (H p).1.1.1 = oaiEuc2Iso q.1.1 := by
      change _ = oaiEuc2Iso ((2 : ℝ) • (H p).1.1.1)
      rw [map_smul]
    have hpair : ((2 : ℝ) • oaiEuc2Iso (H p).1.1.1, F.R • oaiEuc2Iso (H p).1.2.1) =
        oaiThinParam ρ q := Prod.ext hu hn
    refine ⟨q,⟨mem_ball_zero_iff.mpr (by rw [hqu]; linarith),mem_ball_zero_iff.mpr hp'.2.2⟩,
      hqlo,hpair ▸ hw,?_⟩
    change F.collar.collarMap (H p) = _
    rw [he]
    exact congrArg C.lift (Subtype.ext (congrArg C.tower.attachingBoundary.chart hpair))
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := F.old_inner_far hy
    refine ⟨p,⟨by linarith [hp.1],hp.2.1,hp.2.2⟩,?_⟩
    change F.collar.collarMap (H p) = F.collar.collarMap p
    have he : H p = p := oaiCollarCompress_fixed_far hρ hρhalf F.R_pos hρR p hp.1
    rw [he]

/-- A fixed product collar and a tower chart suffice for the former
arbitrary-radius adapter family. -/
def OAIWhitneyFixedCollar.toTowerModel
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} {C : OAIInwardTowerChart M}
    (F : OAIWhitneyFixedCollar b A oldInner C) (hC : C.V ⊆ A) :
    OAIWhitneyTowerModel b A oldInner where
  C := C
  chart_sub := hC
  radius := min F.R (min (1/2) (1 - 2*F.t₀))
  radius_pos := lt_min F.R_pos (lt_min (by norm_num) (by linarith [F.t₀_lt]))
  adapters := fun ρ hρ hle _ => F.exists_adapter hρ
    (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hle.trans (min_le_left _ _))
    (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.OAIWhitneyFixedCollar.exists_adapter
#print axioms Poincare4DModern.Core.OAIWhitneyFixedCollar.toTowerModel
