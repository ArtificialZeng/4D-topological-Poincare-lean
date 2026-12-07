import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D

/-! 
The extra far-region disjointness in the wide Case-A glued-neck adapter
is obtained by shrinking the old guide box around its compact central
arc. This works for any closed forbidden set disjoint from that arc, in
particular the simultaneous high-band union constructed above.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The closed guide box used by the actual neck constructor. -/
def cdxUltra25_guideBox (L R ε : ℝ) : Set Euc4 :=
  {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε) (L + ε) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε}

theorem cdxUltra25_guideBox_mono {L R R' ε ε' : ℝ}
    (hR : R' ≤ R) (hε : ε' ≤ ε) :
    cdxUltra25_guideBox L R' ε' ⊆ cdxUltra25_guideBox L R ε := by
  intro p hp
  exact ⟨hp.1.trans hR, ⟨by linarith [hp.2.1.1],by linarith [hp.2.1.2]⟩,hp.2.2.trans hε⟩

private lemma cdxUltra25_cont_guideAxis :
    Continuous (fun t : ℝ => euc2ProdToEuc4 ((0:Euc 2),WithLp.toLp 2 ![t,0])) := by
  exact euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (by
    have heq : (fun t : ℝ => (WithLp.toLp 2 ![t,(0:ℝ)] : Euc 2)) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i =>
          match i with | ⟨0,_⟩ => t | ⟨1,_⟩ => 0) := by
      funext t; ext i; fin_cases i <;> rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const))

/-- Any open neighborhood of the compact central arc contains a positive
closed guide box smaller than arbitrary preassigned positive dimensions. -/
theorem cdxUltra25_exists_guideBox_in_open
    {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hε : 0 < ε)
    {U : Set Euc4} (hU : IsOpen U)
    (hArc : ∀ t ∈ Set.Icc (0:ℝ) L,
      euc2ProdToEuc4 ((0:Euc 2),WithLp.toLp 2 ![t,0]) ∈ U) :
    ∃ R' ε', 0 < R' ∧ R' < R ∧ 0 < ε' ∧ ε' < ε ∧
      cdxUltra25_guideBox L R' ε' ⊆ U := by
  let A : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 ((0:Euc 2),WithLp.toLp 2 ![t,0])) '' Set.Icc 0 L
  have hAc : IsCompact A := isCompact_Icc.image cdxUltra25_cont_guideAxis
  have hsub : A ⊆ U := by rintro _ ⟨t,ht,rfl⟩; exact hArc t ht
  obtain ⟨δ,hδ,hh⟩ := hAc.exists_thickening_subset_open hU hsub
  let R' := min (R/2) (δ/4)
  let ε' := min (ε/2) (δ/4)
  have hR' : 0 < R' := lt_min (half_pos hR) (by positivity)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by positivity)
  refine ⟨R',ε',hR',(min_le_left _ _).trans_lt (half_lt_self hR),hε',
    (min_le_left _ _).trans_lt (half_lt_self hε),?_⟩
  intro p hp
  let t : ℝ := max 0 (min L ((euc4ToEuc2Prod p).2 0))
  have ht : t ∈ Set.Icc (0:ℝ) L := ⟨le_max_left _ _,max_le hL (min_le_left _ _)⟩
  have ht_diff : |(euc4ToEuc2Prod p).2 0-t| ≤ ε' := by
    dsimp only [t]
    rw [abs_le]
    by_cases hlo : (euc4ToEuc2Prod p).2 0 < 0
    · rw [max_eq_left ((min_le_right _ _).trans hlo.le)]
      constructor <;> linarith [hp.2.1.1]
    · by_cases hhi : L < (euc4ToEuc2Prod p).2 0
      · rw [min_eq_left hhi.le, max_eq_right hL]
        constructor <;> linarith [hp.2.1.2]
      · push Not at hlo hhi
        rw [min_eq_right hhi,max_eq_right hlo,sub_self]
        constructor <;> linarith
  apply hh
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0,WithLp.toLp 2 ![t,0]),⟨t,ht,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have hsq : ‖p - euc2ProdToEuc4 (0,WithLp.toLp 2 ![t,0])‖^2 =
      ‖(euc4ToEuc2Prod p).1‖^2 + ((euc4ToEuc2Prod p).2 0-t)^2 + ((euc4ToEuc2Prod p).2 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,euc2ProdToEuc4,mkEuc4,euc4ToEuc2Prod,mkEuc2,PiLp.toLp_apply,
      PiLp.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,sub_zero,
      Real.norm_eq_abs,sq_abs]
  have h1 : ‖(euc4ToEuc2Prod p).1‖^2 ≤ (δ/4)^2 := by
    nlinarith only [hp.1,min_le_right (R/2) (δ/4),norm_nonneg (euc4ToEuc2Prod p).1,hδ]
  have h2 : ((euc4ToEuc2Prod p).2 0-t)^2 ≤ (δ/4)^2 := by
    rw [←sq_abs]; nlinarith only [ht_diff,min_le_right (ε/2) (δ/4),
      abs_nonneg ((euc4ToEuc2Prod p).2 0-t),hδ]
  have h3 : ((euc4ToEuc2Prod p).2 1)^2 ≤ (δ/4)^2 := by
    rw [←sq_abs]; nlinarith only [hp.2.2,min_le_right (ε/2) (δ/4),
      abs_nonneg ((euc4ToEuc2Prod p).2 1),hδ]
  nlinarith only [hsq,h1,h2,h3,norm_nonneg (p-euc2ProdToEuc4 (0,WithLp.toLp 2 ![t,0])),hδ]

/-- The entire guide box may be shrunk off any closed obstacle avoiding
its central arc, without losing previous monotone box conditions. -/
theorem cdxUltra25_exists_guideBox_disj_closed
    {M : Type} [TopologicalSpace M] {Ψ : Euc4 → M} {U : Set Euc4}
    {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hε : 0 < ε)
    (hU : IsOpen U) (hBox : cdxUltra25_guideBox L R ε ⊆ U)
    (hΨ : ContinuousOn Ψ U) {Z : Set M} (hZ : IsClosed Z)
    (hArc : ∀ t ∈ Set.Icc (0:ℝ) L,
      Ψ (euc2ProdToEuc4 ((0:Euc 2),WithLp.toLp 2 ![t,0])) ∉ Z) :
    ∃ R' ε', 0 < R' ∧ R' < R ∧ 0 < ε' ∧ ε' < ε ∧
      cdxUltra25_guideBox L R' ε' ⊆ U ∧
      Disjoint (Ψ '' cdxUltra25_guideBox L R' ε') Z := by
  let V := U ∩ Ψ ⁻¹' Zᶜ
  have hV : IsOpen V := hΨ.isOpen_inter_preimage hU hZ.isOpen_compl
  have hsub : ∀ t ∈ Set.Icc (0:ℝ) L, euc2ProdToEuc4 ((0:Euc 2),WithLp.toLp 2 ![t,0]) ∈ V := by
    intro t ht
    refine ⟨hBox ?_,hArc t ht⟩
    unfold cdxUltra25_guideBox
    simp only [mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero,
      Matrix.cons_val_zero,Matrix.cons_val_one,abs_zero]
    exact ⟨hR.le,⟨by linarith [ht.1],by linarith [ht.2]⟩,hε.le⟩
  obtain ⟨R',ε',hr0,hr,he0,he,hsub'⟩ :=
    cdxUltra25_exists_guideBox_in_open hL hR hε hV hsub
  refine ⟨R',ε',hr0,hr,he0,he,hsub'.trans inter_subset_left,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ hZp
  exact (hsub' hp).2 hZp

#print axioms cdxUltra25_guideBox_mono
#print axioms cdxUltra25_exists_guideBox_in_open
#print axioms cdxUltra25_exists_guideBox_disj_closed

end Poincare4DModern.Core
