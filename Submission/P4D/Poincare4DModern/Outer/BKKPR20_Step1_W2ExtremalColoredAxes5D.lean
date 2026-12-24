import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColorShift5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalPairTransits5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual opposite incoming Morse rays after a downward height shift, and
compact backwards trapping with a marked minimum color. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

section Colors

/-- On each punctured exact core arm the original clopen color is constant. -/
theorem w2_core_color_positive_negative
    {X : Type*} [TopologicalSpace X] (K : Set X) (F : X → ℝ) {v ε : ℝ}
    (hε : 0 < ε) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C) :
    let A := {x | x ∈ K ∧ F x < v}
    ∃ (hpos : e ⟨r,⟨by linarith,hr1⟩⟩ ∈ A)
      (hneg : e ⟨-r,⟨by linarith,by linarith⟩⟩ ∈ A),
      (⟨e ⟨r,⟨by linarith,hr1⟩⟩,hpos⟩ : A) ∈ C ∧
      (⟨e ⟨-r,⟨by linarith,by linarith⟩⟩,hneg⟩ : A) ∉ C := by
  intro A
  let tp : Set.Icc (-1 : ℝ) 1 := ⟨r,⟨by linarith,hr1⟩⟩
  let tn : Set.Icc (-1 : ℝ) 1 := ⟨-r,⟨by linarith,by linarith⟩⟩
  have hpA : e tp ∈ A := ⟨(hheight tp).1,by rw [(hheight tp).2]; exact sub_lt_self _ (mul_pos hε (sq_pos_of_pos hr))⟩
  have hnA : e tn ∈ A := ⟨(hheight tn).1,by rw [(hheight tn).2]; exact sub_lt_self _ (mul_pos hε (sq_pos_of_ne_zero (neg_ne_zero.mpr hr.ne')))⟩
  refine ⟨hpA,hnA,?_,?_⟩
  · let ap : Set.Icc r (1 : ℝ) → A := fun t =>
      let z : Set.Icc (-1 : ℝ) 1 := ⟨t.1,⟨by linarith [t.2.1],t.2.2⟩⟩
      ⟨e z,(hheight z).1,by
        rw [(hheight z).2]
        have htp : 0 < t.1 := hr.trans_le t.2.1
        exact sub_lt_self _ (mul_pos hε (sq_pos_of_pos htp))⟩
    have hap : Continuous ap := (he.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    letI : PreconnectedSpace (Set.Icc r (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Icc
    exact (w2_clopen_color_iff_along_preconnected C hC ap hap
      ⟨r,⟨le_rfl,hr1⟩⟩ ⟨1,⟨hr1,le_rfl⟩⟩).mpr hp
  · let an : Set.Icc (-1 : ℝ) (-r) → A := fun t =>
      let z : Set.Icc (-1 : ℝ) 1 := ⟨t.1,⟨t.2.1,by linarith [t.2.2]⟩⟩
      ⟨e z,(hheight z).1,by
        rw [(hheight z).2]
        have htn : t.1 < 0 := by linarith [t.2.2]
        exact sub_lt_self _ (mul_pos hε (sq_pos_of_ne_zero htn.ne))⟩
    have han : Continuous an := (he.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    letI : PreconnectedSpace (Set.Icc (-1 : ℝ) (-r)) := Subtype.preconnectedSpace isPreconnected_Icc
    exact fun h => hn ((w2_clopen_color_iff_along_preconnected C hC an han
      ⟨-r,⟨by linarith,le_rfl⟩⟩ ⟨-1,⟨le_rfl,by linarith⟩⟩).mp h)

/-- The *actual* stable axes of any exact new index-one chart have opposite
colors if the old embedded core had opposite endpoints. This also records
that the new clopen color is the restriction of the old one. -/
theorem w2_shifted_core_exact_axes_opposite
    {X : Type*} [TopologicalSpace X] (K : Set X) (F G : X → ℝ) {v c ε : ℝ}
    (hε : 0 < ε)
    (hsub : {x | x ∈ K ∧ G x < c} ⊆ {x | x ∈ K ∧ F x < v})
    (q : X) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hcenter : e ⟨0,by norm_num⟩ = q)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (hgerm : ∀ᶠ x in 𝓝 q, G x = F x + (c-v))
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C)
    (φ : OpenPartialHomeomorph X Euc5) {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hq : φ.symm 0 = q)
    (hKφ : ∀ y ∈ Metric.closedBall (0 : Euc5) R, φ.symm y ∈ K)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, G (φ.symm y) = c + morseQuad 1 5 y) :
    let A := {x | x ∈ K ∧ F x < v}
    let B := {x | x ∈ K ∧ G x < c}
    let xp := φ.symm (EuclideanSpace.single (0 : Fin 5) s)
    let xn := φ.symm (EuclideanSpace.single (0 : Fin 5) (-s))
    ∃ (E : Set B) (hxp : xp ∈ B) (hxn : xn ∈ B),
      IsClopen E ∧ W2ColorExtends C E ∧
      (((⟨xp,hxp⟩ : B) ∈ E ∧ (⟨xn,hxn⟩ : B) ∉ E) ∨
        ((⟨xn,hxn⟩ : B) ∈ E ∧ (⟨xp,hxp⟩ : B) ∉ E)) := by
  intro A B xp xn
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) R
  have hR := hs.trans hsR
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have h0t := hcb (Metric.mem_closedBall_self hR.le)
  have hqV : q ∈ V := ⟨hq ▸ φ.map_target h0t,by
    rw [Set.mem_preimage,←hq,φ.right_inv h0t]
    exact Metric.mem_ball_self hR⟩
  let t0 : Set.Icc (-1 : ℝ) 1 := ⟨0,by norm_num⟩
  have hnear : ∀ᶠ t in 𝓝 t0, e t ∈ V := by
    apply (he.continuousAt (x := t0)).eventually
    exact hV.mem_nhds (hcenter.symm ▸ hqV)
  obtain ⟨δ,hδ,hδV⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨_,r,hr,hrδ,hr1,_,hpB,hnB,_,_⟩ :=
    w2_lower_shift_keeps_opposite_core_arms K F G hε hsub q e he hcenter hheight hgerm C hC hp hn δ hδ
  let tp : Set.Icc (-1 : ℝ) 1 := ⟨r,⟨by linarith,hr1⟩⟩
  let tn : Set.Icc (-1 : ℝ) 1 := ⟨-r,⟨by linarith,by linarith⟩⟩
  have hpV : e tp ∈ V := hδV (y := tp) (by change dist r 0 < δ; rw [Real.dist_eq,sub_zero,abs_of_pos hr]; exact hrδ)
  have hnV : e tn ∈ V := hδV (y := tn) (by change dist (-r) 0 < δ; rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hr]; exact hrδ)
  obtain ⟨hpA,hnA,hpC,hnC⟩ := w2_core_color_positive_negative K F hε e he hheight C hC r hr hr1 hp hn
  let f : B → A := fun z => ⟨z.1,hsub z.2⟩
  let E : Set B := f ⁻¹' C
  have hE : IsClopen E := hC.preimage (continuous_subtype_val.subtype_mk _)
  have hExt : W2ColorExtends C E := fun _ _ _ => Iff.rfl
  have hpE : (⟨e tp,hpB⟩ : B) ∈ E := hpC
  have hnE : (⟨e tn,hnB⟩ : B) ∉ E := hnC
  let Q := {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}
  have hQcb : ∀ y ∈ Q, y ∈ Metric.closedBall (0 : Euc5) R := fun _ hy =>
    Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr hy.1)
  have hQ_B : ∀ y ∈ Q, φ.symm y ∈ B := by
    intro y hy
    exact ⟨hKφ y (hQcb y hy),by rw [hquad y (hQcb y hy)]; linarith [hy.2]⟩
  let g : Q → B := fun y => ⟨φ.symm y.1,hQ_B y.1 y.2⟩
  have hg : Continuous g := (φ.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun y => hcb (hQcb y.1 y.2))).subtype_mk _
  let L := g ⁻¹' E
  have hL : IsClopen L := hE.preimage hg
  have htoQ (t : Set.Icc (-1 : ℝ) 1) (htV : e t ∈ V) (htB : e t ∈ B) : φ (e t) ∈ Q := by
    have hnrm := mem_ball_zero_iff.mp htV.2
    refine ⟨hnrm,?_⟩
    have hh := hquad (φ (e t)) (Metric.ball_subset_closedBall htV.2)
    rw [φ.left_inv htV.1] at hh
    linarith [htB.2]
  let zp : Q := ⟨φ (e tp),htoQ tp hpV hpB⟩
  let zn : Q := ⟨φ (e tn),htoQ tn hnV hnB⟩
  have hgp : g zp = ⟨e tp,hpB⟩ := Subtype.ext (φ.left_inv hpV.1)
  have hgn : g zn = ⟨e tn,hnB⟩ := Subtype.ext (φ.left_inv hnV.1)
  have hzpL : zp ∈ L := by change g zp ∈ E; rw [hgp]; exact hpE
  have hznL : zn ∉ L := by change g zn ∉ E; rw [hgn]; exact hnE
  obtain ⟨bp,hbp,hbpQ,_,hbpL⟩ := w2_morse_one_color_along_axis hs hsR L hL zp
  obtain ⟨bn,hbn,hbnQ,_,hbnL⟩ := w2_morse_one_color_along_axis hs hsR L hL zn
  have hbpp : (⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ : Q) ∈ L := hbpL.mp hzpL
  have hbnn : (⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ : Q) ∉ L := fun h => hznL (hbnL.mpr h)
  have hbneq : bp ≠ bn := by
    intro h
    exact hbnn (show (⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ : Q) ∈ L from
      (Subtype.ext (show insertCoord (0 : Fin 5) (0,bp) = insertCoord (0 : Fin 5) (0,bn) by rw [h]) : (⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ : Q) = ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩) ▸ hbpp)
  have haxis (b : ℝ) (hb : b = s ∨ b = -s) : insertCoord (0 : Fin 5) (0,b) ∈ Q := by
    have habs : |b| = s := by rcases hb with h|h <;> rw [h] <;> simp [abs_of_pos hs]
    refine ⟨?_,?_⟩
    · have hh := norm_insertCoord_le (0 : Fin 5) (0 : Euc 4) b
      simp [habs] at hh
      exact hh.trans_lt hsR
    · rw [w2_morseQuad_one_eq_drop,dropCoord_insertCoord,norm_zero,insertCoord_apply_same]
      rcases hb with h|h <;> rw [h] <;> nlinarith [sq_pos_of_pos hs]
  have hxP : xp ∈ B := by
    dsimp [xp]; rw [w2_single_eq_insertCoord_5d]; exact hQ_B _ (haxis s (Or.inl rfl))
  have hxN : xn ∈ B := by
    dsimp [xn]; rw [w2_single_eq_insertCoord_5d]; exact hQ_B _ (haxis (-s) (Or.inr rfl))
  refine ⟨E,hxP,hxN,hE,hExt,?_⟩
  rcases hbp with hp'|hp' <;> rcases hbn with hn'|hn'
  · exact (hbneq (hp'.trans hn'.symm)).elim
  · left
    constructor
    · change g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ ∈ E at hbpp
      have h : g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ = (⟨xp,hxP⟩ : B) := Subtype.ext (show (g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩).1 = xp by
        simp [g,xp,hp',w2_single_eq_insertCoord_5d])
      rw [h] at hbpp; exact hbpp
    · change g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ ∉ E at hbnn
      have h : g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ = (⟨xn,hxN⟩ : B) := Subtype.ext (show (g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩).1 = xn by
        simp [g,xn,hn',w2_single_eq_insertCoord_5d])
      rw [h] at hbnn; exact hbnn
  · right
    constructor
    · change g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ ∈ E at hbpp
      have h : g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩ = (⟨xn,hxN⟩ : B) := Subtype.ext (show (g ⟨insertCoord (0 : Fin 5) (0,bp),hbpQ⟩).1 = xn by
        simp [g,xn,hp',w2_single_eq_insertCoord_5d])
      rw [h] at hbpp; exact hbpp
    · change g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ ∉ E at hbnn
      have h : g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩ = (⟨xp,hxP⟩ : B) := Subtype.ext (show (g ⟨insertCoord (0 : Fin 5) (0,bn),hbnQ⟩).1 = xp by
        simp [g,xp,hn',w2_single_eq_insertCoord_5d])
      rw [h] at hbnn; exact hbnn
  · exact (hbneq (hp'.trans hn'.symm)).elim

end Colors

#print axioms w2_core_color_positive_negative
#print axioms w2_shifted_core_exact_axes_opposite

end Poincare4DModern.Outer
