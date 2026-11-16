import PCA2ReadoutOutside

/-! The exact outside equality reduction; inclusion injection alone is not parameter injection. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

/-- Equality on the outside piece recovers the complete outsideF coordinates on the extended disk. -/
theorem outside_collision_coordinates {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hd : 0 < regDepth C.lam (-q.1.im) q.2) (hd' : 0 < regDepth C.lam (-q'.1.im) q'.2)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (ht' : q'.1.re ∈ Icc (1/2 : ℝ) 1)
    (he : pieceMap C N q = pieceMap C N q') :
    parentCoord sign k q = parentCoord sign k q' ∧ outsideF (sign k) q = outsideF (sign k) q' := by
  obtain ⟨o,ho,hG⟩ := pieceMap_outside_formula C N q hq hd ht.1 ht.2
  obtain ⟨o',ho',hG'⟩ := pieceMap_outside_formula C N q' hq' hd' ht'.1 ht'.2
  have hsame := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective
    (hG.symm.trans (he.trans hG'))
  have hcoord := congrArg (fun p : FiniteKinkPorts.Outside n => ((p.1 : ℂ),(p.2 : ℂ))) hsame
  rw [ho,ho'] at hcoord
  refine ⟨hcoord,?_⟩
  have h := congrArg (outsidePolarReadout sign k) hcoord
  simpa only [outsidePolarReadout_left C q hq ht,outsidePolarReadout_left C q' hq' ht'] using h

/-- This planar strip injection is precisely what remains after the preceding coordinate readout. -/
def OutsideGammaInjective : Prop :=
  InjOn (fun p : ℝ × ℝ => BoundaryPeriodicOutside.gamma p.1 p.2)
    (Icc (0 : ℝ) 1 ×ˢ Ioo (-(1/16 : ℝ)) (1/16))

theorem outsideF_inj_of_gamma (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (ht' : q'.1.re ∈ Icc (1/2 : ℝ) 1)
    (he : outsideF (sign k) q = outsideF (sign k) q') : q = q' := by
  have hu := (Complex.abs_re_le_norm q.2).trans_lt (hq.1.2.1.trans_le C.small)
  have hu' := (Complex.abs_re_le_norm q'.2).trans_lt (hq'.1.2.1.trans_le C.small)
  have hbase := congrArg (fun p : ℝ × ℂ × ℝ => p.2.1) he
  have htu : (2-2*q.1.re,q.2.re) = (2-2*q'.1.re,q'.2.re) :=
    hγ ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,abs_lt.mp hu⟩
      ⟨⟨by linarith [ht'.2],by linarith [ht'.1]⟩,abs_lt.mp hu'⟩ hbase
  have hr := congrArg Prod.fst htu
  have huq := congrArg Prod.snd htu
  dsimp only at hr huq
  have him := congrArg (fun p : ℝ × ℂ × ℝ => p.1) he
  have hv := congrArg (fun p : ℝ × ℂ × ℝ => p.2.2) he
  simp only [outsideF] at him hv
  rw [huq,show q.1.re = q'.1.re by linarith] at hv
  simp only [BoundaryPeriodicFamily.normalAngle] at hv
  apply Prod.ext
  · apply Complex.ext <;> linarith
  · apply Complex.ext huq
    linarith only [hv]

theorem outside_piece_inj_of_gamma (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hd : 0 < regDepth C.lam (-q.1.im) q.2) (hd' : 0 < regDepth C.lam (-q'.1.im) q'.2)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (ht' : q'.1.re ∈ Icc (1/2 : ℝ) 1)
    (he : pieceMap C N q = pieceMap C N q') : q = q' :=
  outsideF_inj_of_gamma hγ C q q' hq hq' ht ht' (outside_collision_coordinates C N q q' hq hq' hd hd' ht ht' he).2

end Poincare4D.ParentCollarLead.PCA2
