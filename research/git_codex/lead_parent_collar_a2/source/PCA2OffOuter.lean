import PCA2SmallChoice
import SeamQuotient

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)

/-- No point of any local patch is the block's own corrected outer mark. -/
theorem local_ne_correctedMark {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalSelfPlumbing.LocalPatch (sign k)) (a : FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPlumbing.localInclusion sign k p ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  intro h
  exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign)
    ⟨FiniteCorrectedOuterMark.markingTwist sign a, rfl⟩ ⟨⟨k,p⟩, h⟩

theorem outside_ne_correctedMark {n : ℕ} (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (ho : ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius n) (a : FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  intro h
  change FiniteKinkPlumbing.outsideInclusion sign o = FiniteKinkPlumbing.outsideInclusion sign
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a)) at h
  have he := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
  have hn := congrArg (fun x : FiniteKinkPorts.Outside n => ‖(x.1 : ℂ)‖) he
  have hr : ‖((FiniteCorrectedOuterMark.markingTwist sign a).1 : ℂ)‖ = FiniteKinkPorts.outerRadius n :=
    mem_sphere_zero_iff_norm.mp (FiniteCorrectedOuterMark.markingTwist sign a).1.2
  exact ho.ne (hn.trans hr)

theorem cdisk_ne_correctedMark {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (p : cReg (k,j)) (a : FiniteKinkPorts.OuterTorus n) :
    cdisk sign (k,j) p ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  by_cases hp : portRadius ≤ dist (p : GlobalSelfPlumbing.Ambient).1 (FiniteKinkPorts.center (k,j))
  · rw [cdisk_out sign (k,j) p hp]
    exact outside_ne_correctedMark sign _ (cReg_norm_lt p.2.2.1) a
  · rw [cdisk_le sign (k,j) p (not_le.mp hp).le]
    exact local_ne_correctedMark sign k _ a

/-- This separation law needs only the actual coordinate membership already built into the map. -/
theorem rawPoint_off_outer {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (a : FiniteKinkPorts.OuterTorus n) :
    rawPoint C N q hq ht ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  unfold rawPoint
  split_ifs with hcore hleft hlocal hright
  · exact explicitAttachMap_ne_correctedMark sign (fun _ => N) k _ a
  · exact cdisk_ne_correctedMark sign k false _ a
  · exact local_ne_correctedMark sign k _ a
  · exact cdisk_ne_correctedMark sign k true _ a
  · apply outside_ne_correctedMark sign _ _ a
    have he := congrArg (fun p : ℂ × ℂ => p.1) (Classical.choose_spec
      (outside_mem sign k q (show q.1.re ∈ Icc (1/2 : ℝ) 1 from ⟨by linarith, ht.2.le⟩)
        ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le C.outside_width))
        ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small))
        (by
          have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
          have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
          norm_num [normalRadius]
          linarith [C.small]) hq.2))
    dsimp only at he
    rw [he]
    have hτ : 2 - 2 * q.1.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
    have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small)
    have hc := gamma_mem_corridor hτ hz
    change ‖FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma _ _‖ < _
    simpa only [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft] using
      FiniteKinkGeneratorTubes.translation_norm_lt_outer k hc

theorem pieceMap_off_outer {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (a : FiniteKinkPorts.OuterTorus n) : pieceMap C N q ≠ FiniteCorrectedOuterMark.correctedMark sign a := by
  unfold pieceMap
  rw [dite_eq_left ((phaseReduce_parent q).mpr hq)]
  exact rawPoint_off_outer C N (phaseReduce q) ((phaseReduce_parent q).mpr hq) _ a

end PCA2
end Poincare4D.ParentCollarLead
