import PCA2ConeBasePort10

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

/-- Every local-side cone value is separated from every strict outside value, without a box condition. -/
theorem cone_ne_strict_outside {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q r : ℂ × ℂ)
    (hq : ParentCond T q) (hr : ParentCond T r)
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k r)
    (hs : ConeCond T j q) (ht : r.1.re ∈ Ioo (1/2 : ℝ) 1) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N r := by
  obtain ⟨hm,hG⟩ := pieceMap_cone_formula T.coordinates N j q hq (parent_noncore_depth T.coordinates q hq hc) hs.1 hs.2
  obtain ⟨o,ho,hG'⟩ := pieceMap_outside_formula T.coordinates N r hr (parent_noncore_depth T.coordinates r hr hc') ht.1.le ht.2.le
  let y := jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q
  let p : cReg (k,j) := ⟨jDisk (sign k) (FiniteKinkPorts.center (k,j)) y,hm⟩
  have hOK := cone_angles_produced T j q hq hs.1 hs.2
  have hB : 0 < y.1.re := (by norm_num [normalRadius] : (0 : ℝ) < normalRadius).trans hOK.1
  have hd : dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) ≤ portRadius := by
    have he : dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) = y.1.re := by
      simp [p,jDisk,dist_eq_norm,norm_smul,Real.norm_eq_abs,norm_expI,abs_of_pos hB]
    rw [he]
    exact (cone_base_port T j q hq hs).1
  have htime : 2-2*r.1.re ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hu : |r.2.re| < BoundaryPeriodicFamily.outsideWidth :=
    (Complex.abs_re_le_norm _).trans_lt (hr.1.2.1.trans_le T.coordinates.outside_width)
  have hu16 : |r.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hr.1.2.1.le.trans T.coordinates.small)
  have hfree : portRadius < dist (parentCoord sign k r).1 (FiniteKinkPorts.center (k,j)) :=
    (parent_base_free k htime hu hu16).2.2 (k,j)
  intro heq
  have he : cdisk sign (k,j) p = FiniteKinkPlumbing.outsideInclusion sign o := hG.symm.trans (heq.trans hG')
  by_cases hport : portRadius ≤ dist (p : Ambient).1 (FiniteKinkPorts.center (k,j))
  · rw [cdisk_out sign (k,j) p hport] at he
    have hs' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    have hb := congrArg (fun v : FiniteKinkPorts.Outside n => (v.1 : ℂ)) hs'
    have hco := congrArg Prod.fst ho
    change (o.1 : ℂ) = (parentCoord sign k r).1 at hco
    change (p : Ambient).1 = (o.1 : ℂ) at hb
    have hdist : dist (p : Ambient).1 (FiniteKinkPorts.center (k,j)) =
        dist (parentCoord sign k r).1 (FiniteKinkPorts.center (k,j)) := by rw [hb,hco]
    rw [hdist] at hd
    exact (not_lt.mpr hd) hfree
  · exact cdisk_in_ne_lower sign (k,j) p (lt_of_not_ge hport) o he

theorem coneFarOutsideCase_holds {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : ConeFarOutsideCase T N := by
  intro j q r hq hr hc hc' hs ht _
  exact cone_ne_strict_outside T N j q r hq hr hc hc' hs ht

end Poincare4D.ParentCollarLead.PCA2
