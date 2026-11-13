import PCA2SmallChoice

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)

/-- Translate a genuine block-interior law to the retained boundary. -/
theorem boundary_of_interior {n : ℕ} {sign : Fin n → Bool} (p : FiniteKinkPlumbing.Space sign)
    (t : ℝ) (ht : t ≤ 0) (hi : p ∈ blockInterior sign ↔ t < 0) :
    p ∈ FiniteKinkBoundary.boundarySet sign ↔ t = 0 := by
  have hn := not_congr hi
  simp only [blockInterior, mem_compl_iff, not_not, not_lt] at hn
  rw [hn]
  exact ⟨fun h => le_antisymm ht h, fun h => by rw [h]⟩

theorem local_point_boundary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hDn : -q.1.im ≤ normalRadius)
    (hmem : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius) :
    localPoint sign k lam q hmem ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0 := by
  let σ := (collarCoordR (sign k) lam (toCollar q)).2.1
  obtain ⟨h1, h2, _, _, hm⟩ := collarRadius_bounds hD σ
  have hr1 : 0 ≤ collarRadius1 (-q.1.im) σ := (sub_nonneg.mpr hDn).trans h1
  have hr2 : 0 ≤ collarRadius2 (-q.1.im) σ := (sub_nonneg.mpr hDn).trans h2
  have hn1 : ‖(collarRealR (sign k) lam (toCollar q)).1‖ = collarRadius1 (-q.1.im) σ := by
    simp only [collarRealR, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    exact abs_of_nonneg hr1
  have hn2 : ‖(collarRealR (sign k) lam (toCollar q)).2‖ = collarRadius2 (-q.1.im) σ := by
    simp only [collarRealR, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    exact abs_of_nonneg hr2
  apply boundary_of_interior _ _ (neg_nonneg.mp hD)
  rw [localPoint, localInclusion_interior_iff, realization_symm, hn1, hn2]
  constructor
  · intro hs
    by_contra hnot
    have hz : q.1.im = 0 := le_antisymm (neg_nonneg.mp hD) (not_lt.mp hnot)
    have hg := collarRadius_zero_ge σ
    rw [hz, neg_zero] at hs
    rcases hs with hs | hs
    · exact (not_lt.mpr hg.1) hs
    · exact (not_lt.mpr hg.2) hs
  · intro hneg
    have hpos : 0 < (-q.1.im) / 2 := div_pos (neg_pos.mpr hneg) (by norm_num)
    rcases hm with hm | hm
    · exact Or.inl (hm.trans_lt (sub_lt_self _ hpos))
    · exact Or.inr (hm.trans_lt (sub_lt_self _ hpos))

/-- The actual cone satisfies the retained boundary law, including depth zero. -/
theorem cone_point_boundary {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < T.coordinates.η)
    (h : jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) ∈ cReg (k,j)) :
    cdisk sign (k,j) ⟨_, h⟩ ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0 := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hDn : -q.1.im ≤ normalRadius := by
    have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
    have hs : T.coordinates.ε ≤ T.coordinates.η / 16 := T.small.epsilon_bound
    have hc : T.coordinates.η ≤ etaCap := T.small.eta_cap
    norm_num [etaCap, normalRadius] at *
    linarith only [hd, hs, hc]
  have hb := (cone_original_rows T.small T.small.eta_bound j q hq hlo hhi).1
  have hbase : normalRadius < (jLocalR (sign k) j T.coordinates.lam q).1.re := by
    change normalRadius < (jLocalR (sign k) j T.small.data.lam q).1.re
    rw [abs_lt] at hb
    norm_num [normalRadius, portRadius] at *
    linarith only [hb.1]
  have hnorm := cone_normal_boundary (sign k) j T.coordinates.lam T.coordinates.η q hD hDn hbase
  have hi := cdisk_interior_iff sign (k,j) ⟨_,h⟩
  have hn : ‖(jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q)).2‖ =
      |(jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.im| := by
    simp only [jDisk, norm_smul, Real.norm_eq_abs, norm_expI, mul_one]
  have he := not_congr hi
  simp only [blockInterior, mem_compl_iff, not_not, not_lt] at he
  rw [he, hn]
  exact ⟨fun hr => hnorm.mp (le_antisymm (cone_polar_bounds T.small T.small.eta_bound j q hq hlo hhi).2.2 hr),
    fun hz => (hnorm.mpr hz).ge⟩

theorem outside_point_boundary {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (o : FiniteKinkPorts.Outside n)
    (ho : ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0 := by
  have hτ : 2 - 2 * q.1.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hc := gamma_mem_corridor hτ hz
  have hb : ‖(parentCoord sign k q).1‖ < FiniteKinkPorts.outerRadius n := by
    change ‖FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma _ _‖ < _
    simpa only [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft] using
      FiniteKinkGeneratorTubes.translation_norm_lt_outer k hc
  have hD : 0 ≤ normalRadius + q.1.im := by
    have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
    have hs : T.coordinates.ε ≤ T.coordinates.η / 16 := T.small.epsilon_bound
    have he : T.coordinates.η ≤ etaCap := T.small.eta_cap
    norm_num [normalRadius, etaCap] at *
    linarith only [hd, hs, he]
  have ho1 := congrArg (fun p : ℂ × ℂ => p.1) ho
  have ho2 := congrArg (fun p : ℂ × ℂ => p.2) ho
  dsimp only at ho1 ho2
  have hn2 : ‖(o.2 : ℂ)‖ = normalRadius + q.1.im := by
    rw [ho2]
    simp only [parentCoord, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg hD]
  apply boundary_of_interior _ _ hq.2
  rw [outsideInclusion_interior_iff, ho1, hn2, and_iff_right hb]
  constructor <;> intro h <;> linarith only [h]

/-- Piecewise proof for the raw map, before periodic phase reduction. -/
theorem rawPoint_boundary {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) :
    rawPoint T.coordinates N q hq ht ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0 := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hDn : -q.1.im ≤ normalRadius := by
    have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
    have hs : T.coordinates.ε ≤ T.coordinates.η / 16 := T.small.epsilon_bound
    have hc : T.coordinates.η ≤ etaCap := T.small.eta_cap
    norm_num [normalRadius, etaCap] at *
    linarith only [hd, hs, hc]
  unfold rawPoint
  split_ifs with hcore hleft hlocal hright
  · exact ⟨fun _ => hcore.1, fun _ => CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _⟩
  · apply cone_point_boundary T false q hq
    · simpa [jSide, jTau] using ht.1
    · simpa [jSide, jTau] using hleft
  · exact local_point_boundary sign k _ q hD hDn _
  · apply cone_point_boundary T true q hq <;> simp only [jSide, jTau, ↓reduceIte, neg_one_mul] <;> linarith
  · apply outside_point_boundary T q hq ⟨by linarith, ht.2.le⟩
    exact Classical.choose_spec (outside_mem sign k q ⟨by linarith, ht.2.le⟩
      ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le T.coordinates.outside_width))
      ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small))
      (by linarith only [hDn]) hq.2)

theorem pieceMap_boundary {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε) :
    pieceMap T.coordinates N q ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0 := by
  unfold pieceMap
  rw [dite_eq_left ((phaseReduce_parent q).mpr hq)]
  exact rawPoint_boundary T N (phaseReduce q) ((phaseReduce_parent q).mpr hq) _

end PCA2
end Poincare4D.ParentCollarLead
