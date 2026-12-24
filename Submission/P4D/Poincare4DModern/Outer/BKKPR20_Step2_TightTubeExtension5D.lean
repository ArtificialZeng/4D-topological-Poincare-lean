import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Tight extension of the radius-one handle tubes

Reparametrize only the outer normal annulus of each radius-two extended tube.
The radius-one attaching tube, actual handle charts, collar and flows are not
modified. Compactness of each parameter domain gives an arbitrarily tight
radius window for the entire reparametrized extension.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

/-- Identity on the unit disk; for radius r ≥ 1 the new radius is 1+ε(r-1). -/
def tightTubeDiskFun (ε : unitInterval) (v : Euc 2) : Euc 2 :=
  ((ε : ℝ) + (1 - (ε : ℝ)) / max 1 ‖v‖) • v

lemma tightTubeDiskFun_of_le_one (ε : unitInterval) (v : Euc 2) (hv : ‖v‖ ≤ 1) :
    tightTubeDiskFun ε v = v := by
  unfold tightTubeDiskFun
  rw [max_eq_left hv, div_one, show (ε : ℝ) + (1 - (ε : ℝ)) = 1 by ring, one_smul]

lemma tightTubeDiskFun_norm (ε : unitInterval) (v : Euc 2) :
    ‖tightTubeDiskFun ε v‖ =
      if ‖v‖ ≤ 1 then ‖v‖ else 1 + (ε : ℝ) * (‖v‖ - 1) := by
  by_cases hv : ‖v‖ ≤ 1
  · rw [tightTubeDiskFun_of_le_one ε v hv, if_pos hv]
  · have hn : 0 < ‖v‖ := by linarith
    unfold tightTubeDiskFun
    rw [max_eq_right (le_of_lt (lt_of_not_ge hv)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg ε.2.1 (div_nonneg (sub_nonneg.mpr ε.2.2) hn.le)), if_neg hv]
    field_simp [hn.ne'] <;> ring

lemma tightTubeDiskFun_norm_le (ε : unitInterval) (v : Euc 2) (hv : ‖v‖ ≤ 2) :
    ‖tightTubeDiskFun ε v‖ ≤ 1 + (ε : ℝ) := by
  rw [tightTubeDiskFun_norm]
  split_ifs with h
  · linarith [ε.2.1]
  · nlinarith [mul_nonneg ε.2.1 (sub_nonneg.mpr hv)]

lemma tightTubeDiskFun_injective (ε : unitInterval) (hε : 0 < ε.1) :
    Injective (tightTubeDiskFun ε) := by
  intro x y hEq
  have hN := congrArg norm hEq
  rw [tightTubeDiskFun_norm, tightTubeDiskFun_norm] at hN
  have hn : ‖x‖ = ‖y‖ := by
    by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
    · simpa only [if_pos hx, if_pos hy] using hN
    · rw [if_pos hx, if_neg hy] at hN
      have hpos : 0 < (ε : ℝ) * (‖y‖ - 1) := mul_pos hε (sub_pos.mpr (lt_of_not_ge hy))
      linarith
    · rw [if_neg hx, if_pos hy] at hN
      have hpos : 0 < (ε : ℝ) * (‖x‖ - 1) := mul_pos hε (sub_pos.mpr (lt_of_not_ge hx))
      linarith
    · rw [if_neg hx, if_neg hy] at hN
      have hh : (ε : ℝ) * (‖x‖ - ‖y‖) = 0 := by linarith
      have := (mul_eq_zero.mp hh).resolve_left hε.ne'
      linarith
  have hpos : 0 < (ε : ℝ) + (1 - (ε : ℝ)) / max 1 ‖x‖ :=
    add_pos_of_pos_of_nonneg hε
      (div_nonneg (sub_nonneg.mpr ε.2.2) (le_trans zero_le_one (le_max_left _ _)))
  apply smul_right_injective (Euc 2) hpos.ne'
  simpa only [tightTubeDiskFun, ← hn] using hEq

/-- Tight radial map on the radius-two closed disk. -/
def tightTubeDiskMap (ε : unitInterval) (v : Metric.closedBall (0 : Euc 2) 2) :
    Metric.closedBall (0 : Euc 2) 2 :=
  ⟨tightTubeDiskFun ε v.1, mem_closedBall_zero_iff.mpr
    ((tightTubeDiskFun_norm_le ε v.1 (mem_closedBall_zero_iff.mp v.2)).trans (by linarith [ε.2.2]))⟩

lemma tightTubeDiskMap_of_le_one (ε : unitInterval)
    (v : Metric.closedBall (0 : Euc 2) 2) (hv : ‖v.1‖ ≤ 1) :
    tightTubeDiskMap ε v = v := Subtype.ext (tightTubeDiskFun_of_le_one ε v.1 hv)

lemma tightTubeDiskMap_injective (ε : unitInterval) (hε : 0 < ε.1) :
    Injective (tightTubeDiskMap ε) := fun x y h =>
  Subtype.ext (tightTubeDiskFun_injective ε hε (congrArg Subtype.val h))

lemma continuous_tightTubeDiskMap :
    Continuous (fun p : unitInterval × Metric.closedBall (0 : Euc 2) 2 =>
      tightTubeDiskMap p.1 p.2) := by
  let X := unitInterval × Metric.closedBall (0 : Euc 2) 2
  have he : Continuous (fun p : X => p.1.1) := continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun p : X => p.2.1) := continuous_subtype_val.comp continuous_snd
  have hd : Continuous (fun p : X => max (1 : ℝ) ‖p.2.1‖) :=
    continuous_const.max hv.norm
  have hf : Continuous (fun p : X => p.1.1 + (1 - p.1.1) / max 1 ‖p.2.1‖) :=
    he.add ((continuous_const.sub he).div hd
      (fun p => (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖p.2.1‖)).ne'))
  exact (hf.smul hv).subtype_mk _

section Upper

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Replace only the extension of the upper tubes outside the real attaching disk. -/
def extendTightUpperTube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1) :
    RegularUpper3Half5D W_hi M_mid M₁ κ :=
  let f : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) →
      (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :=
    fun j p => (p.1, tightTubeDiskMap (ε j) p.2)
  { H with
    hiTube := fun j p => H.hiTube j (f j p)
    continuous_hiTube := fun j => (H.continuous_hiTube j).comp
      (continuous_fst.prodMk (continuous_tightTubeDiskMap.comp (continuous_const.prodMk continuous_snd)))
    injective_hiTube := fun j x y h => by
      have hxy := H.injective_hiTube j h
      change (x.1, tightTubeDiskMap (ε j) x.2) = (y.1, tightTubeDiskMap (ε j) y.2) at hxy
      have hfst := (Prod.mk.inj hxy).1
      have hsnd := (Prod.mk.inj hxy).2
      exact Prod.ext hfst (tightTubeDiskMap_injective (ε j) (hε j) hsnd)
    disjoint_hiTube := fun j k hne => (H.disjoint_hiTube hne).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨f j p, rfl⟩)
      (by rintro _ ⟨p, rfl⟩; exact ⟨f k p, rfl⟩)
    locallyFinite_hiTube := H.locallyFinite_hiTube.subset
      (fun j => by rintro _ ⟨p, rfl⟩; exact ⟨f j p, rfl⟩)
    hiAtt_eq_hiTube := fun j q => by
      let p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
        (⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
          (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩,
         ⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1, by
          have h1 : ‖(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
          rw [mem_closedBall_zero_iff]; linarith⟩)
      have hw : ‖p.2.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
      change (H.hi.attach3 j q).1 = H.hiTube j (p.1, tightTubeDiskMap (ε j) p.2)
      rw [tightTubeDiskMap_of_le_one (ε j) p.2 hw]
      exact H.hiAtt_eq_hiTube j q }

lemma extendTightUpperTube_hi (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1) :
    (extendTightUpperTube H ε hε).hi = H.hi := rfl

lemma extendTightUpperTube_hiTube_of_le_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hq : ‖q.2.1‖ ≤ 1) :
    (extendTightUpperTube H ε hε).hiTube j q = H.hiTube j q := by
  change H.hiTube j (q.1, tightTubeDiskMap (ε j) q.2) = H.hiTube j q
  rw [tightTubeDiskMap_of_le_one (ε j) q.2 hq] <;> rfl

set_option maxHeartbeats 800000 in
/-- A compactness argument controls the full extension without a pre-existing
uniform modulus of continuity of the original infinite family of tubes. -/
theorem exists_extendTightUpperTube_radius_bound
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ) (K : ℝ)
    (hH3 : ∀ j (q : ModelH3), |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K) :
    ∃ (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1),
      ∀ j q, |rad ((extendTightUpperTube H ε hε).hi.botEmb
        ((extendTightUpperTube H ε hε).hiTube j q)) - center j| ≤ K + 1 := by
  classical
  let Q := unitSphere 3 × Metric.closedBall (0 : Euc 2) 2
  letI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  letI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  have hLocal : ∀ j : κ, ∃ e : unitInterval, 0 < e.1 ∧
      ∀ q : Q, |rad (H.hi.botEmb (H.hiTube j (q.1, tightTubeDiskMap e q.2))) - center j| ≤ K + 1 := by
    intro j
    let F : unitInterval × Q → ℝ := fun p =>
      rad (H.hi.botEmb (H.hiTube j (p.2.1, tightTubeDiskMap p.1 p.2.2)))
    have hF : Continuous F := hrad.comp (H.hi.continuous_botEmb.comp ((H.continuous_hiTube j).comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_tightTubeDiskMap.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))))
    have hinner (q : Q) (hw : ‖q.2.1‖ ≤ 1) :
        |rad (H.hi.botEmb (H.hiTube j q)) - center j| ≤ K := by
      rw [hiTube_eq_attach3_of_le_one H j q hw, H.hi.botEmb_attach3]
      exact hH3 j _
    let A : Set (unitInterval × Q) := {0} ×ˢ Set.univ
    let O : Set (unitInterval × Q) := {p | |F p - center j| < K + 1}
    have hA : IsCompact A := isCompact_singleton.prod isCompact_univ
    have hO : IsOpen O := isOpen_lt ((hF.sub continuous_const).abs) continuous_const
    have hAO : A ⊆ O := by
      rintro ⟨e, q⟩ ⟨he, -⟩
      have he0 : e = (0 : unitInterval) := he
      subst e
      have hw : ‖(tightTubeDiskMap 0 q.2).1‖ ≤ 1 := by
        have hh := tightTubeDiskFun_norm_le (0 : unitInterval) q.2.1 (mem_closedBall_zero_iff.mp q.2.2)
        simpa [tightTubeDiskMap] using hh
      change |rad (H.hi.botEmb (H.hiTube j (q.1, tightTubeDiskMap 0 q.2))) - center j| < K + 1
      have hb := hinner (q.1, tightTubeDiskMap 0 q.2) hw
      linarith
    obtain ⟨d, hd, hdsub⟩ := hA.exists_thickening_subset_open hO hAO
    let e : unitInterval := ⟨min (d / 2) (1 / 2), (lt_min (half_pos hd) (by norm_num)).le,
      (min_le_right _ _).trans (by norm_num)⟩
    have he : 0 < e.1 := lt_min (half_pos hd) (by norm_num)
    refine ⟨e, he, fun q => ?_⟩
    have hth : (e, q) ∈ Metric.thickening d A := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨(0, q), ⟨rfl, trivial⟩, ?_⟩
      rw [dist_prod_same_right, Subtype.dist_eq, Real.dist_eq]
      change |e.1 - (0 : ℝ)| < d
      rw [sub_zero, abs_of_nonneg he.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (show |F (e, q) - center j| < K + 1 from hdsub hth).le
  choose ε hε hbound using hLocal
  exact ⟨ε, hε, hbound⟩

end Upper

#print axioms tightTubeDiskFun_injective
#print axioms extendTightUpperTube
#print axioms exists_extendTightUpperTube_radius_bound

end Poincare4DModern.Outer
