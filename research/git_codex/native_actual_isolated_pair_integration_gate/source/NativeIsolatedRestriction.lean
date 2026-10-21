import DS183IsolatedRestrictionTarget

/-!
# DS-183: actual final native isolated restriction

This is the native port of the final restriction step of the reference
`exists_isolated_pair` (`Cancellation/Setup/Isolate.lean:2179--end`), after
`exists_moves`.  The moved quantitative function and the two indexed heights
are supplied by the exact target hypotheses; this file constructs only the
smaller-window strip `D'`, re-uses the original field and complete flow, and
transfers the same native two-arm witness.

No desired isolated pair, boundaryless assumption, basin comparison,
cancellation input, or product input is used.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Crude model norm bound in dimension 5, used only to turn the explicit
radius `R/6` into `morseNorm 5 y < R`. -/
private theorem morseNorm_five_le_six_mul_norm (y : Fin 5 → ℝ) :
    morseNorm 5 y ≤ 6 * ‖y‖ := by
  have hsq : morseNorm 5 y ^ 2 = ∑ i, y i ^ 2 := by
    unfold morseNorm
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hle : ∀ i, y i ^ 2 ≤ ‖y‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  have h1 : morseNorm 5 y ^ 2 ≤ 5 * ‖y‖ ^ 2 := by
    rw [hsq]
    calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin 5, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => hle i
      _ = 5 * ‖y‖ ^ 2 := by simp
  have h2 : morseNorm 5 y ^ 2 ≤ (6 * ‖y‖) ^ 2 := by
    have h5 : (5 : ℝ) ≤ 6 ^ 2 := by norm_num
    nlinarith [sq_nonneg ‖y‖]
  exact (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg y) (by positivity) two_ne_zero).1 h2

/-- Chart height bound from the actual Morse normal form, ported locally from
the reference `f_mem_Icc_of_morseNorm_le`. -/
private theorem chart_level_of_model_bound
    {D : GradientLikeStrip fiveModel g a b crit} {r : CappedCylinder (U:Set P)}
    {hr : r ∈ crit} {ρ : ℝ} (hρR : ρ ≤ (D.chart r hr).R) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y ≤ ρ) :
    g ((D.chart r hr).χ y) ∈ Icc (g r - ρ ^ 2 / 2) (g r + ρ ^ 2 / 2) := by
  rw [(D.chart r hr).hnorm y (hy.trans hρR), morseNormalForm_split]
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hysq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
    sq_nonneg ‖posPart (D.chart r hr).hk y‖]

/-- The exact snapshotted target, proved from the quantitative moved-pair
data.  This is the final restriction only: `D'` is built at the explicit cuts
`v₀+2G` and `v₀+10G` with the literal critical set `{p,q}`, the original
field `V`, and the original complete flow. -/
theorem nativeIsolatedRestrictionTarget_proof :
    nativeIsolatedRestrictionTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  intro D F hcrit G ε v₀ hG0 hε0 hεG hav₀ hv₀b hDchart
  intro p q hp hq hgood hgp hgq hlow hhigh hrad
  have hgood0 := hgood
  obtain ⟨hkp, hkq, i, hin, hout⟩ := hgood
  have hpq : p ≠ q := fun h => by
    subst h
    exact one_ne_zero (hkq.symm.trans hkp)
  set a' : ℝ := v₀ + 2 * G with ha'def
  set b' : ℝ := v₀ + 10 * G with hb'def
  have hpmem : p ∈ ({p, q} : Finset (CappedCylinder (U:Set P))) := by simp
  have hqmem : q ∈ ({p, q} : Finset (CappedCylinder (U:Set P))) := by simp
  have hsub : ∀ r ∈ ({p, q} : Finset (CappedCylinder (U:Set P))), r ∈ crit := by
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hp
    · rw [Finset.mem_singleton.1 hr]; exact hq
  have hcases : ∀ r (hr : r ∈ ({p, q} : Finset (CappedCylinder (U:Set P)))),
      r = p ∨ r = q := by
    intro r hr
    rcases Finset.mem_insert.1 hr with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.1 h)
  have hε2G : 2 * ε < G := by linarith
  have hε6G : 6 * ε < G := by linarith
  let R'n : ∀ r ∈ ({p, q} : Finset (CappedCylinder (U:Set P))), ℝ :=
    fun r hr => (D.chart r (hsub r hr)).R / 6
  let Rn : ∀ r ∈ ({p, q} : Finset (CappedCylinder (U:Set P))), ℝ :=
    fun r hr => (D.chart r (hsub r hr)).R / 12
  let rmn : ∀ r ∈ ({p, q} : Finset (CappedCylinder (U:Set P))), ℝ :=
    fun r hr => (D.chart r (hsub r hr)).R / 12
  have hRn : ∀ r hr, 4 * (D.chart r (hsub r hr)).r₀ < Rn r hr ∧
      Rn r hr ≤ (D.chart r (hsub r hr)).R := by
    intro r hr
    constructor
    · have h := (hrad r (hsub r hr) (hcases r hr)).1
      change 4 * (D.chart r (hsub r hr)).r₀ < (D.chart r (hsub r hr)).R / 12
      linarith
    · have hR := (D.chart r (hsub r hr)).R_pos
      change (D.chart r (hsub r hr)).R / 12 ≤ (D.chart r (hsub r hr)).R
      nlinarith
  have hR'n : ∀ r hr, Rn r hr < R'n r hr ∧
      R'n r hr ≤ (D.chart r (hsub r hr)).R' := by
    intro r hr
    constructor
    · have hR := (D.chart r (hsub r hr)).R_pos
      change (D.chart r (hsub r hr)).R / 12 < (D.chart r (hsub r hr)).R / 6
      nlinarith
    · have hR := (D.chart r (hsub r hr)).R_pos
      have hRR' := (D.chart r (hsub r hr)).hRR'.le
      change (D.chart r (hsub r hr)).R / 6 ≤ (D.chart r (hsub r hr)).R'
      nlinarith
  have hrmn : ∀ r hr, 2 * (D.chart r (hsub r hr)).r₀ < rmn r hr ∧
      rmn r hr ≤ D.rm r (hsub r hr) ∧ rmn r hr ≤ Rn r hr := by
    intro r hr
    constructor
    · have h := (hrad r (hsub r hr) (hcases r hr)).1
      change 2 * (D.chart r (hsub r hr)).r₀ < (D.chart r (hsub r hr)).R / 12
      have hr0 := (D.chart r (hsub r hr)).hr₀
      linarith
    constructor
    · have h := (hrad r (hsub r hr) (hcases r hr)).2.2
      have hR := (D.chart r (hsub r hr)).R_pos
      change (D.chart r (hsub r hr)).R / 12 ≤ D.rm r (hsub r hr)
      nlinarith
    · change (D.chart r (hsub r hr)).R / 12 ≤ (D.chart r (hsub r hr)).R / 12
      exact le_rfl
  have hinStrip : ∀ r hr, (D.chart r (hsub r hr)).χ '' Metric.ball 0 (R'n r hr) ⊆
      g ⁻¹' Ioo a' b' := by
    intro r hr y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hzR : morseNorm 5 z < (D.chart r (hsub r hr)).R := by
      have h1 := morseNorm_five_le_six_mul_norm z
      have h2 : ‖z‖ < R'n r hr := by simpa using hz
      have h3 : R'n r hr = (D.chart r (hsub r hr)).R / 6 := rfl
      rw [h3] at h2
      nlinarith
    have hlev := chart_level_of_model_bound (D := D) (r := r) (hr := hsub r hr)
      le_rfl hzR.le
    have hR2 := (hDchart r (hsub r hr)).1
    change g ((D.chart r (hsub r hr)).χ z) ∈ Ioo a' b'
    rcases hcases r hr with rfl | rfl
    · rw [hgp] at hlev
      constructor <;> dsimp [a', b'] <;> linarith [hlev.1, hlev.2, hR2]
    · rw [hgq] at hlev
      constructor <;> dsimp [a', b'] <;> linarith [hlev.1, hlev.2, hR2]
  have hother : ∀ r hr, r ∉ ({p, q} : Finset (CappedCylinder (U:Set P))) →
      ∀ x ∈ (D.chart r hr).χ '' {z | morseNorm 5 z < (D.chart r hr).r₀},
        g x ∉ Icc a' b' := by
    intro r hr hrpq x hx hxI
    have hrp : r ≠ p := fun h => hrpq (h ▸ hpmem)
    have hrq : r ≠ q := fun h => hrpq (h ▸ hqmem)
    obtain ⟨z, hz, rfl⟩ := hx
    have hlev := chart_level_of_model_bound (D := D) (r := r) (hr := hr)
      (ρ := (D.chart r hr).r₀)
      (by linarith [(D.chart r hr).hr₀, (D.chart r hr).hr₀R]) hz.le
    have hε' := (hDchart r hr).2
    rcases Nat.eq_zero_or_pos (D.chart r hr).k with hk | hk
    · have hgr := hlow r hr hrp hk
      rw [ha'def] at hxI
      linarith [hlev.2, hxI.1, hε', hgr, hεG]
    · have hgr := hhigh r hr hrq hk
      rw [hb'def] at hxI
      linarith [hlev.1, hxI.2, hε', hgr, hεG]
  have hnotcrit : ∀ x, g x ∈ Icc a' b' → x ∉ ({p, q} : Finset (CappedCylinder (U:Set P))) →
      x ∉ crit := by
    intro x hxI hxmem hxc
    have hxp : x ≠ p := fun h => hxmem (h ▸ hpmem)
    have hxq : x ≠ q := fun h => hxmem (h ▸ hqmem)
    rcases Nat.eq_zero_or_pos (D.chart x hxc).k with hk | hk
    · have hgx := hlow x hxc hxp hk
      rw [ha'def] at hxI
      linarith [hxI.1, hgx]
    · have hgx := hhigh x hxc hxq hk
      rw [hb'def] at hxI
      linarith [hxI.2, hgx]
  obtain ⟨D', F', hD'c, hD'rm, hD'V, hflow⟩ :=
    NextIsolationTargets.exists_native_restrict D F (a' := a') (b' := b')
      (by linarith) (by linarith) ({p, q} : Finset (CappedCylinder (U:Set P)))
      hsub hother Rn R'n rmn hRn hR'n hrmn hinStrip hnotcrit
  have hχp : (D'.chart p hpmem).χ = (D.chart p hp).χ := (hD'c p hpmem).1
  have hχq : (D'.chart q hqmem).χ = (D.chart q hq).χ := (hD'c q hqmem).1
  have hkp' : (D'.chart p hpmem).k = (D.chart p hp).k := (hD'c p hpmem).2.1
  have hkq' : (D'.chart q hqmem).k = (D.chart q hq).k := (hD'c q hqmem).2.1
  have hrm' : D'.rm p hpmem ≤ D.rm p hp := by
    rw [hD'rm p hpmem]
    change (D.chart p (hsub p hpmem)).R / 12 ≤ D.rm p hp
    have hR := (D.chart p (hsub p hpmem)).R_pos
    have h := (hrad p (hsub p hpmem) (Or.inl rfl)).2.2
    nlinarith
  have hgood' : F'.nativeGoodPairAt ε p q hpmem hqmem :=
    RestrictedGoodPair.nativeGoodPairAt_of_same_flow F F' hflow hp hq hpmem hqmem
      hχp hχq hkp' hkq' hrm' hgood0
  have hreg' : ∀ x, g x = a' ∨ g x = b' → ¬IsCriticalPointAt nativeModel g x := by
    intro x hx hxc
    have hxab : g x ∈ Ioo a b := by
      rcases hx with hx | hx
      · rw [hx]; constructor <;> [linarith; linarith]
      · rw [hx]; constructor <;> [linarith; linarith]
    have hxc' : x ∈ crit := (hcrit x).mpr ⟨hxab, hxc⟩
    have hxIcc : g x ∈ Icc a' b' := by
      rcases hx with hx | hx
      · rw [hx]; exact left_mem_Icc.mpr (by linarith)
      · rw [hx]; exact right_mem_Icc.mpr (by linarith)
    have hxmem : x ∈ ({p, q} : Finset (CappedCylinder (U:Set P))) := by
      by_contra hxnot
      exact hnotcrit x hxIcc hxnot hxc'
    rcases Finset.mem_insert.1 hxmem with rfl | hxq
    · rw [hgp] at hx
      rcases hx with hx | hx <;> linarith
    · have hxq' : x = q := Finset.mem_singleton.1 hxq
      subst hxq'
      rw [hgq] at hx
      rcases hx with hx | hx <;> linarith
  have honlytwo : ∀ x, x ∈ ({p, q} : Finset (CappedCylinder (U:Set P))) ↔
      g x ∈ Ioo a' b' ∧ IsCriticalPointAt nativeModel g x := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_insert.1 hx with rfl | hxq
      · exact ⟨by rw [hgp]; constructor <;> linarith,
          ((hcrit _).mp hp).2⟩
      · have hxq' : x = q := Finset.mem_singleton.1 hxq
        subst hxq'
        exact ⟨by rw [hgq]; constructor <;> linarith,
          ((hcrit _).mp hq).2⟩
    · rintro ⟨hxI, hxc⟩
      have hxab : g x ∈ Ioo a b := by
        constructor
        · linarith [hxI.1]
        · linarith [hxI.2]
      have hxc' : x ∈ crit := (hcrit x).mpr ⟨hxab, hxc⟩
      by_contra hxnot
      exact hnotcrit x (Ioo_subset_Icc_self hxI) hxnot hxc'
  have hradii : ∀ r hr, (D'.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D'.rm r hr ^ 2 := by
    intro r hr
    constructor
    · rw [(hD'c r hr).2.2.1]
      have h := (hDchart r (hsub r hr)).2
      linarith
    · rw [hD'rm r hr]
      change 8 * ε < ((D.chart r (hsub r hr)).R / 12) ^ 2
      have h := (hrad r (hsub r hr) (hcases r hr)).2.1
      have hR := (D.chart r (hsub r hr)).R_pos
      nlinarith
  have hmid : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ r hr,
      y ∉ (D'.chart r hr).χ '' {z | morseNorm 5 z < (D'.chart r hr).r₀} := by
    intro y hy r hr hmem
    have hsubr := hsub r hr
    have hsmall : y ∈ (D.chart r hsubr).χ ''
        {z | morseNorm 5 z < (D.chart r hsubr).r₀} := by
      rwa [(hD'c r hr).1, (hD'c r hr).2.2.1] at hmem
    obtain ⟨z, hz, hzy⟩ := hsmall
    have hlev := chart_level_of_model_bound (D := D) (r := r) (hr := hsubr)
      (ρ := (D.chart r hsubr).r₀)
      (by linarith [(D.chart r hsubr).hr₀, (D.chart r hsubr).hr₀R]) hz.le
    rw [hzy] at hlev
    have hε' := (hDchart r hsubr).2
    rcases hcases r hr with rfl | rfl
    · rw [hgp] at hlev hy
      linarith [hlev.2, hy.1, hε']
    · rw [hgq] at hlev hy
      linarith [hlev.1, hy.2, hε']
  refine ⟨D', F', by linarith, by linarith, by linarith, by linarith, by linarith,
    hreg', honlytwo, hgood', hradii, by rw [hgp, hgq]; linarith, hmid,
    hD'V, hflow, hχp, hχq⟩

end Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets
