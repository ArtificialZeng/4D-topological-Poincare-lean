import NativeCancellationTransitTarget
import NativeIndexZeroBasinLevelEntry

/-!
# CL-NATIVE-CANCELLATION-TRANSIT: the actual two-arm transit geometry of the isolated native pair

Root dispatch `03dd31f8e`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelSetup.lean:157-397`
(`f_z₀`, `f_flow_z₀`, `flow_transitTime_mem_modelBall`, `y₀`, `morseNorm_y₀_sq`, `y₀_ne_zero`, `z₁_mem_bottom`,
`flow_z₀_ne_z₁_orbit`, `exists_other_arm_exit`, `flow_z₀_ray_general`). It does NOT use the reference
`IndexZeroCancellingPair`: that is Boundaryless, with an implicit `D.flow`.

**Setting.** The actual native `D : GradientLikeStrip fiveModel g a b {p,q}` on the literal pair, with the actual
`F : RelativeGradientFlow D` and smooth `g`. The honest inputs are:
- `ε > 0` and `F.nativeGoodPairAt ε p q hp hq`;
- the model sizes `r₀² < 2ε` and `8ε < rm²`;
- the height gap `g p + 2ε < g q`;
- middle avoidance of every small ball.

**Proof.** Everything is proved; nothing is a desired trajectory, entry, ray or exit certificate.
- **Arms.** `z₀`/`z₁` are the selected arms of `nativeGoodPairAt`, both at height `g q − ε`
  (`f_chart_of_mem_leftModelSphere`).
- **Middle transit.** `g (F.flow s z₀) = g q − ε − s` on `[0, T]`, with `T = g q − g p − 2ε`
  (`F.f_flow_eq_sub_of_levels` on the given middle avoidance).
- **Entry.** `F.flow T z₀` is in `p`'s basin at height `g p + ε`. Codex's actual
  `F.mem_modelBall_of_mem_indexZeroBasin` (called, not reproved) puts it in the model ball as `χ y₀`.
- **`y₀`.** From the index-zero normal form, `‖y₀‖² = 2ε`, so `y₀ ≠ 0`.
- **Ray.** For every `s ≥ T`, `F.flow s z₀ = χ (l • y₀)` with `0 < l ≤ 1`: my actual
  `IndexZeroFlowRay.native_flow_ray_of_index_zero` (`c7fb177b`) plus `F.add`.
- **Other arm.** `F.leftSphere_terminal` gives bottom, or capture by a lower `r' ≠ q`. On the literal pair that
  means `r' = p`, and captured = basin (`nativeCaptured_index_zero_eq_basin`) excludes it. So `z₁ ∈ F.bottom`.
  Its genuine first exit time `T₁ > 0` has `g = a` exactly and `g > a` before (ported `exists_first_time`).
- **Disjointness.** The two entire all-time orbits are disjoint, by basin invariance.

The final check proves EXACTLY root's `NativeCancellationTransitTargets.nativeCancellationTransitTarget`.

Not done here: the crossing field, the cancel function, and the 0/1 cancellation itself. Not claimed: Whitney/DET,
a global proper product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancellationTransit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Port of reference `Isolate.lean:975` (`exists_first_time`): pure topology, no `Boundaryless`. -/
theorem exists_first_time' {M : Type*} [TopologicalSpace M] {K : Set M} (hK : IsClosed K)
    {γ : ℝ → M} (hγ : Continuous γ) {t : ℝ} (h : ∃ s ∈ Icc 0 t, γ s ∈ K) :
    ∃ s₀ ∈ Icc 0 t, γ s₀ ∈ K ∧ ∀ s ∈ Ico 0 s₀, γ s ∉ K := by
  have hc : IsCompact {s | s ∈ Icc 0 t ∧ γ s ∈ K} :=
    isCompact_Icc.inter_right (hK.preimage hγ)
  obtain ⟨s₀, ⟨hs₀I, hs₀K⟩, hmin⟩ := hc.exists_isLeast h
  refine ⟨s₀, hs₀I, hs₀K, fun s hs hsK => ?_⟩
  have := hmin ⟨⟨hs.1, hs.2.le.trans hs₀I.2⟩, hsK⟩
  linarith [hs.2]

omit [T2Space P] in
/-- In an index-zero chart there is no negative part. -/
theorem negPart_eq_zero_of_index_zero' {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} {p : CappedCylinder (U:Set P)} {hp : p ∈ crit}
    (hk : (D.chart p hp).k = 0) (y : Fin 5 → ℝ) : negPart (D.chart p hp).hk y = 0 := by
  ext i
  have := i.isLt
  omega

/-- **The actual native two-arm transit geometry of the isolated pair** (native port of reference
`CancelSetup.lean:157-397`). -/
theorem native_cancellation_transit {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hcst : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (hmid : ∀ y, g y∈Icc (g p+ε) (g q-ε) → ∀ r hr,
      y∉(D.chart r hr).χ '' {z | morseNorm 5 z<(D.chart r hr).r₀}) :
    ∃ hk : (D.chart q hq).k=1, ∃ i : Fin 2,
      let z₀ := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε i)
      let z₁ := (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk ε (i+1))
      ∃ (T : ℝ) (y₀ : Fin 5→ℝ) (T₁ : ℝ),
        T=g q-g p-2*ε ∧ 0<T ∧
        z₀∈F.indexZeroBasin p hp ∧ z₁∉F.indexZeroBasin p hp ∧
        g z₀=g q-ε ∧ g z₁=g q-ε ∧
        (∀ s∈Icc 0 T, g (F.flow s z₀)=g q-ε-s) ∧
        (D.chart p hp).χ y₀=F.flow T z₀ ∧
        morseNorm 5 y₀<D.rm p hp ∧ morseNorm 5 y₀^2=2*ε ∧ y₀≠0 ∧
        (∀ s : ℝ, T ≤ s → ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ F.flow s z₀ = (D.chart p hp).χ (l • y₀)) ∧
        0<T₁ ∧ g (F.flow T₁ z₁)=a ∧
        (∀ s∈Ico 0 T₁, a<g (F.flow s z₁)) ∧
        (∀ s t, F.flow s z₀≠F.flow t z₁) := by
  obtain ⟨hkp, hk, i, hz₀b, hz₁b⟩ := hgood
  refine ⟨hk, i, ?_⟩
  intro z₀ z₁
  have hgpI : g p ∈ Ioo a b := D.f_mem_Ioo p hp
  have hgqI : g q ∈ Ioo a b := D.f_mem_Ioo q hq
  have hrmq : 8 * ε < D.rm q hq ^ 2 := (hcst q hq).2
  have hrmp : 8 * ε < D.rm p hp ^ 2 := (hcst p hp).2
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    linarith
  -- both arms lie at height g q - ε
  have hgz₀ : g z₀ = g q - ε := (D.chart q hq).f_chart_of_mem_leftModelSphere hRq
    (NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hk hε.le i)
  have hgz₁ : g z₁ = g q - ε := (D.chart q hq).f_chart_of_mem_leftModelSphere hRq
    (NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hk hε.le (i+1))
  -- the middle transit: actual level transport across the honestly avoided middle
  have hTpos : 0 < g q - g p - 2 * ε := by linarith
  have hlev : ∀ s ∈ Icc 0 (g q - g p - 2 * ε), g (F.flow s z₀) = g q - ε - s := by
    have h := F.f_flow_eq_sub_of_levels hg (x := z₀) (T := g q - g p - 2 * ε)
      (by rw [hgz₀]; constructor <;> linarith [hgpI.1, hgqI.2])
      (by rw [hgz₀]; constructor <;> linarith [hgpI.1, hgqI.2])
      (by
        intro y hy r hr
        refine hmid y ?_ r hr
        rw [hgz₀, uIcc_of_ge (by linarith)] at hy
        constructor <;> linarith [hy.1, hy.2])
    intro s hs
    rw [h s (by rw [uIcc_of_le hTpos.le]; exact hs), hgz₀]
  have hTI : g q - g p - 2 * ε ∈ Icc 0 (g q - g p - 2 * ε) := right_mem_Icc.2 hTpos.le
  have hgT : g (F.flow (g q - g p - 2 * ε) z₀) = g p + ε := by
    rw [hlev _ hTI]; ring
  -- entry into p's actual model ball: Codex's actual entry theorem, called
  have hzT : F.flow (g q - g p - 2 * ε) z₀ ∈ F.indexZeroBasin p hp :=
    (F.flow_mem_indexZeroBasin_iff hkp _).2 hz₀b
  obtain ⟨y₀, hy₀, hy₀eq⟩ :=
    F.mem_modelBall_of_mem_indexZeroBasin hg hkp hzT (by rw [hgT]; linarith)
  have hy₀' : morseNorm 5 y₀ < D.rm p hp := hy₀
  have hy₀R : morseNorm 5 y₀ ≤ (D.chart p hp).R := hy₀'.le.trans (D.hrm p hp).2
  have hneg0 : negPart (D.chart p hp).hk y₀ = 0 := negPart_eq_zero_of_index_zero' hkp y₀
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y₀
  rw [hneg0, norm_zero] at hsq
  have hgy₀ : g ((D.chart p hp).χ y₀) = g p + morseNorm 5 y₀ ^ 2 / 2 := by
    rw [(D.chart p hp).hnorm y₀ hy₀R, morseNormalForm_split, hneg0, norm_zero, hsq]
    ring
  have hy₀sq : morseNorm 5 y₀ ^ 2 = 2 * ε := by
    rw [hy₀eq, hgT] at hgy₀
    linarith
  have hy₀ne : y₀ ≠ 0 := by
    intro h
    rw [h, morseNorm_zero] at hy₀sq
    norm_num at hy₀sq
    linarith
  -- every later time: the actual positive ray (flow-ray theorem c7fb177b plus actual flow addition)
  have hray : ∀ s : ℝ, g q - g p - 2 * ε ≤ s → ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
      F.flow s z₀ = (D.chart p hp).χ (l • y₀) := by
    intro s hs
    obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hkp hy₀'
      (t := s - (g q - g p - 2 * ε)) (by linarith)
    refine ⟨l, hl0, hl1, ?_⟩
    rw [hy₀eq, F.add] at hl
    have ht : g q - g p - 2 * ε + (s - (g q - g p - 2 * ε)) = s := by ring
    rw [ht] at hl
    exact hl
  -- the other arm: the actual terminal behaviour excludes p (basin) and q (r' ≠ q), so it reaches bottom
  have hz₁sph : z₁ ∈ (D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε :=
    ⟨_, NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hk hε.le (i+1), rfl⟩
  have hz₁bot : z₁ ∈ F.bottom := by
    rcases F.leftSphere_terminal hg hε hq hrmq hz₁sph with h | ⟨r', hr', hne, -, hcap⟩
    · exact h
    · exfalso
      rcases Finset.mem_insert.1 hr' with h' | h'
      · have hcap' : z₁ ∈ F.nativeCaptured p hp := by
          obtain rfl : p = r' := h'.symm
          exact hcap
        rw [F.nativeCaptured_index_zero_eq_basin hkp] at hcap'
        exact hz₁b hcap'
      · exact hne (Finset.mem_singleton.1 h')
  -- the genuine first exit of the other arm at the lower cut a
  obtain ⟨t, ht, htlt⟩ := hz₁bot
  have hcont : Continuous (fun s => g (F.flow s z₁)) :=
    hg.continuous.comp (F.continuous_flow_curve z₁)
  have hK : IsClosed (g ⁻¹' Iic a) := isClosed_Iic.preimage hg.continuous
  obtain ⟨s₀, hs₀, hs₀K, hmin⟩ := exists_first_time' hK (F.continuous_flow_curve z₁) (t := t)
    ⟨t, ⟨ht, le_rfl⟩, htlt.le⟩
  have hfz₁ : a < g z₁ := by rw [hgz₁]; linarith [hgpI.1]
  have hpos : 0 < s₀ := by
    rcases hs₀.1.eq_or_lt with h | h
    · exfalso
      have hle : g (F.flow s₀ z₁) ≤ a := hs₀K
      rw [← h, F.flow_zero] at hle
      linarith
    · exact h
  have hgt : ∀ s ∈ Ico 0 s₀, a < g (F.flow s z₁) := fun s hs => not_le.1 (hmin s hs)
  have hexit : g (F.flow s₀ z₁) = a := by
    refine le_antisymm (show g (F.flow s₀ z₁) ≤ a from hs₀K) ?_
    have hcl : IsClosed {s : ℝ | a ≤ g (F.flow s z₁)} := isClosed_le continuous_const hcont
    have hsub : Ico 0 s₀ ⊆ {s : ℝ | a ≤ g (F.flow s z₁)} := fun s hs => (hgt s hs).le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico hpos.ne] at this
    exact this (right_mem_Icc.2 hpos.le)
  -- the two entire all-time orbits are disjoint (actual basin invariance)
  have hdisj : ∀ s t, F.flow s z₀ ≠ F.flow t z₁ := by
    intro s t h
    have h0 : F.flow s z₀ ∈ F.indexZeroBasin p hp := (F.flow_mem_indexZeroBasin_iff hkp s).2 hz₀b
    rw [h, F.flow_mem_indexZeroBasin_iff hkp] at h0
    exact hz₁b h0
  exact ⟨g q - g p - 2 * ε, y₀, s₀, rfl, hTpos, hz₀b, hz₁b, hgz₀, hgz₁, hlev, hy₀eq, hy₀', hy₀sq,
    hy₀ne, hray, hpos, hexit, hgt, hdisj⟩

/-- The actual transit proves EXACTLY root's `NativeCancellationTransitTargets.nativeCancellationTransitTarget`. -/
theorem nativeCancellationTransitTarget_holds :
    NativeCancellationTransitTargets.nativeCancellationTransitTarget (P := P) (U := U) (g := g)
      (a := a) (b := b) := by
  unfold NativeCancellationTransitTargets.nativeCancellationTransitTarget
  intro p q D F hg hp hq ε hε hgood hcst hlt hmid
  exact native_cancellation_transit D F hg hp hq hε hgood hcst hlt hmid

end Poincare4D.NativeRelativeCriticalSwap.CancellationTransit
