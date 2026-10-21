import NativeOtherArmEscapeTarget

/-!
# CL-NATIVE-OTHERARM-ROBUST-ESCAPE: the same-`C` opposite arm at the ORIGINAL ε escapes robustly

Packet `613d5c1ec`, setup `f63d8e2c2`. This is the native counterpart of reference
`stable435/.../Cancellation/Flow/CancelGoodExists.lean:136-227` (`exists_T₂`, `exists_ρ₁`), with the p-ball part made
independent of the missing middle-tube basin fact. It works on the actual native `D`/`F`, the original
`hg`/`hε`/`hgood`/`hchart`/gap, and the SAME `CanonicalBufferCone C`.

No nonbasin, exit, index-equality, closed-flow-tube-basin or uniform-neighbourhood certificate is an input.

**CP0, the exact index alignment.**
- `C.data.entry` puts the stored ν-arm (`C.arm_eq`) in the actual index-zero basin.
- My actual arm-scale transport `exists_native_flow_armPt_eq` carries it to the ORIGINAL ε-arm with the SAME index,
  using `ν < ε`. Flow invariance of the basin then applies.
- Against hgood's two-arm witness, the `Fin 2` cases give: arm `i` is in the basin iff `i = C.arm_index`.

**CP1, finite escape of the opposite arm.**
- The opposite arm is not in the basin.
- The strict exit comes from the existing `F.leftSphere_terminal`, whose `bottom` already means `g < a` at a finite time.
  A captured alternative is `p`, which `nativeCaptured_index_zero_eq_basin` excludes.
- The CLOSED p-model ball lies in the basin, by `closedPModelBall_subset_basin`:
  - interior points are immediate;
  - a sphere point `χ_p y` (`‖y‖ = rm`) is reached by the radial limit. For `½ < μ < 1`, the actual flow carries
    `χ_p(μ • y)` exactly to `χ_p(y/2)` in time `(μ² − ¼) rm²/2`. This uses the actual index-zero ray, the unit level
    law along the orbit (which avoids both small balls), and radial uniqueness. Continuity of the flow and of `χ_p`,
    together with Hausdorff uniqueness of limits, then gives `F.flow (3 rm²/8) (χ_p y) = χ_p(y/2)`.
- Flow invariance of the basin then excludes the closed ball along the whole forward orbit.

**CP2, the uniform robust opposite-sheet neighbourhood.**
- The closed p ball is closed: it is a compact chart image in a Hausdorff space.
- Joint actual flow continuity on the compact `Icc 0 T₂` gives a neighbourhood `N` of the opposite arm.
- The concrete opposite sheet is my actual `transitionSheet ε (armPt ε (i+1))`. It is continuous, equals the opposite
  arm at `0`, and is the unique point with `nf = g q − ε`, `C.σ · uq < 0` and the given positive part. So a small
  ball of positive parts maps into `N`.
- `ρ₁ = min r √ε` and the bound `4 neg² pos² ≤ ρ₁⁴` give `‖pos‖ < ρ₁`.

Not claimed: full perturbation-support avoidance, which needs the separate selected-middle-tube basin producer
(DS192 owns the selected sheet), Good, cancellation, DET, a product or CH.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeLevelTransitionTargets CancelBufferCone CancelAxisTube NativeOtherArmEscapeTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}

theorem fin2_eq_or (i j : Fin 2) : i = j ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem fin2_add_one_ne (i : Fin 2) : i + 1 ≠ i := by
  fin_cases i <;> decide

theorem fin2_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ## CP0: the exact index alignment -/

/-- The selected ORIGINAL-ε arm lies in the actual index-zero basin. This uses the SAME `C.data.entry` and the
actual same-index arm-scale transport. -/
theorem selected_arm_mem_basin [T2Space P] (D : GradientLikeStrip fiveModel g a b {p,q})
    (F : RelativeGradientFlow D) (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (C : CanonicalBufferCone D F hp hq ε) :
    (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) C.data.hkq ε C.arm_index) ∈
      F.indexZeroBasin p hp := by
  have hν0 : 0 < upperEps D hq ε := by rw [← C.nu_eq]; exact C.data.hν
  have hνε : upperEps D hq ε ≤ ε := by
    unfold upperEps
    have := (hchart q hq).1
    linarith
  have hrm : 2 * ε < D.rm q hq ^ 2 := by linarith [(hchart q hq).2, hν0, hνε]
  have hu₀ : (D.chart q hq).χ C.data.u₀ ∈ F.indexZeroBasin p hp :=
    ⟨(g q - C.data.ν) - (g p + C.data.γ), by linarith [C.data.levels], C.data.y₀, C.data.y_mem,
      C.data.entry.symm⟩
  rw [C.arm_eq] at hu₀
  obtain ⟨t, -, ht⟩ := F.exists_native_flow_armPt_eq hg hq C.data.hkq hν0 hνε hrm C.arm_index
  rw [← ht, F.flow_mem_indexZeroBasin_iff C.data.hkp t]
  exact hu₀

/-- **CP0** (exact target `nativeOtherArmIndexAlignmentTarget`). -/
theorem nativeOtherArmIndexAlignmentTarget_holds [T2Space P] :
    nativeOtherArmIndexAlignmentTarget (P := P) (U := U) (g := g) (a := a) (b := b) (p := p) (q := q) := by
  intro D F hp hq hg ε _hε hgood hchart _hlt C i
  have hsel := selected_arm_mem_basin D F hp hq hg hchart C
  obtain ⟨-, _hk', j, -, hj'⟩ := hgood
  have hij : C.arm_index = j := by
    rcases fin2_eq_or C.arm_index j with h | h
    · exact h
    · exact absurd (by rw [← h]; exact hsel) hj'
  constructor
  · intro hi
    rcases fin2_eq_or i C.arm_index with h | h
    · exact h
    · exfalso
      apply hj'
      rw [← hij, ← h]
      exact hi
  · rintro rfl
    exact hsel

/-! ## CP1: the closed p ball lies in the basin, and the opposite arm escapes -/

/-- The actual CLOSED p-model ball is closed: a compact chart image in a Hausdorff space. -/
theorem isClosed_closedPModelBall [T2Space P] (D : GradientLikeStrip fiveModel g a b {p,q})
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) : IsClosed (closedPModelBall D hp) :=
  ((D.chart p hp).isCompact_image_le (D.rm_lt_R' p hp)).isClosed

/-- **The actual closed p-model ball lies in the actual index-zero basin.** Interior points are immediate. A sphere
point is the radial limit of `χ_p(μ • y)`, each of which the actual flow carries exactly to `χ_p(y/2)`. -/
theorem closedPModelBall_subset_basin [T2Space P] (D : GradientLikeStrip fiveModel g a b {p,q})
    (F : RelativeGradientFlow D) (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hkp : (D.chart p hp).k = 0) (hpq : p ≠ q) :
    closedPModelBall D hp ⊆ F.indexZeroBasin p hp := by
  rintro x ⟨y, hy, rfl⟩
  have hρ0 := D.rm_pos p hp
  have hρR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have h2r₀ : 2 * (D.chart p hp).r₀ < D.rm p hp := (D.hrm p hp).1
  have hr₀ := (D.chart p hp).hr₀
  have hy' : morseNorm 5 y ≤ D.rm p hp := hy
  rcases hy'.lt_or_eq with hlt | heq
  · exact ⟨0, le_rfl, by rw [F.flow_zero]; exact ⟨y, hlt, rfl⟩⟩
  set ρ := D.rm p hp with hρ
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [morseNorm_zero] at heq
    linarith
  set u : Fin 5 → ℝ := (1/2 : ℝ) • y with hu
  have hun : morseNorm 5 u = ρ / 2 := by
    rw [hu, CancelHdB.morseNorm_smul_pos (by norm_num : (0:ℝ) < 1/2), heq]
    ring
  have hulρ : morseNorm 5 u < ρ := by rw [hun]; linarith
  have hstrip : ∀ w : Fin 5 → ℝ, morseNorm 5 w < ρ → g ((D.chart p hp).χ w) ∈ Icc a b := fun w hw => by
    have h := D.inStrip p hp (CancelHdB.chart_p_mem_image_ball hp hw)
    exact ⟨h.1.le, h.2.le⟩
  have hlevel : ∀ w : Fin 5 → ℝ, morseNorm 5 w < ρ →
      g ((D.chart p hp).χ w) = g p + morseNorm 5 w ^ 2 / 2 :=
    fun w hw => LevelTransition.index_zero_level (hkp := hkp) hp (hw.le.trans hρR)
  have hu_strip := hstrip u hulρ
  rw [hlevel u hulρ, hun] at hu_strip
  -- points of the open p-annulus `r₀ < ‖·‖ < ρ` lie in no small ball
  have hout : ∀ w : Fin 5 → ℝ, (D.chart p hp).r₀ < morseNorm 5 w → morseNorm 5 w < ρ →
      ∀ r hr, (D.chart p hp).χ w ∉ D.smallBall r hr := by
    intro w hw1 hw2 r hr hmem
    rcases Finset.mem_insert.1 hr with hrp | hr'
    · have hmem' : (D.chart p hp).χ w ∈ D.smallBall p hp := by subst hrp; exact hmem
      obtain ⟨z, hz, hzx⟩ := hmem'
      have hz' : morseNorm 5 z < (D.chart p hp).r₀ := hz
      have hzrm : morseNorm 5 z < ρ := hz'.trans (by linarith)
      have hzw := CancelHdB.chart_p_injective hp hzrm hw2 hzx
      rw [hzw] at hz'
      linarith
    · have hrq : r = q := Finset.mem_singleton.1 hr'
      have hmem' : (D.chart p hp).χ w ∈ D.smallBall q hq := by subst hrq; exact hmem
      exact Set.disjoint_left.1 (D.disjoint p hp q hq hpq) (CancelHdB.chart_p_mem_image_ball hp hw2)
        (D.smallBall_subset_image_ball q hq hmem')
  -- (B1) the actual flow carries `χ_p(μ • y)` exactly to `χ_p u`
  have hB1 : ∀ μ : ℝ, 1/2 < μ → μ < 1 →
      F.flow ((μ ^ 2 - 1/4) * ρ ^ 2 / 2) ((D.chart p hp).χ (μ • y)) = (D.chart p hp).χ u := by
    intro μ hμ1 hμ2
    have hμ0 : 0 < μ := by linarith
    have hwn : morseNorm 5 (μ • y) = μ * ρ := by rw [CancelHdB.morseNorm_smul_pos hμ0, heq]
    have hwrm : morseNorm 5 (μ • y) < ρ := by rw [hwn]; nlinarith
    have hw0 : μ • y ≠ 0 := smul_ne_zero hμ0.ne' hy0
    have hs0 : 0 ≤ (μ ^ 2 - 1/4) * ρ ^ 2 / 2 := by
      have : 0 ≤ μ ^ 2 - 1/4 := by nlinarith
      positivity
    have hgw := hlevel (μ • y) hwrm
    rw [hwn] at hgw
    have havoid : ∀ τ ∈ uIcc 0 ((μ ^ 2 - 1/4) * ρ ^ 2 / 2), ∀ r hr,
        F.flow τ ((D.chart p hp).χ (μ • y)) ∉ D.smallBall r hr := by
      intro τ hτ
      rw [uIcc_of_le hs0] at hτ
      obtain ⟨l, hl0, hl1, hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp hkp hwrm hτ.1
      have hlw : morseNorm 5 (l • (μ • y)) = l * (μ * ρ) := by
        rw [CancelHdB.morseNorm_smul_pos hl0, hwn]
      have hlwrm : morseNorm 5 (l • (μ • y)) < ρ := by rw [hlw]; nlinarith
      have hlow := F.sub_le_f_flow hg ((D.chart p hp).χ (μ • y)) hτ.1
      rw [hl, hlevel _ hlwrm, hgw, hlw] at hlow
      have hbig : (D.chart p hp).r₀ < morseNorm 5 (l • (μ • y)) := by
        rw [hlw]
        have hsq : (μ * ρ) ^ 2 = μ ^ 2 * ρ ^ 2 := by ring
        have h1 : ρ ^ 2 / 4 ≤ (l * (μ * ρ)) ^ 2 := by nlinarith [hτ.2]
        have hpos : 0 ≤ l * (μ * ρ) := by positivity
        have h2 : ρ / 2 ≤ l * (μ * ρ) := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_self_lt_mul_self hpos hcon]
        linarith
      rw [hl]
      exact hout _ hbig hlwrm
    have hxT : g ((D.chart p hp).χ (μ • y)) - (μ ^ 2 - 1/4) * ρ ^ 2 / 2 ∈ Icc a b := by
      rw [hgw]
      convert hu_strip using 2
      ring
    have hlev := F.f_flow_eq_sub_of_avoid_uIcc hg (x := (D.chart p hp).χ (μ • y))
      (T := (μ ^ 2 - 1/4) * ρ ^ 2 / 2) (hstrip _ hwrm) hxT havoid _ right_mem_uIcc
    rw [hgw] at hlev
    have hflow := CancelHdB.flow_eq_chart_smul F hp hkp hwrm hw0 hs0 (t := 1 / (2 * μ)) (by positivity) (by
      rw [hlev, hwn]
      field_simp
      ring)
    have hc : 1 / (2 * μ) * μ = 1 / 2 := by field_simp
    rw [hflow, smul_smul, hc]
  -- (B2) hence `χ_p(μ • y)` is a backward flow of `χ_p u`; pass to the limit `μ → 1⁻`
  have hB2 : ∀ μ : ℝ, 1/2 < μ → μ < 1 →
      (D.chart p hp).χ (μ • y) = F.flow (-((μ ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u) := by
    intro μ h1 h2
    rw [← hB1 μ h1 h2, F.flow_neg_flow]
  have hysrc : y ∈ (D.chart p hp).χ.source := (D.chart p hp).hsrc y (heq.le.trans hρR)
  have hlim1 : Tendsto (fun μ : ℝ => (D.chart p hp).χ (μ • y)) (𝓝[<] 1) (𝓝 ((D.chart p hp).χ y)) := by
    have hsm : Tendsto (fun μ : ℝ => μ • y) (𝓝 1) (𝓝 y) :=
      (show Continuous fun μ : ℝ => μ • y from continuous_id.smul continuous_const).tendsto' 1 y (one_smul ℝ y)
    exact (((D.chart p hp).χ.continuousAt hysrc).tendsto.comp hsm).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun μ : ℝ => F.flow (-((μ ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u)) (𝓝[<] 1)
      (𝓝 (F.flow (-((1 ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u))) := by
    have hT : Continuous fun μ : ℝ => -((μ ^ 2 - 1/4) * ρ ^ 2 / 2) := by fun_prop
    have hc : Continuous fun μ : ℝ => F.flow (-((μ ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u) :=
      F.smooth.continuous.comp (hT.prodMk continuous_const)
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have heqev : (fun μ : ℝ => (D.chart p hp).χ (μ • y)) =ᶠ[𝓝[<] 1]
      (fun μ : ℝ => F.flow (-((μ ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num)] with μ hμ
    exact hB2 μ hμ.1 hμ.2
  have hxeq : (D.chart p hp).χ y = F.flow (-((1 ^ 2 - 1/4) * ρ ^ 2 / 2)) ((D.chart p hp).χ u) :=
    tendsto_nhds_unique (hlim1.congr' heqev) hlim2
  refine ⟨(1 ^ 2 - 1/4) * ρ ^ 2 / 2, by nlinarith [sq_nonneg ρ], ?_⟩
  rw [hxeq, F.flow_flow_neg]
  exact ⟨u, hulρ, rfl⟩

/-- **CP1** (exact target `nativeOtherArmFiniteEscapeTarget`). -/
theorem nativeOtherArmFiniteEscapeTarget_holds [T2Space P] :
    nativeOtherArmFiniteEscapeTarget (P := P) (U := U) (g := g) (a := a) (b := b) (p := p) (q := q) := by
  intro D F hp hq hg ε hε hgood hchart hlt C z
  have hpq : p ≠ q := fun h => by rw [h] at hlt; linarith
  have halign := nativeOtherArmIndexAlignmentTarget_holds (P := P) (U := U) (g := g) (a := a) (b := b)
    (p := p) (q := q) D F hp hq hg hε hgood hchart hlt C
  have hnb : z ∉ F.indexZeroBasin p hp := fun h =>
    fin2_add_one_ne C.arm_index ((halign (C.arm_index + 1)).1 h)
  refine ⟨hnb, F.f_flow_antitone hg _, fun s _hs hmem => hnb ?_, ?_⟩
  · exact (F.flow_mem_indexZeroBasin_iff C.data.hkp s).1
      (closedPModelBall_subset_basin D F hp hq hg C.data.hkp hpq hmem)
  · have hw : z ∈ (D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε :=
      ⟨_, NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) C.data.hkq hε.le
        (C.arm_index + 1), rfl⟩
    rcases F.leftSphere_terminal hg hε hq (hchart q hq).2 hw with hb | ⟨r', hr', hr'q, -, hcap⟩
    · obtain ⟨T, hT0, hTa⟩ := hb
      exact ⟨T, hT0, hTa⟩
    · exfalso
      rcases Finset.mem_insert.1 hr' with hrp | hrq
      · apply hnb
        have hcap' : z ∈ F.nativeCaptured p hp := by subst hrp; exact hcap
        rwa [F.nativeCaptured_index_zero_eq_basin C.data.hkp] at hcap'
      · exact hr'q (Finset.mem_singleton.1 hrq)

/-! ## CP2: the uniform robust opposite-sheet neighbourhood -/

/-- **CP2** (exact target `nativeOtherArmRobustEscapeTarget`). -/
theorem nativeOtherArmRobustEscapeTarget_holds [T2Space P] :
    nativeOtherArmRobustEscapeTarget (P := P) (U := U) (g := g) (a := a) (b := b) (p := p) (q := q) := by
  intro D F hp hq hg ε hε hgood hchart hlt C
  obtain ⟨-, -, havoid, T₂, hT₂, hT₂a⟩ := nativeOtherArmFiniteEscapeTarget_holds (P := P) (U := U) (g := g)
    (a := a) (b := b) (p := p) (q := q) D F hp hq hg hε hgood hchart hlt C
  set z := otherArmPoint D F hp hq C with hz
  set A := NativeBridgeArmGeometry.armPt (D.chart q hq) C.data.hkq ε (C.arm_index + 1) with hA
  have hAs : A ∈ (D.chart q hq).leftModelSphere ε :=
    NativeBridgeArmGeometry.armPt_mem_leftModelSphere (D.chart q hq) C.data.hkq hε.le _
  have hApos : posPart (D.chart q hq).hk A = 0 := hAs.1
  have hAsq : morseNorm 5 A ^ 2 = 2 * ε := (D.chart q hq).morseNorm_sq_of_mem_leftModelSphere hAs
  have hrmq0 := D.rm_pos q hq
  have hArm : morseNorm 5 A < D.rm q hq :=
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hrmq0.le two_ne_zero).1
      (by linarith [(hchart q hq).2])
  -- the actual open neighbourhood of the opposite arm
  have hclosed := isClosed_closedPModelBall D hp
  set N : Set (CappedCylinder (U:Set P)) :=
    {x | (∀ s ∈ Icc 0 T₂, F.flow s x ∉ closedPModelBall D hp) ∧ g (F.flow T₂ x) < a} with hN
  have hN₁ : ∀ᶠ x in 𝓝 z, ∀ s ∈ Icc 0 T₂, F.flow s x ∉ closedPModelBall D hp := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := z)
      (P := fun x s => F.flow s x ∉ closedPModelBall D hp) fun s hs => ?_
    have hopen : IsOpen {w : CappedCylinder (U:Set P) × ℝ | F.flow w.2 w.1 ∉ closedPModelBall D hp} :=
      hclosed.isOpen_compl.preimage (F.smooth.continuous.comp (continuous_snd.prodMk continuous_fst))
    exact hopen.mem_nhds (havoid s hs.1)
  have hN₂ : ∀ᶠ x in 𝓝 z, g (F.flow T₂ x) < a :=
    (isOpen_lt (hg.continuous.comp (F.continuous_flow T₂)) continuous_const).mem_nhds hT₂a
  have hNz : N ∈ 𝓝 z := hN₁.and hN₂
  -- the concrete actual opposite sheet
  have hS0 : transitionSheet (D:=D) hq ε A 0 = A := LevelTransition.sheet_zero hq hε hApos
  have hAsrc : A ∈ (D.chart q hq).χ.source := (D.chart q hq).hsrc A (hArm.le.trans (D.hrm q hq).2)
  have hcontS : ContinuousAt (fun v => (D.chart q hq).χ (transitionSheet (D:=D) hq ε A v)) 0 := by
    refine ContinuousAt.comp (f := transitionSheet (D:=D) hq ε A) ?_
      (LevelTransition.contDiff_sheet (D := D) hq hε A).continuous.continuousAt
    rw [hS0]
    exact (D.chart q hq).χ.continuousAt hAsrc
  have hpre : (fun v => (D.chart q hq).χ (transitionSheet (D:=D) hq ε A v)) ⁻¹' N ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin (5 - (D.chart q hq).k))) := by
    refine hcontS.preimage_mem_nhds ?_
    show N ∈ 𝓝 ((D.chart q hq).χ (transitionSheet (D:=D) hq ε A 0))
    rw [hS0]
    exact hNz
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hpre
  have hρ₁0 : 0 < min r (Real.sqrt ε) := lt_min hr (Real.sqrt_pos.2 hε)
  have hρ₁r : min r (Real.sqrt ε) ≤ r := min_le_left _ _
  have hρ₁ε : min r (Real.sqrt ε) ^ 2 ≤ ε := by
    have h1 : min r (Real.sqrt ε) ≤ Real.sqrt ε := min_le_right _ _
    have h2 := Real.sq_sqrt hε.le
    nlinarith [Real.sqrt_nonneg ε]
  refine ⟨min r (Real.sqrt ε), T₂, hρ₁0, hT₂, hρ₁ε, hT₂a, ?_⟩
  intro y hnf hu hprod
  set ρ₁ := min r (Real.sqrt ε) with hρ₁
  have hneg : ‖negPart (D.chart q hq).hk y‖ ^ 2 = 2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2 := by
    rw [morseNormalForm_split] at hnf
    linarith
  have hv : ‖posPart (D.chart q hq).hk y‖ ^ 2 ≤ ρ₁ ^ 2 / 8 := by
    rw [hneg] at hprod
    have h1 : ρ₁ ^ 4 = ρ₁ ^ 2 * ρ₁ ^ 2 := by ring
    rw [h1] at hprod
    have h2 : ρ₁ ^ 2 * ρ₁ ^ 2 ≤ ρ₁ ^ 2 * ε := mul_le_mul_of_nonneg_left hρ₁ε (sq_nonneg _)
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  have hvr : posPart (D.chart q hq).hk y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (5 - (D.chart q hq).k))) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖posPart (D.chart q hq).hk y‖ ^ 2 < ρ₁ ^ 2 := by nlinarith
    exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hρ₁0.le two_ne_zero).1 h1).trans_le hρ₁r
  -- uniqueness of the opposite sheet point with the given positive part
  have hyS : y = transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y) := by
    apply LevelTransition.eq_of_parts hq
    · set i₀ : Fin (D.chart q hq).k := ⟨0, by have := C.data.hkq; omega⟩ with hi₀
      have hi : ∀ i : Fin (D.chart q hq).k, i = i₀ := fun i => Fin.ext (by
        have := i.isLt
        have := C.data.hkq
        simp only [hi₀]
        omega)
      have hone : ∀ w : EuclideanSpace ℝ (Fin (D.chart q hq).k), ‖w‖ ^ 2 = w i₀ ^ 2 := by
        intro w
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Fintype.sum_eq_single i₀ fun i hne => absurd (hi i) hne
      have hns := LevelTransition.normSq_negPart_sheet hq hε hApos hAsq (posPart (D.chart q hq).hk y)
      rw [hone] at hneg hns
      set Y := negPart (D.chart q hq).hk y i₀ with hY
      set S := negPart (D.chart q hq).hk (transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y)) i₀
        with hS
      have hYS : Y ^ 2 = S ^ 2 := by linarith
      have hσY : C.σ * Y < 0 := hu
      have hcpos : 0 < Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) :=
        div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))
      have hSeq : S = Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
          negPart (D.chart q hq).hk A i₀ := by
        rw [hS, LevelTransition.negPart_sheet, PiLp.smul_apply, smul_eq_mul]
      have hσA : C.σ * negPart (D.chart q hq).hk A i₀ < 0 := by
        have hsq := Real.sqrt_pos.2 (show (0:ℝ) < 2 * ε by linarith)
        have hcoord : negPart (D.chart q hq).hk A i₀ =
            (if C.arm_index + 1 = 0 then 1 else -1) * Real.sqrt (2 * ε) :=
          GoodPairScale.armPt_negPart_coord (D.chart q hq) C.data.hkq ε (C.arm_index + 1)
        rw [hcoord, C.sigma_eq]
        rcases fin2_zero_or_one C.arm_index with h | h <;> simp [h] <;> linarith
      have hσS : C.σ * S < 0 := by
        rw [hSeq]
        calc C.σ * (Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
              negPart (D.chart q hq).hk A i₀)
            = Real.sqrt (2 * ε + ‖posPart (D.chart q hq).hk y‖ ^ 2) / Real.sqrt (2 * ε) *
              (C.σ * negPart (D.chart q hq).hk A i₀) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hcpos hσA
      have hYeqS : Y = S := by
        have hprod' : (Y - S) * (Y + S) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.1 hprod' with h | h
        · linarith
        · exfalso
          have : C.σ * Y = -(C.σ * S) := by rw [show Y = -S by linarith]; ring
          linarith
      ext i
      rw [hi i]
      exact hYeqS
    · rw [LevelTransition.posPart_sheet]
  have hyN : (D.chart q hq).χ (transitionSheet (D:=D) hq ε A (posPart (D.chart q hq).hk y)) ∈ N := hrN hvr
  rw [← hyS] at hyN
  exact hyN

end Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape
