import NativeBoundaryFlowAvoidance
import DifferentialGeometry.Topology.Morse.Rearrangement.Rearrange
import DifferentialGeometry.Topology.Morse.Rearrangement.DistinctValues

/-!
# CL-NATIVE-RESCALED-STRIP: the actual native gradient strip under rearrangement

Root dispatch `9f2eb6537`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/Isolate.lean:385-550`
(`exists_rescaled`). The reference module is NOT imported. The setting is the same actual
`W = CappedCylinder (U : Set P)`, model `fiveModel`, with an arbitrary finite `crit`. There is no `Boundaryless`.

The reference obtains its index and preimage facts from the Boundaryless `rearrange'`. Here they come from generic,
Boundaryless-free library lemmas, with no extra hypotheses:
- **Index.** `hkidx` for the new chart comes from the local germ `g₁ = g + μ p (σ (g p) − g p)` on the old chart
  ball, which is given by Codex's raw `hconst`, together with `MonotoneShift.morseIndex_congr_nhds` and
  `DistinctValues.morseIndex_add_const`.
- **Preimages.** The strip preimages come from `Rearrange.modifiedWithin_rearranged` and `ModifiedWithin.mono`.
- **Bounds.** The bounds for `φ = ψ⁻¹`, `ψ = 1 + μ (σ' ∘ g − 1)`, use only the extrema of the positive continuous
  `σ'` on the compact interval `[a', b']`, with `σ' = 1` outside. No compactness of the strip is assumed.

* **`exists_native_rescaled_strip` (core).** The output is an actual `D₂ : GradientLikeStrip fiveModel
  (Rearrange.rearranged g μ σ) a b crit`. Its `χ`, `k`, `r₀` and `R'` are those of `D`, with `R = Rn` and `rm = rmn`.
  The scalar `φ` is continuous, bounded between positive constants, and satisfies `D₂.V = φ • D.V`, in the packet's
  order. Appended: `φ` is smooth and is given explicitly by `φ x = (1 + μ x (σ' (g x) − 1))⁻¹`. The reference input
  `hσmaps` is derived internally, and the unused `hreg`, `hcrit` and `hμcrit` are dropped.
* **`exists_native_rescaled_strip_ends` (CP1, separate module `NativeRescaledStripEnds`).** Using the band cutoff's eventual `μ = 0` at physical-boundary points
  in the band, and `σ' = 1` outside the inner band, this gives `D₂.V = D.V` on both actual physical ends. Native end
  tangency then follows from the old `htan`.

Not done here: the new flow, basins and good-pair assembly (Codex), and the time change / hitting (DS179). Not
claimed: cancellation, Whitney/DET, a proper product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.RescaledStrip
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Port of reference `Isolate.lean:375`. -/
theorem deriv_eq_one_of_notMem' {σ : ℝ → ℝ} {a₃ b₃ : ℝ} (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t)
    {t : ℝ} (ht : t < a₃ ∨ b₃ < t) : deriv σ t = 1 := by
  have hev : σ =ᶠ[𝓝 t] id := by
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with s hs
      exact hσid s fun h => absurd hs (not_lt.2 h.1.le)
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hσid s fun h => absurd hs (not_lt.2 h.2.le)
  rw [hev.deriv_eq, deriv_id]

/-- Port of reference `Isolate.lean:256`. -/
theorem morseNormalForm_add_const' {k : ℕ} (hk : k ≤ 5) (c d : ℝ) (y : Fin 5 → ℝ) :
    morseNormalForm hk (c + d) y = morseNormalForm hk c y + d := by
  unfold morseNormalForm; ring

omit [T2Space P] in
/-- **The actual native rescaled strip** (native port of reference `Isolate.lean:385`, `exists_rescaled`). The
reference inputs `hreg`, `hcrit` and `hμcrit` are not needed. The reference input `hσmaps` is derived from the
strict monotonicity of `σ` and `σ = id` outside `(a₃, b₃) ⊆ (a', b')`. -/
theorem exists_native_rescaled_strip (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {a' b' : ℝ} (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (D : GradientLikeStrip fiveModel g a b crit) (μ : CappedCylinder (U:Set P) → ℝ)
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a' b')) (hμ01 : ∀ x, μ x ∈ Icc 0 1)
    (hμV : ∀ x ∈ g ⁻¹' Ioo a' b', (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, 0 < deriv σ t) {a₃ b₃ : ℝ}
    (hσid : ∀ t, t ∉ Ioo a₃ b₃ → σ t = t) (h₃ : a' < a₃ ∧ b₃ < b') (Rn rmn : ∀ p ∈ crit, ℝ)
    (hRn : ∀ p hp, 4 * (D.chart p hp).r₀ < Rn p hp ∧ Rn p hp ≤ (D.chart p hp).R)
    (hrmn : ∀ p hp, 2 * (D.chart p hp).r₀ < rmn p hp ∧ rmn p hp ≤ D.rm p hp ∧ rmn p hp ≤ Rn p hp)
    (hconst : ∀ p hp, ∀ y, morseNorm 5 y ≤ Rn p hp →
      μ ((D.chart p hp).χ y) * (σ (g ((D.chart p hp).χ y)) - g ((D.chart p hp).χ y)) =
        μ p * (σ (g p) - g p) ∧
      μ ((D.chart p hp).χ y) * (deriv σ (g ((D.chart p hp).χ y)) - 1) = 0) :
    ∃ D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit,
      (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
        (D₂.chart p hp).r₀ = (D.chart p hp).r₀ ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
        (D₂.chart p hp).R = Rn p hp) ∧
      (∀ p hp, D₂.rm p hp = rmn p hp) ∧
      ∃ φ : CappedCylinder (U:Set P) → ℝ, Continuous φ ∧
        (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧ (∀ x, D₂.V x = φ x • D.V x) ∧
        ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹ := by
  set g₁ := Rearrange.rearranged g μ σ with hg₁def
  have hgc : Continuous g := hg.continuous
  -- the reference input `hσmaps`, derived: σ is strictly monotone and fixes a' and b'
  have hσmaps : MapsTo σ (Ioo a' b') (Ioo a' b') := by
    have hσmono : StrictMono σ := strictMono_of_deriv_pos hσ'
    have ha'id : σ a' = a' := hσid a' fun h => absurd h.1 (not_lt.2 h₃.1.le)
    have hb'id : σ b' = b' := hσid b' fun h => absurd h.2 (not_lt.2 h₃.2.le)
    intro t ht
    have h1 := hσmono ht.1
    have h2 := hσmono ht.2
    rw [ha'id] at h1
    rw [hb'id] at h2
    exact ⟨h1, h2⟩
  have hmod' : ModifiedWithin g a b g₁ :=
    (Rearrange.modifiedWithin_rearranged hμ01 hσid h₃ hσmaps).mono ha hb
  set ψ : CappedCylinder (U:Set P) → ℝ := fun x => 1 + μ x * (deriv σ (g x) - 1) with hψdef
  have hψpos : ∀ x, 0 < ψ x := fun x =>
    MonotoneShift.affineComb_deriv_pos (hμ01 x).1 (hμ01 x).2 (hσ' (g x))
  have hψone : ∀ x, g x ∈ Iio a₃ ∪ Ioi b₃ → ψ x = 1 := by
    intro x hx
    have : deriv σ (g x) = 1 := deriv_eq_one_of_notMem' hσid (by
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr h)
    simp [hψdef, this]
  have houter : ∀ x, g x ∉ Ioo a' b' → g x ∈ Iio a₃ ∪ Ioi b₃ := fun x hx =>
    Rearrange.mem_outer_of_notMem h₃ hx
  have hσ'c : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.1 hσ).2
  have hψsmooth : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ ψ := by
    intro x
    by_cases hx : g x ∈ Ioo a' b'
    · have hμx : ContMDiffAt fiveModel 𝓘(ℝ, ℝ) ∞ μ x :=
        hμ.contMDiffAt ((isOpen_Ioo.preimage hgc).mem_nhds hx)
      have hd : ContMDiffAt fiveModel 𝓘(ℝ, ℝ) ∞ (fun y => deriv σ (g y)) x :=
        (hσ'c.contMDiff.comp hg) x
      exact contMDiffAt_const.add (hμx.mul (hd.sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(Rearrange.isOpen_outer hgc a₃ b₃).mem_nhds (houter x hx)] with y hy
      exact hψone y hy
  set φ : CappedCylinder (U:Set P) → ℝ := fun x => (ψ x)⁻¹ with hφdef
  have hφsmooth : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ φ := hψsmooth.inv₀ fun x => (hψpos x).ne'
  have hφc : Continuous φ := hφsmooth.continuous
  have hφone : ∀ x, g x ∉ Ioo a' b' → φ x = 1 := fun x hx => by
    simp [hφdef, hψone x (houter x hx)]
  -- positive bounds from the extrema of the positive continuous σ' on the compact interval [a', b']
  have hσ'cont : Continuous (deriv σ) := hσ'c.continuous
  obtain ⟨t₁, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab'.le) hσ'cont.continuousOn
  obtain ⟨t₂, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab'.le) hσ'cont.continuousOn
  have hlo0 : 0 < min (deriv σ t₁) 1 := lt_min (hσ' t₁) one_pos
  have hψb : ∀ x, min (deriv σ t₁) 1 ≤ ψ x ∧ ψ x ≤ max (deriv σ t₂) 1 := by
    intro x
    have hμ0 := (hμ01 x).1
    have hμ1 := (hμ01 x).2
    by_cases hx : g x ∈ Icc a' b'
    · have hlo : deriv σ t₁ ≤ deriv σ (g x) := hmin hx
      have hhi : deriv σ (g x) ≤ deriv σ t₂ := hmax hx
      constructor
      · rcases le_total (deriv σ (g x)) 1 with hd | hd
        · have h : deriv σ (g x) ≤ ψ x := by
            simp only [hψdef]
            nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hd)]
          exact ((min_le_left _ _).trans hlo).trans h
        · have h : 1 ≤ ψ x := by
            simp only [hψdef]
            nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hd)]
          exact (min_le_right _ _).trans h
      · rcases le_total (deriv σ (g x)) 1 with hd | hd
        · have h : ψ x ≤ 1 := by
            simp only [hψdef]
            nlinarith [mul_nonneg hμ0 (sub_nonneg.2 hd)]
          exact h.trans (le_max_right _ _)
        · have h : ψ x ≤ deriv σ (g x) := by
            simp only [hψdef]
            nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hd)]
          exact h.trans (hhi.trans (le_max_left _ _))
    · have hx' : g x ∉ Ioo a' b' := fun h => hx (Ioo_subset_Icc_self h)
      rw [hψone x (houter x hx')]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hbounds : ∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀ := by
    refine ⟨(max (deriv σ t₂) 1)⁻¹, (min (deriv σ t₁) 1)⁻¹,
      inv_pos.2 (one_pos.trans_le (le_max_right _ _)), fun x => ⟨?_, ?_⟩⟩
    · exact inv_anti₀ (hψpos x) (hψb x).2
    · exact inv_anti₀ hlo0 (hψb x).1
  set V' : (x : CappedCylinder (U:Set P)) → TangentSpace fiveModel x := fun x => φ x • D.V x with hV'def
  have hV'smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5 → ℝ)) ∞
      (fun x => (⟨x, V' x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
    hφsmooth.smul_section D.smooth
  have hV'supp : tsupport V' ⊆ tsupport D.V := by
    apply closure_mono
    intro x hx h
    apply hx
    change φ x • D.V x = 0
    rw [h]
    change φ x • (0 : Fin 5 → ℝ) = (0 : Fin 5 → ℝ)
    exact smul_zero _
  have hV'compact : IsCompact (tsupport V') :=
    D.compact.of_isClosed_subset (isClosed_tsupport _) hV'supp
  have hdf : ∀ x, dfV fiveModel g₁ V' x = dfV fiveModel g D.V x := by
    intro x
    by_cases hx : g x ∈ Ioo a' b'
    · have hμx : MDifferentiableAt fiveModel 𝓘(ℝ, ℝ) μ x :=
        (hμ.contMDiffAt ((isOpen_Ioo.preimage hgc).mem_nhds hx)).mdifferentiableAt (by simp)
      have h := Rearrange.mfderiv_rearranged_apply hg hμx hσ (V' x)
      unfold dfV
      rw [h]
      simp only [hV'def, map_smul, smul_eq_mul, hμV x hx, map_zero, mul_zero, add_zero]
      have hψφ : ψ x * φ x = 1 := by
        rw [hφdef]; exact mul_inv_cancel₀ (hψpos x).ne'
      change ψ x * (φ x * _) = _
      rw [← mul_assoc, hψφ, one_mul]
    · have hev : g₁ =ᶠ[𝓝 x] g := Rearrange.rearranged_eventuallyEq_of_notMem hgc hσid h₃ hx
      unfold dfV
      rw [hev.mfderiv_eq]
      simp only [hV'def, map_smul, smul_eq_mul, hφone x hx, one_mul]
      rfl
  have hpre : g₁ ⁻¹' Icc a b = g ⁻¹' Icc a b := hmod'.preimage_Icc
  have hpreo : g₁ ⁻¹' Ioo a b = g ⁻¹' Ioo a b := hmod'.preimage_Ioo
  have hV'eq : ∀ p hp, ∀ y, morseNorm 5 y < rmn p hp → V' ((D.chart p hp).χ y) =
      D.V ((D.chart p hp).χ y) := by
    intro p hp y hy
    have h2 := (hconst p hp y (hy.le.trans (hrmn p hp).2.2)).2
    have hψ1 : ψ ((D.chart p hp).χ y) = 1 := by simp [hψdef, h2]
    simp [hV'def, hφdef, hψ1]
  have hval : ∀ p, g₁ p = g p + μ p * (σ (g p) - g p) := fun p => Rearrange.rearranged_apply p
  have hnorm' : ∀ p (hp : p ∈ crit), ∀ y, morseNorm 5 y ≤ Rn p hp →
      g₁ ((D.chart p hp).χ y) = morseNormalForm (D.chart p hp).hk (g₁ p) y := by
    intro p hp y hy
    have h1 := (hconst p hp y hy).1
    have h2 := (D.chart p hp).hnorm y (hy.trans (hRn p hp).2)
    rw [hval p, hg₁def, Rearrange.rearranged_apply, h1, h2, morseNormalForm_add_const']
  -- the Morse index is unchanged: g₁ = g + const on the old chart ball (raw hconst)
  have hidx : ∀ p (hp : p ∈ crit), morseIndex fiveModel g₁ p = morseIndex fiveModel g p := by
    intro p hp
    have hev : g₁ =ᶠ[𝓝 p] fun y => g y + μ p * (σ (g p) - g p) := by
      have hO : IsOpen ((D.chart p hp).χ '' {y | morseNorm 5 y < Rn p hp}) :=
        (D.chart p hp).isOpen_image_of_lt ((hRn p hp).2.trans (D.chart p hp).hRR'.le)
      have hpO : p ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < Rn p hp} :=
        (D.chart p hp).p_mem_image_lt (by linarith [(hRn p hp).1, (D.chart p hp).hr₀])
      filter_upwards [hO.mem_nhds hpO] with x hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hg₁def, Rearrange.rearranged_apply, (hconst p hp y (le_of_lt hy)).1]
    rw [MonotoneShift.morseIndex_congr_nhds hev, DistinctValues.morseIndex_add_const]
  refine ⟨{ V := V'
            smooth := hV'smooth
            compact := hV'compact
            rate := fun x => by
              change -1 ≤ dfV fiveModel g₁ V' x ∧ dfV fiveModel g₁ V' x ≤ 0
              rw [hdf x]; exact D.rate x
            chart := fun p hp =>
              { k := (D.chart p hp).k
                hk := (D.chart p hp).hk
                hkidx := by rw [hidx p hp]; exact (D.chart p hp).hkidx
                χ := (D.chart p hp).χ
                R := Rn p hp
                R' := (D.chart p hp).R'
                r₀ := (D.chart p hp).r₀
                hr₀ := (D.chart p hp).hr₀
                hr₀R := (hRn p hp).1
                hRR' := (hRn p hp).2.trans_lt (D.chart p hp).hRR'
                hχ0 := (D.chart p hp).hχ0
                hball := (D.chart p hp).hball
                hsrc := fun y hy => (D.chart p hp).hsrc y (hy.trans (hRn p hp).2)
                hnorm := hnorm' p hp
                hχ := (D.chart p hp).hχ
                hχsymm := (D.chart p hp).hχsymm }
            disjoint := fun p hp q hq hpq => D.disjoint p hp q hq hpq
            inStrip := fun p hp => by
              change (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g₁ ⁻¹' Ioo a b
              rw [hpreo]
              exact D.inStrip p hp
            unit := fun x hx hxB => by
              change dfV fiveModel g₁ V' x = -1
              rw [hdf x]
              exact D.unit x (by rwa [← hpre]) fun p hp hmem => hxB p hp hmem
            neg := fun x hx hxc => by
              change dfV fiveModel g₁ V' x < 0
              rw [hdf x]
              exact D.neg x (by rwa [← hpre]) hxc
            rm := rmn
            hrm := fun p hp => ⟨(hrmn p hp).1, (hrmn p hp).2.2⟩
            model := fun p hp y hy => by
              have hy' : morseNorm 5 y < D.rm p hp := hy.trans_le (hrmn p hp).2.1
              change mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
                (V' ((D.chart p hp).χ y)) = _
              rw [hV'eq p hp y hy]
              exact D.model p hp y hy' }, fun p hp => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun p hp => rfl, φ, hφc, hbounds, fun x => rfl, hφsmooth, fun x => rfl⟩

end Poincare4D.NativeRelativeCriticalSwap.RescaledStrip
