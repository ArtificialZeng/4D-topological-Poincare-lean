import NativeBoundaryFlowAvoidance

/-!
# CL-NATIVE-CUTOFF-RADIUS (amendment `3b6375e8c`): the actual native BAND-aware trajectory cutoff with radius room

This is the faithful native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/Isolate.lean`
`exists_trajectoryCutoff'` (lines 554–~845). The reference module is NOT imported. The translation is `M` ↦ the
literal `W = CappedCylinder (U : Set P)`, `I` ↦ `fiveModel`, `f` ↦ `g`, and `D.flow` ↦ the ACTUAL `F.flow`. There is
no `Boundaryless`. The native helpers are those already used by Codex's frozen global native cutoff
(`ActualNativeTrajectoryCutoff.lean`, `4605ecf75`) and by my global radius port (`23dc99271`): `F.thick`,
`F.throughBall`, `F.regularFlowDomain`, `F.π`, `F.thick_subset_interior`, `F.boundary_mem_regularFlowDomain`, …

* **Band qualification, exactly as in the reference.** Only critical points with `g p ∈ Ioo a₂ b₂` are partitioned
  (`hP`) and orbit-separated (`hnocommon`). Out-of-band critical points are kept `ε`-away from the band (`hsep`). This
  matters: an outside-band index-zero `p` stays connected to `q` through the intended good-pair basin, so no global
  orbit exclusion is assumed.
* **`exists_native_band_trajectoryCutoff_with_radius`.**
  - **Radius room.** It returns the actual all-critical radius room `r₀ < ρ ≤ r'`, `ρ² ≤ 2ε`.
  - **On the band.** On `g⁻¹' Ioo a₂ b₂`, `μ` is smooth, `0 ≤ μ ≤ 1`, and `dμ(V) = 0`.
  - **Values.** `μ = 0` / `1` on the actual `ρ`-balls and on the whole `F.throughBall`s, for IN-BAND critical points
    only.
  - **Boundary.** The native physical boundary is in the zero set, so `μ` is eventually `0` at boundary points with
    `g` in the band. `hint` and `F.thick_subset_interior` give the disjointness from `K₁`.
  - **Proof.** The reference case analysis over out-of-band critical points uses `hsep` together with the native
    flow-level bounds `F.f_flow_le`, `F.sub_le_f_flow`, `F.le_f_flow_of_nonpos` and `F.f_flow_le_sub_of_nonpos`.

It still depends on the actual band-qualified no-common-orbit input. It does NOT lower or cancel critical points, and
does NOT prove admissible Morse data, collars, Whitney/DET, a product or Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CutoffRadius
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

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:363-383`: the height on an actual chart ball of radius `r ≤ R`. -/
theorem band_chart_level_of_lt {D : GradientLikeStrip fiveModel g a b crit} {p : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} {r : ℝ} (hr : r ≤ (D.chart p hp).R) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r}) :
    g x ∈ Icc (g p - r ^ 2 / 2) (g p + r ^ 2 / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : morseNorm 5 y ≤ r := le_of_lt hy
  rw [(D.chart p hp).hnorm y (hy'.trans hr), morseNormalForm_split]
  have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y
  have h2 := sq_nonneg ‖negPart (D.chart p hp).hk y‖
  have h3 := sq_nonneg ‖posPart (D.chart p hp).hk y‖
  have h4 : morseNorm 5 y ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy' 2
  constructor <;> linarith

/-- **The actual native BAND-aware trajectory cutoff with retained radius room** (native port of reference
`Isolate.lean:554` `exists_trajectoryCutoff'`). -/
theorem exists_native_band_trajectoryCutoff_with_radius [SigmaCompactSpace (CappedCylinder (U:Set P))]
    (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {D : GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {a₂ b₂ : ℝ} (ha₂ : a ≤ a₂) (hb₂ : b₂ ≤ b) (P₀ P₁ : Set (CappedCylinder (U:Set P)))
    (hP : ∀ p ∈ crit, g p ∈ Ioo a₂ b₂ → p ∈ P₀ ∨ p ∈ P₁)
    (hdisj : ∀ p, p ∈ P₀ → p ∈ P₁ → False) {c ε : ℝ} (hc : c ∈ Ioo a₂ b₂) (hε : 0 < ε)
    (hεr : ∀ p hp, (D.chart p hp).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm p hp ^ 2)
    (hsep : ∀ p ∈ crit, g p ∉ Ioo a₂ b₂ → g p + ε ≤ a₂ ∨ b₂ ≤ g p - ε)
    (hcε : ∀ p ∈ crit, g p ∈ Ioo a₂ b₂ → (g p < c → g p + ε < c) ∧ (c < g p → c < g p - ε))
    (hcne : ∀ p ∈ crit, g p ∈ Ioo a₂ b₂ → g p ≠ c)
    (r' : ∀ p ∈ crit, ℝ) (hr' : ∀ p hp, (D.chart p hp).r₀ < r' p hp)
    (hnocommon : ∀ p hp q hq, p ∈ P₀ → q ∈ P₁ → g p ∈ Ioo a₂ b₂ → g q ∈ Ioo a₂ b₂ →
      ∀ x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r' p hp}, ∀ t,
        F.flow t x ∉ (D.chart q hq).χ '' {y | morseNorm 5 y < r' q hq}) :
    ∃ μ : (CappedCylinder (U:Set P)) → ℝ, ∃ ρ : ∀ p ∈ crit, ℝ,
      (∀ p hp, (D.chart p hp).r₀ < ρ p hp ∧ ρ p hp ≤ r' p hp ∧ ρ p hp ^ 2 ≤ 2 * ε) ∧
      ContMDiffOn fiveModel 𝓘(ℝ, ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂) ∧ (∀ x, μ x ∈ Icc 0 1) ∧
      (∀ x ∈ g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ, ℝ) μ x) (D.V x) = 0) ∧
      (∀ p hp, p ∈ P₀ → g p ∈ Ioo a₂ b₂ →
        ∀ x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < ρ p hp}, μ x = 0) ∧
      (∀ p hp, p ∈ P₁ → g p ∈ Ioo a₂ b₂ →
        ∀ x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < ρ p hp}, μ x = 1) ∧
      (∀ x ∈ nativeModel.boundary (CappedCylinder (U:Set P)), g x ∈ Ioo a₂ b₂ →
        ∀ᶠ y in 𝓝 x, μ y = 0) ∧
      (∀ p hp, p ∈ P₀ → g p ∈ Ioo a₂ b₂ → ∀ x ∈ F.throughBall p hp (ρ p hp) c, μ x = 0) ∧
      (∀ p hp, p ∈ P₁ → g p ∈ Ioo a₂ b₂ → ∀ x ∈ F.throughBall p hp (ρ p hp) c, μ x = 1) := by
  classical
  have : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := fiveModel.locallyCompactSpace
  have : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (CappedCylinder (U:Set P))
  have : NormalSpace (CappedCylinder (U:Set P)) := inferInstance
  have hfc : Continuous g := hf.continuous
  have hcab : c ∈ Ioo a b := ⟨ha₂.trans_lt hc.1, hc.2.trans_le hb₂⟩
  have hcI : c ∈ Icc a b := ⟨hcab.1.le, hcab.2.le⟩
  have hr₀ε : ∀ p hp, (D.chart p hp).r₀ ^ 2 ≤ 2 * ε := fun p hp => (hεr p hp).1.le
  have h3R : ∀ p hp, 3 * ε ≤ (D.chart p hp).R ^ 2 := fun p hp => by
    have h1 := (hεr p hp).2
    have h2 : D.rm p hp ^ 2 ≤ (D.chart p hp).R ^ 2 :=
      pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2
    linarith
  have h6 : ∀ p hp, 6 * ε < D.rm p hp ^ 2 := fun p hp => by linarith [(hεr p hp).2]
  have hsmall : ∀ p hp, ∀ y ∈ D.smallBall p hp, |g y - g p| < ε := by
    intro p hp y hy
    have h1 := band_chart_level_of_lt (r := (D.chart p hp).r₀) (D.r₀_lt_R p hp).le hy
    rw [abs_sub_lt_iff]
    constructor <;> linarith [h1.1, h1.2, (hεr p hp).1]
  have hcU : ∀ p hp, ∀ y ∈ D.smallBall p hp, g y ≠ c := by
    intro p hp y hy hyc
    have h1 := hsmall p hp y hy
    rw [hyc, abs_lt] at h1
    by_cases hp' : g p ∈ Ioo a₂ b₂
    · obtain ⟨h2, h3⟩ := hcε p hp hp'
      rcases lt_trichotomy (g p) c with h | h | h
      · linarith [h2 h, h1.1, h1.2]
      · exact hcne p hp hp' h
      · linarith [h3 h, h1.1, h1.2]
    · rcases hsep p hp hp' with h | h
      · linarith [hc.1, h1.1, h1.2]
      · linarith [hc.2, h1.1, h1.2]
  have hcε' : ∀ p (_ : p ∈ crit), (g p < c → g p + ε < c) ∧ (c < g p → c < g p - ε) := by
    intro p hp
    by_cases hp' : g p ∈ Ioo a₂ b₂
    · exact hcε p hp hp'
    · rcases hsep p hp hp' with h | h
      · exact ⟨fun _ => by linarith [hc.1], fun h' => by linarith [hc.1]⟩
      · exact ⟨fun h' => by linarith [hc.2], fun _ => by linarith [hc.2]⟩
  set K₀ : Set (CappedCylinder (U:Set P)) := ⋃ q : {q // q ∈ crit}, ⋃ (_ : q.1 ∈ P₀ ∧ g q.1 ∈ Ioo a₂ b₂),
    F.thick q.1 q.2 ε c (D.chart q.1 q.2).r₀ with hK₀
  set K₁ : Set (CappedCylinder (U:Set P)) := ⋃ q : {q // q ∈ crit}, ⋃ (_ : q.1 ∈ P₁ ∧ g q.1 ∈ Ioo a₂ b₂),
    F.thick q.1 q.2 ε c (D.chart q.1 q.2).r₀ with hK₁
  have hK₀c : IsCompact K₀ := isCompact_iUnion fun q => isCompact_iUnion fun _ =>
    F.isCompact_thick q.1 q.2 hε (hr₀ε q.1 q.2) (h3R q.1 q.2) c
  have hK₁c : IsCompact K₁ := isCompact_iUnion fun q => isCompact_iUnion fun _ =>
    F.isCompact_thick q.1 q.2 hε (hr₀ε q.1 q.2) (h3R q.1 q.2) c
  have hKdisj : Disjoint K₀ K₁ := by
    rw [Set.disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨p', hx₀⟩ := mem_iUnion.mp hx₀
    obtain ⟨⟨hpP, hpI⟩, hxp⟩ := mem_iUnion.mp hx₀
    obtain ⟨q', hx₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨⟨hqP, hqI⟩, hxq⟩ := mem_iUnion.mp hx₁
    let p := p'.val
    let hp := p'.property
    let q := q'.val
    let hq := q'.property
    obtain ⟨t, ht⟩ := F.exists_flow_mem_closedSmallBall_of_mem_thick hf hp hε
      (hεr p hp).1 (hεr p hp).2 hxp
    obtain ⟨t', ht'⟩ := F.exists_flow_mem_closedSmallBall_of_mem_thick hf hq hε
      (hεr q hq).1 (hεr q hq).2 hxq
    have hmemp : F.flow t x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r' p hp} :=
      image_mono (fun y (hy : morseNorm 5 y ≤ _) => lt_of_le_of_lt hy (hr' p hp)) ht
    have hmemq : F.flow t' x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y < r' q hq} :=
      image_mono (fun y (hy : morseNorm 5 y ≤ _) => lt_of_le_of_lt hy (hr' q hq)) ht'
    refine hnocommon p hp q hq hpP hqP hpI hqI _ hmemp (t' - t) ?_
    rw [F.add, add_sub_cancel]
    exact hmemq
  have hBdyK₁ : Disjoint (nativeModel.boundary (CappedCylinder (U:Set P))) K₁ := by
    apply Set.disjoint_left.mpr
    intro x hx hxK
    obtain ⟨p', hxK⟩ := mem_iUnion.mp hxK
    obtain ⟨-, hxp⟩ := mem_iUnion.mp hxK
    let p := p'.val
    let hp := p'.property
    have hi := F.thick_subset_interior hint p hp hε (hr₀ε p hp) (h3R p hp) c hxp
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hx
  have hzeroClosed : IsClosed (K₀∪nativeModel.boundary (CappedCylinder (U:Set P))) :=
    hK₀c.isClosed.union (nativeModel.isClosed_boundary (n:=∞) (by simp))
  obtain ⟨ν, hν0, hν1, hν01⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed fiveModel (n := ⊤) hzeroClosed hK₁c.isClosed
      (disjoint_union_left.mpr ⟨hKdisj,hBdyK₁⟩)
  obtain ⟨N₀, hN₀, hKN₀, hνN₀⟩ := eventually_nhdsSet_iff_exists.1 hν0
  have hK₀N₀ : K₀⊆N₀ := fun x hx=>hKN₀ (Or.inl hx)
  obtain ⟨N₁, hN₁, hKN₁, hνN₁⟩ := eventually_nhdsSet_iff_exists.1 hν1
  have hρ : ∀ p hp, ∃ ρ : ℝ, (D.chart p hp).r₀ < ρ ∧ ρ ≤ r' p hp ∧ ρ ^ 2 ≤ 2 * ε ∧
      (p ∈ P₀ → g p ∈ Ioo a₂ b₂ → F.thick p hp ε c ρ ⊆ N₀) ∧
      (p ∈ P₁ → g p ∈ Ioo a₂ b₂ → F.thick p hp ε c ρ ⊆ N₁) := by
    intro p hp
    set r₁ := min (r' p hp) (Real.sqrt (2 * ε)) with hr₁
    have hr₀r₁ : (D.chart p hp).r₀ < r₁ := by
      refine lt_min (hr' p hp) ?_
      exact (Real.lt_sqrt (D.chart p hp).hr₀.le).2 (hεr p hp).1
    have hr₁sq : r₁ ^ 2 ≤ 2 * ε := by
      have h1 : r₁ ≤ Real.sqrt (2 * ε) := min_le_right _ _
      have h2 : 0 ≤ r₁ := (D.chart p hp).hr₀.le.trans hr₀r₁.le
      calc r₁ ^ 2 ≤ Real.sqrt (2 * ε) ^ 2 := pow_le_pow_left₀ h2 h1 2
        _ = 2 * ε := Real.sq_sqrt (by positivity)
    by_cases hpI : g p ∈ Ioo a₂ b₂
    · set O : Set (CappedCylinder (U:Set P)) := if p ∈ P₀ then N₀ else N₁ with hO
      have hOopen : IsOpen O := by
        rw [hO]; split_ifs
        · exact hN₀
        · exact hN₁
      have hsub : F.thick p hp ε c (D.chart p hp).r₀ ⊆ O := by
        rw [hO]
        split_ifs with hpP
        · refine subset_trans ?_ hK₀N₀
          exact subset_iUnion₂_of_subset (⟨p, hp⟩ : {q // q ∈ crit}) ⟨hpP, hpI⟩ subset_rfl
        · have hpP' : p ∈ P₁ := (hP p hp hpI).resolve_left hpP
          refine subset_trans ?_ hKN₁
          exact subset_iUnion₂_of_subset (⟨p, hp⟩ : {q // q ∈ crit}) ⟨hpP', hpI⟩ subset_rfl
      obtain ⟨ρ, hρ, hρO⟩ := F.exists_thick_subset p hp hε (D.chart p hp).hr₀.le hr₀r₁ hr₁sq
        (h3R p hp) c hOopen hsub
      have hρ0 : 0 ≤ ρ := (D.chart p hp).hr₀.le.trans hρ.1.le
      refine ⟨ρ, hρ.1, hρ.2.trans (min_le_left _ _), (pow_le_pow_left₀ hρ0 hρ.2 2).trans hr₁sq,
        fun hpP _ => ?_, fun hpP _ => ?_⟩
      · rw [hO, ite_eq_left hpP] at hρO; exact hρO
      · have hpP' : p ∉ P₀ := fun h => hdisj p h hpP
        rw [hO, ite_eq_right hpP'] at hρO; exact hρO
    · exact ⟨r₁, hr₀r₁, min_le_left _ _, hr₁sq, fun _ h => absurd h hpI, fun _ h => absurd h hpI⟩
  choose ρ hρ₀ hρr' hρε hρN₀ hρN₁ using hρ
  have hρR' : ∀ p hp, ρ p hp ≤ (D.chart p hp).R' := fun p hp => by
    have h1 : ρ p hp ^ 2 < D.rm p hp ^ 2 := by linarith [hρε p hp, (hεr p hp).2]
    have h2 : ρ p hp < D.rm p hp :=
      lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le h1
    exact (h2.trans (D.rm_lt_R' p hp)).le
  have hρR : ∀ p hp, ρ p hp ≤ (D.chart p hp).R := fun p hp => by
    have h1 : ρ p hp ^ 2 < D.rm p hp ^ 2 := by linarith [hρε p hp, (hεr p hp).2]
    have h2 : ρ p hp < D.rm p hp :=
      lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le h1
    exact (h2.trans_le (D.hrm p hp).2).le
  set A₀ : Set (CappedCylinder (U:Set P)) := ⋃ q : {q // q ∈ crit}, ⋃ (_ : q.1 ∈ P₀ ∧ g q.1 ∈ Ioo a₂ b₂),
    F.throughBall q.1 q.2 (ρ q.1 q.2) c with hA₀
  set A₁ : Set (CappedCylinder (U:Set P)) := ⋃ q : {q // q ∈ crit}, ⋃ (_ : q.1 ∈ P₁ ∧ g q.1 ∈ Ioo a₂ b₂),
    F.throughBall q.1 q.2 (ρ q.1 q.2) c with hA₁
  have hA₀open : IsOpen A₀ := isOpen_iUnion fun q => isOpen_iUnion fun _ =>
    F.isOpen_throughBall hfc q.1 q.2 (hρR' q.1 q.2) c
  have hA₁open : IsOpen A₁ := isOpen_iUnion fun q => isOpen_iUnion fun _ =>
    F.isOpen_throughBall hfc q.1 q.2 (hρR' q.1 q.2) c
  have hΩopen : IsOpen (F.regularFlowDomain c) := F.isOpen_regularFlowDomain hfc c
  have hmemA₀ : ∀ x, x ∈ A₀ ↔ ∃ p hp, (p ∈ P₀ ∧ g p ∈ Ioo a₂ b₂) ∧
      x ∈ F.throughBall p hp (ρ p hp) c := fun x => by
    simp only [hA₀, mem_iUnion, Subtype.exists, exists_prop]
  have hmemA₁ : ∀ x, x ∈ A₁ ↔ ∃ p hp, (p ∈ P₁ ∧ g p ∈ Ioo a₂ b₂) ∧
      x ∈ F.throughBall p hp (ρ p hp) c := fun x => by
    simp only [hA₁, mem_iUnion, Subtype.exists, exists_prop]
  have hA01 : ∀ x, x ∈ A₀ → x ∈ A₁ → False := by
    intro x hx₀ hx₁
    obtain ⟨p, hp, ⟨hpP, hpI⟩, -, s, -, hs⟩ := (hmemA₀ x).1 hx₀
    obtain ⟨q, hq, ⟨hqP, hqI⟩, -, s', -, hs'⟩ := (hmemA₁ x).1 hx₁
    have hmemp : F.flow s x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r' p hp} :=
      image_mono (fun y (hy : morseNorm 5 y < _) => lt_of_lt_of_le hy (hρr' p hp)) hs
    have hmemq : F.flow s' x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y < r' q hq} :=
      image_mono (fun y (hy : morseNorm 5 y < _) => lt_of_lt_of_le hy (hρr' q hq)) hs'
    refine hnocommon p hp q hq hpP hqP hpI hqI _ hmemp (s' - s) ?_
    rw [F.add, add_sub_cancel]
    exact hmemq
  have hΩA₀ : ∀ x, x ∈ F.regularFlowDomain c → x ∈ A₀ → ν (F.π c x) = 0 := by
    intro x hx hx₀
    obtain ⟨p, hp, ⟨hpP, hpI⟩, hmem⟩ := (hmemA₀ x).1 hx₀
    exact hνN₀ _ (hρN₀ p hp hpP hpI (F.π_mem_thick hf hp hε (hρε p hp) (h6 p hp) hcI
      (hcU p hp) (hcε' p hp) hx hmem))
  have hΩA₁ : ∀ x, x ∈ F.regularFlowDomain c → x ∈ A₁ → ν (F.π c x) = 1 := by
    intro x hx hx₁
    obtain ⟨p, hp, ⟨hpP, hpI⟩, hmem⟩ := (hmemA₁ x).1 hx₁
    exact hνN₁ _ (hρN₁ p hp hpP hpI (F.π_mem_thick hf hp hε (hρε p hp) (h6 p hp) hcI
      (hcU p hp) (hcε' p hp) hx hmem))
  set μ : (CappedCylinder (U:Set P)) → ℝ := fun x => if x ∈ A₀ then 0 else if x ∈ A₁ then 1 else
    if x ∈ F.regularFlowDomain c then ν (F.π c x) else 0 with hμ
  have hμA₀ : ∀ x ∈ A₀, μ x = 0 := fun x hx => by simp only [hμ, ite_eq_left hx]
  have hμA₁ : ∀ x ∈ A₁, μ x = 1 := fun x hx => by
    have hx₀ : x ∉ A₀ := fun h => hA01 x h hx
    simp only [hμ, ite_eq_right hx₀, ite_eq_left hx]
  have hμΩ : ∀ x ∈ F.regularFlowDomain c, μ x = ν (F.π c x) := fun x hx => by
    by_cases hx₀ : x ∈ A₀
    · rw [hμA₀ x hx₀, hΩA₀ x hx hx₀]
    by_cases hx₁ : x ∈ A₁
    · rw [hμA₁ x hx₁, hΩA₁ x hx hx₁]
    simp only [hμ, ite_eq_right hx₀, ite_eq_right hx₁, ite_eq_left hx]
  have hcover : ∀ x ∈ g ⁻¹' Ioo a₂ b₂, x ∈ A₀ ∨ x ∈ A₁ ∨ x ∈ F.regularFlowDomain c := by
    intro x hx
    have hxab : g x ∈ Ioo a b := ⟨ha₂.trans_lt hx.1, hx.2.trans_le hb₂⟩
    rcases F.mem_regularFlowDomain_or_exists_throughBall ρ hρ₀ hxab with h | ⟨p, hp, hmem⟩
    · exact Or.inr (Or.inr h)
    · have hpI : g p ∈ Ioo a₂ b₂ := by
        obtain ⟨-, s, hs, hsmem⟩ := hmem
        have hlev : g (F.flow s x) ∈ Icc (g p - ρ p hp ^ 2 / 2) (g p + ρ p hp ^ 2 / 2) :=
          band_chart_level_of_lt (hρR p hp) hsmem
        have hρε' : ρ p hp ^ 2 / 2 ≤ ε := by linarith [hρε p hp]
        have hbetween : g (F.flow s x) ∈ Ioo a₂ b₂ := by
          rw [mem_uIcc] at hs
          rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
          · have h1 := F.f_flow_le hf x hs1
            have h2 := F.sub_le_f_flow hf x hs1
            exact ⟨by linarith [hc.1], by linarith [hx.2]⟩
          · have h1 := F.le_f_flow_of_nonpos hf x hs2
            have h2 := F.f_flow_le_sub_of_nonpos hf x hs2
            exact ⟨by linarith [hx.1], by linarith [hc.2]⟩
        by_contra hnot
        rcases hsep p hp hnot with h | h
        · linarith [hlev.2, hbetween.1]
        · linarith [hlev.1, hbetween.2]
      rcases hP p hp hpI with hpP | hpP
      · exact Or.inl ((hmemA₀ x).2 ⟨p, hp, ⟨hpP, hpI⟩, hmem⟩)
      · exact Or.inr (Or.inl ((hmemA₁ x).2 ⟨p, hp, ⟨hpP, hpI⟩, hmem⟩))
  have hνπ : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ (fun x => ν (F.π c x)) :=
    ν.contMDiff.comp (F.contMDiff_π hf c)
  have hsmooth : ∀ x ∈ g ⁻¹' Ioo a₂ b₂, ContMDiffAt fiveModel 𝓘(ℝ, ℝ) ∞ μ x := by
    intro x hx
    rcases hcover x hx with hx₀ | hx₁ | hxΩ
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hA₀open.mem_nhds hx₀] with y hy
      exact hμA₀ y hy
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hA₁open.mem_nhds hx₁] with y hy
      exact hμA₁ y hy
    · refine (hνπ x).congr_of_eventuallyEq ?_
      filter_upwards [hΩopen.mem_nhds hxΩ] with y hy
      exact hμΩ y hy
  refine ⟨μ, ρ, fun p hp => ⟨hρ₀ p hp, hρr' p hp, hρε p hp⟩,
    fun x hx => (hsmooth x hx).contMDiffWithinAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hμ]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hν01 _
    · exact ⟨le_rfl, zero_le_one⟩
  · intro x hx
    refine F.mfderiv_V_eq_zero_of_eventually_const
      ((hsmooth x hx).mdifferentiableAt (by simp)) ?_
    have hflow0 : ∀ O : Set (CappedCylinder (U:Set P)), IsOpen O → x ∈ O →
        ∀ᶠ s in 𝓝 (0 : ℝ), F.flow s x ∈ O := by
      intro O hO hxO
      have : {s : ℝ | F.flow s x ∈ O} ∈ 𝓝 (0 : ℝ) :=
        (F.continuous_flow_curve x).continuousAt.preimage_mem_nhds
          (by rw [F.flow_zero]; exact hO.mem_nhds hxO)
      exact this
    rcases hcover x hx with hx₀ | hx₁ | hxΩ
    · filter_upwards [hflow0 A₀ hA₀open hx₀] with s hs
      rw [hμA₀ _ hs, hμA₀ x hx₀]
    · filter_upwards [hflow0 A₁ hA₁open hx₁] with s hs
      rw [hμA₁ _ hs, hμA₁ x hx₁]
    · filter_upwards [hflow0 (F.regularFlowDomain c) hΩopen hxΩ] with s hs
      rw [hμΩ _ hs, hμΩ x hxΩ, F.π_flow hf hcI hcU hxΩ hs]
  · intro p hp hpP hpI x hx
    exact hμA₀ x ((hmemA₀ x).2 ⟨p, hp, ⟨hpP, hpI⟩, F.mem_throughBall_of_mem_ball p hp (hρR' p hp) hx⟩)
  · intro p hp hpP hpI x hx
    exact hμA₁ x ((hmemA₁ x).2 ⟨p, hp, ⟨hpP, hpI⟩, F.mem_throughBall_of_mem_ball p hp (hρR' p hp) hx⟩)
  · intro x hx hxg
    have hxab : g x ∈ Ioo a b := ⟨ha₂.trans_lt hxg.1, hxg.2.trans_le hb₂⟩
    have hxΩ := F.boundary_mem_regularFlowDomain hint hx hxab (c:=c)
    have hπN : F.π c x∈N₀ := hKN₀ (Or.inr (F.π_mem_boundary hx c))
    filter_upwards [hΩopen.mem_nhds hxΩ,
      (F.continuous_π hf c).continuousAt.preimage_mem_nhds (hN₀.mem_nhds hπN)] with y hyΩ hyN
    rw [hμΩ y hyΩ]
    exact hνN₀ (F.π c y) hyN
  · intro p hp hpP hpI x hx
    exact hμA₀ x ((hmemA₀ x).2 ⟨p, hp, ⟨hpP, hpI⟩, hx⟩)
  · intro p hp hpP hpI x hx
    exact hμA₁ x ((hmemA₁ x).2 ⟨p, hp, ⟨hpP, hpI⟩, hx⟩)

end Poincare4D.NativeRelativeCriticalSwap.CutoffRadius
