# Actual DS186 first-run diagnostic outputs; not new proofs

## Probe API types

dev/Probe1.lean:4:5: error: unknown namespace `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets`
dev/Probe1.lean:5:8: error(lean.unknownIdentifier): Unknown identifier `MorseNormalChart.contMDiff_push`
dev/Probe1.lean:6:8: error(lean.unknownIdentifier): Unknown identifier `MorseNormalChart.support_push_subset`
dev/Probe1.lean:7:8: error(lean.unknownIdentifier): Unknown identifier `MorseNormalChart.push_eq_zero_of_notMem_image`
dev/Probe1.lean:8:8: error(lean.unknownIdentifier): Unknown identifier `MorseNormalChart.pullback_push`
dev/Probe1.lean:9:8: error(lean.unknownIdentifier): Unknown identifier `GradientLikeStrip.model`
dev/Probe1.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `GradientLikeStrip.disjoint`
@DifferentialGeometry.Topology.CancelModel.pPerturbationField : {n : ℕ} →
  ℝ → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ
@DifferentialGeometry.Topology.CancelModel.qPerturbationField : {n k : ℕ} →
  k ≤ n → k = 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → Fin n → ℝ
@DifferentialGeometry.Topology.CancelModel.pPerturbationField_add_model_ne_zero_of_le : ∀ {n : ℕ} {δ τ : ℝ}
  {e₁ : Fin n → ℝ} {ρa ρb m r₀ : ℝ},
  0 < r₀ →
    DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n e₁ = 1 →
      0 < δ →
        0 ≤ ρa →
          ρa < ρb →
            (∀ (y : Fin n → ℝ),
                DifferentialGeometry.Topology.ModelField.theta r₀ y *
                    DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y <
                  m) →
              ∀ {y : Fin n → ℝ},
                DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ ρa →
                  DifferentialGeometry.Topology.ModelField.modelField 0 r₀ y +
                      DifferentialGeometry.Topology.CancelModel.pPerturbationField m δ τ ρa ρb e₁ y ≠
                    0
@DifferentialGeometry.Topology.CancelModel.qPerturbationField_add_model_ne_zero : ∀ {n k : ℕ} (hk : k ≤ n) (hk1 : k = 1)
  {δ τ σ ua ub m r₀ : ℝ},
  0 < r₀ →
    σ = 1 ∨ σ = -1 →
      0 < δ →
        0 ≤ ua →
          ua < ub →
            (∀ (y : Fin n → ℝ),
                DifferentialGeometry.Topology.ModelField.theta r₀ y *
                    DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y <
                  m) →
              ∀ {y : Fin n → ℝ},
                DifferentialGeometry.Topology.Morse.CellAttachment.posPart hk y ≠ 0 ∨
                    σ * DifferentialGeometry.Topology.CancelModel.uq hk hk1 y ≤ 0 ∨
                      DifferentialGeometry.Topology.CancelModel.ψq hk hk1 ua ub y = 1 →
                  DifferentialGeometry.Topology.ModelField.modelField k r₀ y +
                      DifferentialGeometry.Topology.CancelModel.qPerturbationField hk hk1 δ τ σ m ua ub y ≠
                    0
@Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior.morseNormalChart_ball_interior : ∀ {P : Type}
  [inst : TopologicalSpace P] [inst_1 : ChartedSpace Poincare4D.Euclidean4 P] {U : TopologicalSpace.Opens P}
  {g : ↑(Poincare4D.ProperCobordism.CappedCylinder ↑U) → ℝ} {p : ↑(Poincare4D.ProperCobordism.CappedCylinder ↑U)}
  (d : DifferentialGeometry.Topology.MorseNormalChart Poincare4D.ProperMorseHandleCharts.fiveModel g p)
  {x : ↑(Poincare4D.ProperCobordism.CappedCylinder ↑U)},
  x ∈ ↑d.χ '' Metric.ball 0 d.R' → Poincare4D.NativeComparisonTransport.nativeModel.IsInteriorPoint x
dev/Probe1.lean:16:8: error(lean.unknownIdentifier): Unknown identifier `nativeCancelPushTarget`


EXIT 1


## Probe API with target import

@DifferentialGeometry.Topology.MorseNormalChart.contMDiff_push : ∀ {n : ℕ} {H : Type u_1} [inst : TopologicalSpace H]
  {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  {f : M → ℝ} {p : M} {d : DifferentialGeometry.Topology.MorseNormalChart I f p} [inst_3 : IsManifold I (↑⊤) M]
  [T2Space M] {Y : (Fin n → ℝ) → Fin n → ℝ},
  ContDiff ℝ (↑⊤) Y →
    ∀ {K : Set (Fin n → ℝ)},
      IsCompact K →
        K ⊆ Metric.ball 0 d.R' →
          (∀ y ∉ K, Y y = 0) → ContMDiff I (I.prod (modelWithCornersSelf ℝ (Fin n → ℝ))) ↑⊤ fun x => ⟨x, d.push Y x⟩
@DifferentialGeometry.Topology.MorseNormalChart.support_push_subset : ∀ {n : ℕ} {H : Type u_1}
  [inst : TopologicalSpace H] {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M]
  {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} {d : DifferentialGeometry.Topology.MorseNormalChart I f p}
  {Y : (Fin n → ℝ) → Fin n → ℝ} {K : Set (Fin n → ℝ)}, (∀ y ∉ K, Y y = 0) → support (d.push Y) ⊆ ↑d.χ '' K
@DifferentialGeometry.Topology.MorseNormalChart.push_eq_zero_of_notMem_image : ∀ {n : ℕ} {H : Type u_1}
  [inst : TopologicalSpace H] {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M]
  {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} {d : DifferentialGeometry.Topology.MorseNormalChart I f p}
  {Y : (Fin n → ℝ) → Fin n → ℝ} {K : Set (Fin n → ℝ)}, (∀ y ∉ K, Y y = 0) → ∀ {x : M}, x ∉ ↑d.χ '' K → d.push Y x = 0
@DifferentialGeometry.Topology.MorseNormalChart.pullback_push : ∀ {n : ℕ} {H : Type u_1} [inst : TopologicalSpace H]
  {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  {f : M → ℝ} {p : M} {d : DifferentialGeometry.Topology.MorseNormalChart I f p} (Y : (Fin n → ℝ) → Fin n → ℝ)
  {y : Fin n → ℝ}, y ∈ Metric.ball 0 d.R' → (mfderiv% ↑d.χ.symm (↑d.χ y)) (d.push Y (↑d.χ y)) = Y y
@DifferentialGeometry.Topology.GradientLikeStrip.model : ∀ {n : ℕ} {H : Type u_1} [inst : TopologicalSpace H]
  {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  [inst_3 : IsManifold I (↑⊤) M] {f : M → ℝ} {a b : ℝ} {crit : Finset M}
  (self : DifferentialGeometry.Topology.GradientLikeStrip I f a b crit) (p : M) (hp : p ∈ crit)
  (y : DifferentialGeometry.Topology.Morse.MorseModel n),
  DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y < self.rm p hp →
    (mfderiv% ↑(self.chart p hp).χ.symm (↑(self.chart p hp).χ y)) (self.V (↑(self.chart p hp).χ y)) =
      DifferentialGeometry.Topology.ModelField.modelField (self.chart p hp).k (self.chart p hp).r₀ y
@DifferentialGeometry.Topology.GradientLikeStrip.disjoint : ∀ {n : ℕ} {H : Type u_1} [inst : TopologicalSpace H]
  {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  [inst_3 : IsManifold I (↑⊤) M] {f : M → ℝ} {a b : ℝ} {crit : Finset M}
  (self : DifferentialGeometry.Topology.GradientLikeStrip I f a b crit) (p : M) (hp : p ∈ crit) (q : M) (hq : q ∈ crit),
  p ≠ q →
    Disjoint (↑(self.chart p hp).χ '' Metric.ball 0 (self.chart p hp).R')
      (↑(self.chart q hq).χ '' Metric.ball 0 (self.chart q hq).R')
@nativeCancelPushTarget : {P : Type} →
  [inst : TopologicalSpace P] →
    [inst_1 : ChartedSpace Poincare4D.Euclidean4 P] →
      [IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) (↑⊤) P] →
        {U : TopologicalSpace.Opens P} →
          {g : ↑(Poincare4D.ProperCobordism.CappedCylinder ↑U) → ℝ} → {a b : ℝ} → [_instT2 : T2Space P] → Prop
@Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets.nativeCancelSupportTarget_proof : ∀ {P : Type}
  [inst : TopologicalSpace P] [inst_1 : ChartedSpace Poincare4D.Euclidean4 P]
  [inst_2 : IsManifold (modelWithCornersSelf ℝ Poincare4D.Euclidean4) (↑⊤) P] [T2Space P] {U : TopologicalSpace.Opens P}
  {g : ↑(Poincare4D.ProperCobordism.CappedCylinder ↑U) → ℝ} {a b : ℝ},
  Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets.nativeCancelSupportTarget
@DifferentialGeometry.Topology.MorseNormalChart.push : {n : ℕ} →
  {H : Type u_1} →
    [inst : TopologicalSpace H] →
      {M : Type u_2} →
        [inst_1 : TopologicalSpace M] →
          [inst_2 : ChartedSpace H M] →
            {I : ModelWithCorners ℝ (Fin n → ℝ) H} →
              {f : M → ℝ} →
                {p : M} →
                  DifferentialGeometry.Topology.MorseNormalChart I f p →
                    ((Fin n → ℝ) → Fin n → ℝ) → (x : M) → TangentSpace I x
structure DifferentialGeometry.Topology.MorseNormalChart.{u_1, u_2} {n : ℕ} {H : Type u_1} [TopologicalSpace H]
  {M : Type u_2} [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ (Fin n → ℝ) H) (f : M → ℝ) (p : M) :
  Type u_2
number of parameters: 9
fields:
  DifferentialGeometry.Topology.MorseNormalChart.k : ℕ
  DifferentialGeometry.Topology.MorseNormalChart.hk : self.k ≤ n
  DifferentialGeometry.Topology.MorseNormalChart.hkidx : DifferentialGeometry.Topology.morseIndex I f p = self.k
  DifferentialGeometry.Topology.MorseNormalChart.χ : OpenPartialHomeomorph (Fin n → ℝ) M
  DifferentialGeometry.Topology.MorseNormalChart.R : ℝ
  DifferentialGeometry.Topology.MorseNormalChart.R' : ℝ
  DifferentialGeometry.Topology.MorseNormalChart.r₀ : ℝ
  DifferentialGeometry.Topology.MorseNormalChart.hr₀ : 0 < self.r₀
  DifferentialGeometry.Topology.MorseNormalChart.hr₀R : 4 * self.r₀ < self.R
  DifferentialGeometry.Topology.MorseNormalChart.hRR' : self.R < self.R'
  DifferentialGeometry.Topology.MorseNormalChart.hχ0 : ↑self.χ 0 = p
  DifferentialGeometry.Topology.MorseNormalChart.hball : Metric.ball 0 self.R' ⊆ self.χ.source
  DifferentialGeometry.Topology.MorseNormalChart.hsrc : ∀ (y : DifferentialGeometry.Topology.Morse.MorseModel n),
      DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ self.R → y ∈ self.χ.source
  DifferentialGeometry.Topology.MorseNormalChart.hnorm : ∀ (y : DifferentialGeometry.Topology.Morse.MorseModel n),
      DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ self.R →
        f (↑self.χ y) = DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm ⋯ (f p) y
  DifferentialGeometry.Topology.MorseNormalChart.hχ : ContMDiffOn (modelWithCornersSelf ℝ (Fin n → ℝ)) I (↑⊤) (↑self.χ)
      (Metric.ball 0 self.R')
  DifferentialGeometry.Topology.MorseNormalChart.hχsymm : ContMDiffOn I (modelWithCornersSelf ℝ (Fin n → ℝ)) (↑⊤)
      (↑self.χ.symm) (↑self.χ '' Metric.ball 0 self.R')
constructor:
  DifferentialGeometry.Topology.MorseNormalChart.mk.{u_1, u_2} {n : ℕ} {H : Type u_1} [TopologicalSpace H]
    {M : Type u_2} [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M}
    (k : ℕ) (hk : k ≤ n) (hkidx : DifferentialGeometry.Topology.morseIndex I f p = k)
    (χ : OpenPartialHomeomorph (Fin n → ℝ) M) (R R' r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀R : 4 * r₀ < R) (hRR' : R < R')
    (hχ0 : ↑χ 0 = p) (hball : Metric.ball 0 R' ⊆ χ.source)
    (hsrc :
      ∀ (y : DifferentialGeometry.Topology.Morse.MorseModel n),
        DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ R → y ∈ χ.source)
    (hnorm :
      ∀ (y : DifferentialGeometry.Topology.Morse.MorseModel n),
        DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ R →
          f (↑χ y) = DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm hk (f p) y)
    (hχ : ContMDiffOn (modelWithCornersSelf ℝ (Fin n → ℝ)) I (↑⊤) (↑χ) (Metric.ball 0 R'))
    (hχsymm : ContMDiffOn I (modelWithCornersSelf ℝ (Fin n → ℝ)) (↑⊤) (↑χ.symm) (↑χ '' Metric.ball 0 R')) :
    DifferentialGeometr

## Probe GradientLikeStrip and ends

structure DifferentialGeometry.Topology.GradientLikeStrip.{u_1, u_2} {n : ℕ} {H : Type u_1} [TopologicalSpace H]
  {M : Type u_2} [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ (Fin n → ℝ) H) [IsManifold I (↑⊤) M]
  (f : M → ℝ) (a b : ℝ) (crit : Finset M) : Type u_2
number of parameters: 12
fields:
  DifferentialGeometry.Topology.GradientLikeStrip.V : (x : M) → TangentSpace I x
  DifferentialGeometry.Topology.GradientLikeStrip.smooth : ContMDiff I (I.prod (modelWithCornersSelf ℝ (Fin n → ℝ))) ↑⊤
      fun x => ⟨x, self.V x⟩
  DifferentialGeometry.Topology.GradientLikeStrip.compact : IsCompact (tsupport self.V)
  DifferentialGeometry.Topology.GradientLikeStrip.rate : ∀ (x : M),
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (self.V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (self.V x)) ≤ 0
  DifferentialGeometry.Topology.GradientLikeStrip.chart : (p : M) →
      p ∈ crit → DifferentialGeometry.Topology.MorseNormalChart I f p
  DifferentialGeometry.Topology.GradientLikeStrip.disjoint : ∀ (p : M) (hp : p ∈ crit) (q : M) (hq : q ∈ crit),
      p ≠ q →
        Disjoint (↑(self.chart p hp).χ '' Metric.ball 0 (self.chart p hp).R')
          (↑(self.chart q hq).χ '' Metric.ball 0 (self.chart q hq).R')
  DifferentialGeometry.Topology.GradientLikeStrip.inStrip : ∀ (p : M) (hp : p ∈ crit),
      ↑(self.chart p hp).χ '' Metric.ball 0 (self.chart p hp).R' ⊆ f ⁻¹' Ioo a b
  DifferentialGeometry.Topology.GradientLikeStrip.unit : ∀ x ∈ f ⁻¹' Icc a b,
      (∀ (p : M) (hp : p ∈ crit),
          x ∉
            ↑(self.chart p hp).χ ''
              {y | DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y < (self.chart p hp).r₀}) →
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (self.V x)) = -1
  DifferentialGeometry.Topology.GradientLikeStrip.neg : ∀ x ∈ f ⁻¹' Icc a b,
      x ∉ crit → (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (self.V x)) < 0
  DifferentialGeometry.Topology.GradientLikeStrip.rm : (p : M) → p ∈ crit → ℝ
  DifferentialGeometry.Topology.GradientLikeStrip.hrm : ∀ (p : M) (hp : p ∈ crit),
      2 * (self.chart p hp).r₀ < self.rm p hp ∧ self.rm p hp ≤ (self.chart p hp).R
  DifferentialGeometry.Topology.GradientLikeStrip.model : ∀ (p : M) (hp : p ∈ crit)
      (y : DifferentialGeometry.Topology.Morse.MorseModel n),
      DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y < self.rm p hp →
        (mfderiv% ↑(self.chart p hp).χ.symm (↑(self.chart p hp).χ y)) (self.V (↑(self.chart p hp).χ y)) =
          DifferentialGeometry.Topology.ModelField.modelField (self.chart p hp).k (self.chart p hp).r₀ y
constructor:
  DifferentialGeometry.Topology.GradientLikeStrip.mk.{u_1, u_2} {n : ℕ} {H : Type u_1} [TopologicalSpace H]
    {M : Type u_2} [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I (↑⊤) M]
    {f : M → ℝ} {a b : ℝ} {crit : Finset M} (V : (x : M) → TangentSpace I x)
    (smooth : ContMDiff I (I.prod (modelWithCornersSelf ℝ (Fin n → ℝ))) ↑⊤ fun x => ⟨x, V x⟩)
    (compact : IsCompact (tsupport V))
    (rate :
      ∀ (x : M),
        -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (V x)) ∧
          (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (V x)) ≤ 0)
    (chart : (p : M) → p ∈ crit → DifferentialGeometry.Topology.MorseNormalChart I f p)
    (disjoint :
      ∀ (p : M) (hp : p ∈ crit) (q : M) (hq : q ∈ crit),
        p ≠ q →
          Disjoint (↑(chart p hp).χ '' Metric.ball 0 (chart p hp).R')
            (↑(chart q hq).χ '' Metric.ball 0 (chart q hq).R'))
    (inStrip : ∀ (p : M) (hp : p ∈ crit), ↑(chart p hp).χ '' Metric.ball 0 (chart p hp).R' ⊆ f ⁻¹' Ioo a b)
    (unit :
      ∀ x ∈ f ⁻¹' Icc a b,
        (∀ (p : M) (hp : p ∈ crit),
            x ∉
              ↑(chart p hp).χ ''
                {y | DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y < (chart p hp).r₀}) →
          (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (V x)) = -1)
    (neg : ∀ x ∈ f ⁻¹' Icc a b, x ∉ crit → (NormedSpace.fromTangentSpace (f x)) ((mfderiv% f x) (V x)) < 0)
    (rm : (p : M) → p ∈ crit → ℝ)
    (hrm : ∀ (p : M) (hp : p ∈ crit), 2 * (chart p hp).r₀ < rm p hp ∧ rm p hp ≤ (chart p hp).R)
    (model :
      ∀ (p : M) (hp : p ∈ crit) (y : DifferentialGeometry.Topology.Morse.MorseModel n),
        DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y < rm p hp →
          (mfderiv% ↑(chart p hp).χ.symm (↑(chart p hp).χ y)) (V (↑(chart p hp).χ y)) =
            DifferentialGeometry.Topology.ModelField.modelField (chart p hp).k (chart p hp).r₀ y) :
    DifferentialGeometry.Topology.GradientLikeStrip I f a b crit
dev/Probe2.lean:4:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.bottom`
dev/Probe2.lean:5:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.top`
dev/Probe2.lean:6:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.bottom_apply`
dev/Probe2.lean:7:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.top_apply`
dev/Probe2.lean:8:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.isInteriorPoint_iff`
dev/Probe2.lean:9:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.not_isInteriorPoint_bottom`
dev/Probe2.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.bottom_not_isInteriorPoint`
dev/Probe2.lean:11:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.not_isInteriorPoint_of_mem_range_bottom`
dev/Probe2.lean:12:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.mem_range_bottom`
dev/Probe2.lean:13:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.mem_range_top`
@Poincare4D.ProperCobordism.bottom : {X : Type u_1} →
  [inst : TopologicalSpace X] → (U : Set X) → C(X, ↑(Poincare4D.ProperCobordism.CappedCylinder U))
@Poincare4D.ProperCobordism.top : {X : Type u_1} →
  [inst : TopologicalSpace X] → (U : Set X) → C(↑U, ↑(Poincare4D.ProperCobordism.CappedCylinder U))
Poincare4D.NativeComparisonTransport.nativeModel : ModelWithCorners ℝ (Poincare4D.Euclidean4 × EuclideanSpace ℝ (Fin 1))
  (ModelProd Poincare4D.Euclidean4 (EuclideanHalfSpace 1))
@[reducible] def Poincare4D.NativeComparisonTransport.nativeModel : ModelWithCorners ℝ
  (Poincare4D.Euclidean4 × EuclideanSpace ℝ (Fin 1)) (ModelProd Poincare4D.Euclidean4 (EuclideanHalfSpace 1)) :=
(modelWithCornersSelf ℝ Poincare4D.Euclidean4).prod (modelWithCornersEuclideanHalfSpace 1)


EXIT 1


## Probe ProperCobordism bottom/top

def Poincare4D.ProperCobordism.CappedCylinder.{u} : {X : Type u} → Set X → Set (X × ↑unitInterval) :=
fun {X} U => {z | z.2 < 1 ∨ z.1 ∈ U}
def Poincare4D.ProperCobordism.bottom.{u} : {X : Type u} →
  [inst : TopologicalSpace X] → (U : Set X) → C(X, ↑(Poincare4D.ProperCobordism.CappedCylinder U)) :=
fun {X} [TopologicalSpace X] U => { toFun := fun x => ⟨(x, 0), ⋯⟩, continuous_toFun := ⋯ }
def Poincare4D.ProperCobordism.top.{u} : {X : Type u} →
  [inst : TopologicalSpace X] → (U : Set X) → C(↑U, ↑(Poincare4D.ProperCobordism.CappedCylinder U)) :=
fun {X} [TopologicalSpace X] U => { toFun := fun x => ⟨(↑x, 1), ⋯⟩, continuous_toFun := ⋯ }
dev/Probe3.lean:6:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.bottom_apply`
dev/Probe3.lean:7:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.top_apply`
dev/Probe3.lean:8:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.bottom_coe`
dev/Probe3.lean:9:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.top_coe`
dev/Probe3.lean:10:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.mem_range_bottom`
dev/Probe3.lean:11:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.mem_range_top`
dev/Probe3.lean:12:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.not_isInteriorPoint_bottom`
dev/Probe3.lean:13:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.bottom_not_isInteriorPoint`
dev/Probe3.lean:14:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.not_isInteriorPoint_of_mem_range_bottom`
dev/Probe3.lean:15:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.isInteriorPoint_iff`
dev/Probe3.lean:16:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.isInteriorPoint_iff_snd`
dev/Probe3.lean:17:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.bottom_ne_top`
dev/Probe3.lean:18:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.range_bottom`
dev/Probe3.lean:19:8: error(lean.unknownIdentifier): Unknown identifier `Poincare4D.ProperCobordism.range_top`


EXIT 1


## Probe support/add/interior APIs

@support_add : ∀ {α : Type u_1} {M : Type u_2} [inst : AddZeroClass M] (f g : α → M),
  (support fun x => f x + g x) ⊆ support f ∪ support g
@tsupport_add : ∀ {X : Type u_1} {α : Type u_2} [inst : TopologicalSpace X] [inst_1 : AddZeroClass α] (f g : X → α),
  (tsupport fun x => f x + g x) ⊆ tsupport f ∪ tsupport g
@ContMDiff.add_section : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] {F : Type u_5}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type u_6}
  [inst_8 : TopologicalSpace (Bundle.TotalSpace F V)] [inst_9 : (x : M) → TopologicalSpace (V x)]
  [inst_10 : FiberBundle F V] [inst_11 : (x : M) → AddCommGroup (V x)] [inst_12 : (x : M) → Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] {s t : (x : M) → V x},
  (ContMDiff I (I.prod (modelWithCornersSelf 𝕜 F)) n fun x => ⟨x, s x⟩) →
    (ContMDiff I (I.prod (modelWithCornersSelf 𝕜 F)) n fun x => ⟨x, t x⟩) →
      ContMDiff I (I.prod (modelWithCornersSelf 𝕜 F)) n fun x => ⟨x, (s + t) x⟩
@ContMDiff.neg_section : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] {F : Type u_5}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type u_6}
  [inst_8 : TopologicalSpace (Bundle.TotalSpace F V)] [inst_9 : (x : M) → TopologicalSpace (V x)]
  [inst_10 : FiberBundle F V] [inst_11 : (x : M) → AddCommGroup (V x)] [inst_12 : (x : M) → Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] {s : (x : M) → V x},
  (ContMDiff I (I.prod (modelWithCornersSelf 𝕜 F)) n fun x => ⟨x, s x⟩) →
    ContMDiff I (I.prod (modelWithCornersSelf 𝕜 F)) n fun x => ⟨x, (-s) x⟩
@DifferentialGeometry.Topology.CancelModel.axial : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
@DifferentialGeometry.Topology.CancelModel.perpSq : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
@DifferentialGeometry.Topology.CancelModel.pSupportRegion : {n : ℕ} → ℝ → ℝ → (Fin n → ℝ) → ℝ → Set (Fin n → ℝ)
@DifferentialGeometry.Topology.CancelModel.qSupportRegion : {n k : ℕ} → k ≤ n → k = 1 → ℝ → ℝ → ℝ → ℝ → Set (Fin n → ℝ)
DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm : (n : ℕ) →
  DifferentialGeometry.Topology.Morse.MorseModel n → ℝ
@DifferentialGeometry.Topology.GradientLikeStrip.half_r₀_ball_subset : ∀ {n : ℕ} {H : Type u_1}
  [inst : TopologicalSpace H] {M : Type u_2} [inst_1 : TopologicalSpace M] [inst_2 : ChartedSpace H M]
  {I : ModelWithCorners ℝ (Fin n → ℝ) H} [inst_3 : IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ} {crit : Finset M}
  {D : DifferentialGeometry.Topology.GradientLikeStrip I f a b crit} {p : M} {hp : p ∈ crit},
  {y | DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm n y ≤ (D.chart p hp).r₀ / 2} ⊆
    Metric.ball 0 (D.chart p hp).R'
dev/Probe4.lean:14:8: error(lean.unknownIdentifier): Unknown identifier `CappedBoundary.boundary_eq_ends`
@ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜]
  {E : Type u_2} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] (x : M),
  I.IsInteriorPoint x ↔ ¬I.IsBoundaryPoint x
Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets.supportAxial : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ
Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets.supportPerpSq : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ
@Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets.supportUq : {k : ℕ} → k ≤ 5 → k = 1 → (Fin 5 → ℝ) → ℝ


EXIT 1

