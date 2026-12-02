import B2SOriginalStripAlignment

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

/-- The actual old compact chart regions needed to retain the original normal
form and its normalized field at a specified collection of surviving points. -/
def originalStateChartFootprint (S : MorseState D) (Q : Set (W U)) : Set (W U) :=
  ⋃ p : {x : W U // x ∈ Q ∩ Crit S},
    (S.chart p.1 p.2.2.1 p.2.2.2).χ '' Metric.closedBall 0 (S.chart p.1 p.2.2.1 p.2.2.2).R

omit [T2Space P] in
theorem originalStateChartFootprint_compact (S : MorseState D) (Q : Set (W U)) :
    IsCompact (originalStateChartFootprint S Q) := by
  let : Finite {x : W U // x ∈ Q ∩ Crit S} :=
    (S.critical.subset (inter_subset_right : Q ∩ Crit S ⊆ Crit S)).to_subtype
  apply isCompact_iUnion
  intro p
  let d := S.chart p.1 p.2.2.1 p.2.2.2
  exact (isCompact_closedBall (0 : Fin 5 → ℝ) d.R).image_of_continuousOn
    (d.χ.continuousOn.mono ((Metric.closedBall_subset_ball d.hRR').trans d.hball))

omit [T2Space P] in
theorem mem_originalStateChartFootprint {Q : Set (W U)} {x : W U}
    (hx : x ∈ Q) (hc : x ∈ Crit S) {y : Fin 5 → ℝ}
    (hy : ‖y‖ ≤ (S.chart x hc.1 hc.2).R) :
    (S.chart x hc.1 hc.2).χ y ∈ originalStateChartFootprint S Q := by
  apply mem_iUnion.mpr
  exact ⟨⟨x,hx,hc⟩, y, by simpa only [Metric.mem_closedBall,dist_zero_right] using hy, rfl⟩

/-- Critical points for an original height, before choosing its vector field. -/
abbrev originalHeightCrit (g : W U → ℝ) : Set (W U) :=
  {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel g x}

omit [T2Space P] in
theorem OriginalFieldSplice.core_in_support {E O : Set (W U)} (J : OriginalFieldSplice U E O) :
    E ⊆ J.changeSupport := by
  intro x hx
  apply subset_tsupport
  have h := J.plateau_one (J.inner_in hx)
  simpa only [Function.mem_support,Pi.one_apply,h] using (one_ne_zero : (1 : ℝ) ≠ 0)

omit [T2Space P] in
theorem calibratedSplice_negative {E O : Set (W U)}
    (J : OriginalFieldSplice U E O) {g : W U → ℝ} {V : OriginalNativeField U}
    (hE : IsClosed E) (hf : EqOn g S.f Eᶜ)
    (hV : ∀ x ∈ O, dfV fiveModel g V x < 0) {x : W U}
    (hx : x ∈ Z.carrier) (hc : ¬ IsCriticalPointAt nativeModel g x) :
    dfV fiveModel g (J.field S.V V) x < 0 := by
  by_cases he : x ∈ E
  · have hv := J.field_inner S.V V (J.inner_in he)
    delta dfV
    erw [hv]
    exact hV x (J.support_in (J.core_in_support he))
  · have hg := eventuallyEq_of_mem (hE.isOpen_compl.mem_nhds he) hf
    have hn : ¬ IsCriticalPointAt nativeModel S.f x := fun hs =>
      hc ((MonotoneShift.isCriticalPointAt_congr_nhds hg).2 hs)
    have hneg : dfV fiveModel g S.V x < 0 := by
      delta dfV
      rw [hg.mfderiv_eq, hg.eq_of_nhds]
      exact S.negative x hx hn
    by_cases hk : x ∈ J.changeSupport
    · exact J.rate_negative S.V V hneg (hV x (J.support_in hk))
    · delta dfV at *
      erw [J.field_outer S.V V hk]
      exact hneg

private def retainedStateChart {E : Set (W U)} {g : W U → ℝ}
    (hE : IsClosed E) (hf : EqOn g S.f Eᶜ)
    {x : W U} (hc : x ∈ Crit S)
    (hχ : ∀ y, ‖y‖ ≤ (S.chart x hc.1 hc.2).R → (S.chart x hc.1 hc.2).χ y ∉ E) :
    MorseNormalChart fiveModel g x := by
  let d := S.chart x hc.1 hc.2
  have hx : x ∉ E := by
    have ht := hχ 0 (by simpa only [norm_zero] using d.R_pos.le)
    rwa [d.hχ0] at ht
  have hg := eventuallyEq_of_mem (hE.isOpen_compl.mem_nhds hx) hf
  exact {
    k := d.k, hk := d.hk
    hkidx := (MonotoneShift.morseIndex_congr_nhds (I := fiveModel) hg).trans d.hkidx
    χ := d.χ, R := d.R, R' := d.R', r₀ := d.r₀
    hr₀ := d.hr₀, hr₀R := d.hr₀R, hRR' := d.hRR', hχ0 := d.hχ0
    hball := d.hball, hsrc := d.hsrc
    hnorm := fun y hy => (hf (hχ y ((morseNorm_piNorm_le y).trans hy))).trans
      ((d.hnorm y hy).trans (congrArg (fun a => morseNormalForm d.hk a y) (hf hx).symm))
    hχ := d.hχ, hχsymm := d.hχsymm }

omit [T2Space P] in
theorem originalHeight_survivor_notMem_splice {E O : Set (W U)}
    (J : OriginalFieldSplice U E O) {g : W U → ℝ}
    (hsurv : originalHeightCrit (Z := Z) g ⊆ Crit S)
    (hfoot : Disjoint J.changeSupport (originalStateChartFootprint S (originalHeightCrit (Z := Z) g)))
    {x : W U} (hx : x ∈ originalHeightCrit (Z := Z) g) :
    x ∉ J.changeSupport := by
  let d := S.chart x (hsurv hx).1 (hsurv hx).2
  have h := mem_originalStateChartFootprint hx (hsurv hx)
    (y := 0) (by simpa only [norm_zero] using d.R_pos.le)
  change d.χ 0 ∈ _ at h
  rw [d.hχ0] at h
  exact fun hk => Set.disjoint_left.mp hfoot hk h

/-- An actual state supplied by a localized height and an inner descending
field. At every surviving critical point the old normalized chart is retained. -/
def originalCalibratedStateSplice {E O : Set (W U)}
    (J : OriginalFieldSplice U E O) {g : W U → ℝ} {V : OriginalNativeField U}
    (hE : IsClosed E) (hf : EqOn g S.f Eᶜ) (hsafe : O ⊆ originalCancellationRoom D)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (hgr : ∀ x ∈ Z.carrier, g x ∈ Icc 0 1)
    (hv : originalFieldSmooth V) (hneg : ∀ x ∈ O, dfV fiveModel g V x < 0)
    (hsurv : originalHeightCrit (Z := Z) g ⊆ Crit S)
    (hfoot : Disjoint J.changeSupport (originalStateChartFootprint S (originalHeightCrit (Z := Z) g))) :
    MorseState D := by
  have hs : InteriorSupport Z D J.changeSupport := J.relative_support hsafe
  have hmodel (x : W U) (hx : x ∈ originalHeightCrit (Z := Z) g) (y : Fin 5 → ℝ)
      (hy : ‖y‖ ≤ (S.chart x (hsurv hx).1 (hsurv hx).2).R) :
      (S.chart x (hsurv hx).1 (hsurv hx).2).χ y ∉ J.changeSupport :=
    fun hk => Set.disjoint_left.mp hfoot hk (mem_originalStateChartFootprint hx (hsurv hx) hy)
  have hEg (x : W U) (hx : x ∈ originalHeightCrit (Z := Z) g) : g =ᶠ[𝓝 x] S.f :=
    eventuallyEq_of_mem (hE.isOpen_compl.mem_nhds
      (fun he => originalHeight_survivor_notMem_splice J hsurv hfoot hx (J.core_in_support he))) hf
  have hfixed : EqOn g D.base D.N := by
    intro x hx
    exact (hf (fun he => (hs.2 (J.core_in_support he)).2 hx)).trans (S.fixed hx)
  have hsupports : ∃ M, InteriorSupport Z D M ∧ EqOn g D.base Mᶜ ∧
      ∀ x, x ∉ M → J.field S.V V x = D.Vref x := by
    obtain ⟨K,hKS,hSf,hSV⟩ := S.joint_support
    have hKS' : InteriorSupport Z D (K ∪ J.changeSupport) :=
      ⟨hKS.1.union hs.1, union_subset hKS.2 hs.2⟩
    refine ⟨K ∪ J.changeSupport,hKS',?_,?_⟩
    · intro x hx
      exact (hf (fun he => hx (Or.inr (J.core_in_support he)))).trans (hSf (fun hk => hx (Or.inl hk)))
    · intro x hx
      exact (J.field_outer S.V V (fun h => hx (Or.inr h))).trans
        (hSV x (fun h => hx (Or.inl h)))
  refine {
    f := g
    smooth := hg
    fixed := hfixed
    range := hgr
    critical := S.critical.subset hsurv
    nondegenerate := fun x hx hc =>
      (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds (hEg x ⟨hx,hc⟩)).2
        (S.nondegenerate x hx (hsurv ⟨hx,hc⟩).2)
    critical_interior := fun x hx hc => S.critical_interior x hx (hsurv ⟨hx,hc⟩).2
    support := hsupports.imp (fun _ h => ⟨h.1,h.2.1⟩)
    V := J.field S.V V
    V_smooth := J.field_smooth S.V V S.V_smooth hv
    V_fixed := fun _ hx => J.collar_value V hsafe hx
    negative := fun _ hx hc => calibratedSplice_negative J hE hf hneg hx hc
    chart := fun x hx hc => retainedStateChart hE hf (hsurv ⟨hx,hc⟩)
      (fun y hy he => hmodel x ⟨hx,hc⟩ y hy (J.core_in_support he))
    model := ?_
    joint_support := hsupports }
  · intro x hx hc y hy
    let hp : x ∈ Crit S := hsurv ⟨hx,hc⟩
    let d := S.chart x hp.1 hp.2
    change ‖y‖ < d.r₀ at hy
    have hr : ‖y‖ ≤ d.R := le_of_lt (hy.trans (by linarith [d.hr₀R,d.hr₀]))
    change mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
      (J.field S.V V (d.χ y)) = ModelField.modelField d.k d.r₀ y
    erw [J.field_outer S.V V (hmodel x ⟨hx,hc⟩ y hr)]
    exact S.model x hp.1 hp.2 y hy

end Poincare4D.B2S
