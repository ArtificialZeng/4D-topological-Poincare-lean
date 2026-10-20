import NativeFieldModelTransport

/-! Convex model-field gluing reuses the reference GradientLike construction
AFTER its boundaryless background existence step. The actual background and
critical charts are internally produced on native W; no Boundaryless instance
is introduced. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Real model gluing, with an actual native end-tangent complete field. -/
theorem exists_relative_gradient_strip_of_background
    (D₀ : OriginalMorseData U g f₀ f₁) {a b : ℝ} (G : NativeChartBackground U g a b) :
    ∃ D : GradientLikeStrip fiveModel g a b G.crit,
      (∀p hp, (D.chart p hp).χ=(G.chart p hp).χ ∧
        (D.chart p hp).R'=(G.chart p hp).R') ∧
      TangentToEnds U (toNativeField D.V) ∧
      HasNativeCompleteSolutionFamily U (toNativeField D.V) := by
  let crit := G.crit
  let chart := G.chart
  let Vr := toFiveField G.background.V
  let Kreg := g ⁻¹' Icc a b \ normalSmallBalls chart
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr D₀.smooth
  have hVr := toFiveField_smooth G.background.V G.background.smooth
  have hVrc := toFiveField_compact G.background.V G.background.compact
  have hVrK (x:CappedCylinder (U:Set P)) (hx:x∈Kreg) : dfV fiveModel g Vr x = -1 := by
    rw [toFiveField_rate g D₀.smooth]
    exact G.background.rate x hx
  have hVrb (x:CappedCylinder (U:Set P)) :
      -1≤dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x≤0 := by
    rw [toFiveField_rate g D₀.smooth]
    exact G.background.bounds x
  have hr₀ := G.radius
  have hdisj := G.disjoint
  have hstrip := G.inStrip
  set V := glued chart Vr with hVdef
  have hmodel_bounds : ∀ q x, -1 ≤ dfV fiveModel g (modelPart chart q) x ∧
      dfV fiveModel g (modelPart chart q) x ≤ 0 :=
    fun q x => (chart q.1 q.2).dfV_push_modelY_bounds hg5 x
  have hb01 : ∀ q x, 0 ≤ bumpFun chart q x ∧ bumpFun chart q x ≤ 1 := fun q x =>
    ⟨(chart q.1 q.2).pushFun_bumpY_nonneg x, (chart q.1 q.2).pushFun_bumpY_le_one x⟩
  have hneg1 : ∀ q x, bumpFun chart q x ≠ 0 →
      x ∉ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀} →
      dfV fiveModel g (modelPart chart q) x = -1 := by
    intro q x hq hx
    obtain ⟨y, hy, rfl⟩ := (chart q.1 q.2).mem_of_pushFun_bumpY_ne_zero hq
    exact (chart q.1 q.2).dfV_push_modelY_eq_neg_one hg5 hy
      (not_lt.1 fun h => hx ⟨y, h, rfl⟩)
  have hlt0 : ∀ q x, bumpFun chart q x ≠ 0 → x ∉ crit → dfV fiveModel g (modelPart chart q) x < 0 := by
    intro q x hq hx
    obtain ⟨y, hy, rfl⟩ := (chart q.1 q.2).mem_of_pushFun_bumpY_ne_zero hq
    refine (chart q.1 q.2).dfV_push_modelY_neg hg5 hy fun h0 => hx ?_
    rw [h0, (chart q.1 q.2).hχ0]
    exact q.2
  have hsum01 := fun x => sum_bumpFun_mem_Icc hdisj x
  have hb1 : ∀ q x, x ∈ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀} →
      bumpFun chart q x = 1 := by
    rintro q x ⟨y, hy, rfl⟩
    exact (chart q.1 q.2).pushFun_bumpY_chart_eq_one
      (by
        have := hr₀ q.1 q.2
        have := (chart q.1 q.2).hr₀
        simp only [Set.mem_ofPred_eq] at hy
        linarith)
  have hterm2 : ∀ x, ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x ≤ 0 :=
    fun x => Finset.sum_nonpos fun q _ => by nlinarith [hb01 q x, hmodel_bounds q x]
  have hrate : ∀ x, -1 ≤ dfV fiveModel g V x ∧ dfV fiveModel g V x ≤ 0 := by
    intro x
    rw [hVdef, dfV_glued]
    obtain ⟨hS0, hS1⟩ := hsum01 x
    have hVr' : -1 ≤ dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x ≤ 0 := hVrb x
    have hterm1 : -∑ q : {q // q ∈ crit}, bumpFun chart q x ≤
        ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun q _ => by nlinarith [hb01 q x, hmodel_bounds q x]
    have := hterm2 x
    constructor <;> nlinarith
  have hunit : ∀ x ∈ g ⁻¹' Icc a b,
      (∀ q : {q // q ∈ crit}, x ∉ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀}) →
      dfV fiveModel g V x = -1 := by
    intro x hx hxB
    have hxK : x ∈ Kreg := ⟨hx, fun h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact hxB q hq⟩
    have hVrx : dfV fiveModel g Vr x = -1 := hVrK x hxK
    rw [hVdef, dfV_glued, hVrx]
    have : ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x =
        ∑ q : {q // q ∈ crit}, -(bumpFun chart q x) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : bumpFun chart q x = 0
      · rw [hq]; ring
      · rw [hneg1 q x hq (hxB q)]; ring
    rw [this, Finset.sum_neg_distrib]
    ring
  have hneg : ∀ x ∈ g ⁻¹' Icc a b, x ∉ crit → dfV fiveModel g V x < 0 := by
    intro x hx hxc
    rw [hVdef, dfV_glued]
    obtain ⟨hS0, hS1⟩ := hsum01 x
    have hVr' : -1 ≤ dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x ≤ 0 := hVrb x
    have ht2 := hterm2 x
    rcases hS1.lt_or_eq with hS | hS
    · have hxK : x ∈ Kreg := by
        refine ⟨hx, fun h => ?_⟩
        obtain ⟨q, hq⟩ := mem_iUnion.1 h
        have h1 := hb1 q x hq
        have hsum : ∑ q' : {q // q ∈ crit}, bumpFun chart q' x = 1 := by
          rw [sum_eq_single_of_unique hdisj (q₀ := q) (by rw [h1]; exact one_ne_zero) _
            fun q' hq' => hq']
          exact h1
        linarith
      have hVrx : dfV fiveModel g Vr x = -1 := hVrK x hxK
      rw [hVrx]
      nlinarith
    · have hex : ∃ q, bumpFun chart q x ≠ 0 := by
        by_contra h
        have := sum_bumpFun_eq_zero fun q => of_not_not fun hq => h ⟨q, hq⟩
        linarith
      obtain ⟨q₀, hq₀⟩ := hex
      have h1 : ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x =
          bumpFun chart q₀ x * dfV fiveModel g (modelPart chart q₀) x :=
        sum_eq_single_of_unique hdisj hq₀ _ fun q hq => by rw [hq, zero_mul]
      have h2 : ∑ q : {q // q ∈ crit}, bumpFun chart q x = bumpFun chart q₀ x :=
        sum_eq_single_of_unique hdisj hq₀ _ fun q hq => hq
      have hq₀1 : bumpFun chart q₀ x = 1 := by rw [← h2]; exact hS
      rw [h1, hS, sub_self, zero_mul, add_zero, hq₀1, one_mul]
      exact hlt0 q₀ x hq₀ hxc
  have hmodel : ∀ p hp, ∀ y, morseNorm 5 y < (chart p hp).R / 2 →
      mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (chart p hp).χ.symm ((chart p hp).χ y) (V ((chart p hp).χ y)) =
        ModelField.modelField (chart p hp).k (chart p hp).r₀ y := by
    intro p hp y hy
    have hq₀1 : bumpFun chart ⟨p, hp⟩ ((chart p hp).χ y) = 1 :=
      (chart p hp).pushFun_bumpY_chart_eq_one hy.le
    have hq₀ne : bumpFun chart ⟨p, hp⟩ ((chart p hp).χ y) ≠ 0 := by
      rw [hq₀1]; exact one_ne_zero
    have hV : V ((chart p hp).χ y) = modelPart chart ⟨p, hp⟩ ((chart p hp).χ y) := by
      rw [hVdef]
      unfold glued
      rw [sum_eq_single_of_unique hdisj hq₀ne
        (fun q => bumpFun chart q ((chart p hp).χ y) • modelPart chart q ((chart p hp).χ y))
        (fun q hq => by rw [hq, zero_smul]),
        sum_eq_single_of_unique hdisj hq₀ne _ (fun q hq => hq), hq₀1, one_smul, sub_self,
        zero_smul, add_zero]
    rw [hV]
    exact (chart p hp).pullback_push_modelY (by linarith [hy, (chart p hp).R_pos])
  let D : GradientLikeStrip fiveModel g a b crit := {
    V := V
    smooth := contMDiff_glued hVr
    compact := isCompact_tsupport_glued hVrc
    rate := hrate
    chart := fun p hp => (chart p hp).halve (hr₀ p hp)
    disjoint := fun p hp q hq hpq => hdisj p hp q hq hpq
    inStrip := hstrip
    unit := fun x hx hxB => hunit x hx fun q => hxB q.1 q.2
    neg := hneg
    rm := fun p hp => (chart p hp).R/2
    hrm := fun p hp => ⟨by
      have := hr₀ p hp
      have := (chart p hp).hr₀
      simp only [MorseNormalChart.halve_r₀]
      linarith,le_rfl⟩
    model := fun p hp y hy => hmodel p hp y hy }
  have hVends (x:CappedCylinder (U:Set P))
      (hx:x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) : V x=Vr x := by
    have hbdy : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hx
    have hzero (q:{q // q∈crit}) : bumpFun chart q x=0 := by
      apply (chart q.1 q.2).pushFun_apply_of_notMem
      intro hmem
      exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
        (G.interior q.1 q.2 x hmem) hbdy
    simp only [hVdef,glued,hzero,zero_smul,Finset.sum_const_zero,sub_zero,one_smul,zero_add]
  have htan : TangentToEnds U (toNativeField D.V) := by
    intro x hx
    have hv : toNativeField D.V x=G.background.V x := by
      change mfderiv fiveModel nativeModel (modelChange U).symm x (V x)=_
      rw [hVends x hx]
      exact toNativeField_toFiveField G.background.V x
    rw [hv]
    exact G.background.tangent_ends x hx
  exact ⟨D,fun _ _=>⟨rfl,rfl⟩,htan,
    exists_capped_complete_solution_family U (toNativeField D.V)
      (toNativeField_smooth D.V D.smooth) htan (toNativeField_compact D.V D.compact)⟩

/-- Original-data producer. Relative general position and value swap remain
separate unproved consumers. -/
theorem exists_original_relative_gradient_strip
    (D₀ : OriginalMorseData U g f₀ f₁) {a b : ℝ} (hab:a<b)
    (ha : ∀x,g x=a→¬IsCriticalPointAt nativeModel g x)
    (hb : ∀x,g x=b→¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃ (crit:Finset (CappedCylinder (U:Set P)))
      (D : GradientLikeStrip fiveModel g a b crit),
      (∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x) ∧
      (∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        nativeModel.IsInteriorPoint x) ∧
      TangentToEnds U (toNativeField D.V) ∧
      HasNativeCompleteSolutionFamily U (toNativeField D.V) := by
  obtain ⟨G⟩ := exists_original_chart_background D₀ hab ha hb hB hT
  obtain ⟨D,hdχ,htan,hcomplete⟩ := exists_relative_gradient_strip_of_background D₀ G
  refine ⟨G.crit,D,G.critical,?_,htan,hcomplete⟩
  intro p hp x hx
  rw [(hdχ p hp).1,(hdχ p hp).2] at hx
  exact G.interior p hp x hx

end Poincare4D.NativeRelativeCriticalSwap
