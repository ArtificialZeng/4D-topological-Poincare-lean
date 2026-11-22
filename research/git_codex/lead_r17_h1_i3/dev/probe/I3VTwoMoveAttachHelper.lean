import I3VHalfSubtractRebase
import I3UHalfArcTopology
import I3UHalfTraceRetraction
import I3UInteriorPi1
import I3UInteriorRebase

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Helper lemmas for two-move attach `π₁`-surjection -/

/-- The attached half-handle arc `A` is cancelled in the final tail `Y`: as a path in `Y`,
it is homotopic rel endpoints to a path lying in the old tail `X`. -/
def ArcHomotopicIntoOld {X D Y : Set (W U)} {s₀ : Side}
    (A : HalfArcAttachment X D s₀) (hXY : X ⊆ Y) (hDY : D ⊆ Y) : Prop :=
  let α : Path (inc X Y hXY A.left) (inc X Y hXY A.right) :=
    ⟨⟨fun t => ⟨(A.chart t).val, hDY (A.chart t).property⟩,
      (continuous_subtype_val.comp A.chart.continuous).subtype_mk _⟩, rfl, rfl⟩
  ∃ γ : Path A.left A.right, α.Homotopic (γ.map (inc X Y hXY).continuous)

theorem unitInterval_paths_homotopic {a b : unitInterval} (p q : Path a b) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨(1 - z.1.val) * (p z.2).val + z.1.val * (q z.2).val,
      ⟨by nlinarith [z.1.property.1, z.1.property.2, (p z.2).property.1, (q z.2).property.1],
       by nlinarith [z.1.property.1, z.1.property.2, (p z.2).property.2, (q z.2).property.2]⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (p.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (q.continuous.comp continuous_snd))))
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · apply Subtype.ext
        change (1 - s.val) * (p 0).val + s.val * (q 0).val = (p 0).val
        rw [p.source, q.source]; ring
      · apply Subtype.ext
        change (1 - s.val) * (p 1).val + s.val * (q 1).val = (p 1).val
        rw [p.target, q.target]; ring }⟩

theorem halfArc_paths_homotopic {X D : Set (W U)} {s₀ : Side}
    (A : HalfArcAttachment X D s₀) {x y : D} (p q : Path x y) : p.Homotopic q := by
  obtain ⟨H⟩ := unitInterval_paths_homotopic (p.map A.chart.symm.continuous)
    (q.map A.chart.symm.continuous)
  let eC : C(unitInterval, D) := ⟨A.chart, A.chart.continuous⟩
  have hx := (A.chart.apply_symm_apply x).symm
  have hy := (A.chart.apply_symm_apply y).symm
  have hp : ((p.map A.chart.symm.continuous).map eC.continuous).cast hx hy = p := by
    apply Path.ext; funext t; exact A.chart.apply_symm_apply (p t)
  have hq : ((q.map A.chart.symm.continuous).map eC.continuous).cast hx hy = q := by
    apply Path.ext; funext t; exact A.chart.apply_symm_apply (q t)
  exact ⟨((H.map eC).pathCast hx hy).cast hp hq⟩

theorem square_paths_homotopic {a b : unitInterval × unitInterval} (p q : Path a b) :
    p.Homotopic q := by
  obtain ⟨H₁⟩ := unitInterval_paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨H₂⟩ := unitInterval_paths_homotopic (p.map continuous_snd) (q.map continuous_snd)
  refine ⟨{
    toFun := fun z => (H₁ z, H₂ z)
    continuous_toFun := H₁.continuous.prodMk H₂.continuous
    map_zero_left := fun t => Prod.ext (H₁.map_zero_left t) (H₂.map_zero_left t)
    map_one_left := fun t => Prod.ext (H₁.map_one_left t) (H₂.map_one_left t)
    prop' := fun s t ht => Prod.ext (H₁.prop' s t ht) (H₂.prop' s t ht) }⟩

/-- From a continuous square `H : I × I → Z`, the three-edge path `(left⁻¹ · top) · right`
is homotopic rel endpoints to `bot`. -/
theorem square_homotopy_to_boundary {Z : Type*} [TopologicalSpace Z]
    {a b c d : Z} (top : Path a b) (bot : Path c d) (left : Path a c) (right : Path b d)
    (H : C(unitInterval × unitInterval, Z))
    (hTop : ∀ t, H (0, t) = top t) (hBot : ∀ t, H (1, t) = bot t)
    (hLeft : ∀ s, H (s, 0) = left s) (hRight : ∀ s, H (s, 1) = right s) :
    ((left.symm.trans top).trans right).Homotopic bot := by
  let topSq : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let botSq : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let leftSq : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    ⟨⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let rightSq : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    ⟨⟨fun s => (s, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  obtain ⟨F⟩ := square_paths_homotopic ((leftSq.symm.trans topSq).trans rightSq) botSq
  have h0 : H (1, 0) = c := (hBot 0).trans bot.source
  have h1 : H (1, 1) = d := (hBot 1).trans bot.target
  have hLHS : (((leftSq.symm.trans topSq).trans rightSq).map H.continuous).cast h0.symm h1.symm =
      (left.symm.trans top).trans right := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp only [topSq, leftSq, rightSq, Path.coe_mk_mk, hTop, hLeft, hRight]
  have hRHS : (botSq.map H.continuous).cast h0.symm h1.symm = bot := by
    apply Path.ext
    funext t
    exact hBot t
  exact ⟨((F.map H).pathCast h0.symm h1.symm).cast hLHS hRHS⟩

def halfSlide (s u : unitInterval) : unitInterval :=
  if u.val ≤ 1 / 2 then
    ⟨(1 - s.val) * u.val,
      ⟨mul_nonneg (sub_nonneg.mpr s.property.2) u.property.1,
       by nlinarith [s.property.1, s.property.2, u.property.1, u.property.2]⟩⟩
  else
    ⟨(1 - s.val) * u.val + s.val,
      ⟨by nlinarith [s.property.1, s.property.2, u.property.1, u.property.2],
       by nlinarith [s.property.1, s.property.2, u.property.1, u.property.2]⟩⟩

theorem halfSlide_zero_left (u : unitInterval) : halfSlide 0 u = u := by
  dsimp [halfSlide]; split_ifs <;> (apply Subtype.ext; simp)

theorem halfSlide_zero_right (s : unitInterval) : halfSlide s 0 = 0 := by
  dsimp [halfSlide]; split_ifs with h
  · apply Subtype.ext; simp
  · exact (h (by norm_num : (0 : ℝ) ≤ 1 / 2)).elim

theorem halfSlide_one_right (s : unitInterval) : halfSlide s 1 = 1 := by
  dsimp [halfSlide]; split_ifs with h
  · exfalso; norm_num at h
  · apply Subtype.ext; simp

theorem halfSlide_continuous_off_mid :
    Continuous (fun p : unitInterval × {u : unitInterval // u.val ≠ 1 / 2} => halfSlide p.1 p.2.val) := by
  let L : Set (unitInterval × {u : unitInterval // u.val ≠ 1 / 2}) := {p | p.2.val.val ≤ 1 / 2}
  let R : Set (unitInterval × {u : unitInterval // u.val ≠ 1 / 2}) := {p | 1 / 2 ≤ p.2.val.val}
  have hL : IsClosed L := isClosed_le (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hR : IsClosed R := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcL : ContinuousOn (fun p : unitInterval × {u : unitInterval // u.val ≠ 1 / 2} => halfSlide p.1 p.2.val) L := by
    refine ContinuousOn.congr (f := fun p : unitInterval × {u : unitInterval // u.val ≠ 1 / 2} =>
      (⟨(1 - p.1.val) * p.2.val.val,
        ⟨mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.val.property.1,
         by nlinarith [p.1.property.1, p.1.property.2, p.2.val.property.1, p.2.val.property.2]⟩⟩ : unitInterval)) ?_ ?_
    · exact (Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) _).continuousOn
    · intro p hp; apply Subtype.ext; dsimp [halfSlide]; split_ifs with h
      · rfl
      · exact (h hp).elim
  have hcR : ContinuousOn (fun p : unitInterval × {u : unitInterval // u.val ≠ 1 / 2} => halfSlide p.1 p.2.val) R := by
    refine ContinuousOn.congr (f := fun p : unitInterval × {u : unitInterval // u.val ≠ 1 / 2} =>
      (⟨(1 - p.1.val) * p.2.val.val + p.1.val,
        ⟨by nlinarith [p.1.property.1, p.1.property.2, p.2.val.property.1, p.2.val.property.2],
         by nlinarith [p.1.property.1, p.1.property.2, p.2.val.property.1, p.2.val.property.2]⟩⟩ : unitInterval)) ?_ ?_
    · exact (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
          (continuous_subtype_val.comp continuous_fst)) _).continuousOn
    · intro p hp; apply Subtype.ext; dsimp [halfSlide]; split_ifs with h
      · exact (p.2.property (le_antisymm h hp)).elim
      · rfl
  have hCov : L ∪ R = univ := eq_univ_of_forall fun p => le_total p.2.val.val (1 / 2)
  have hh := hcL.union_of_isClosed hcR hL hR
  rwa [hCov, continuousOn_univ] at hh

end Poincare4D.H1.Handle.I3V
