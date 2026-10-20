import NativeRegularBackground
import ActualCompactMorseSlab
import DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts

section HandleAdapter
variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {n k : ℕ} {hk : k≤n} {I : ModelWithCorners ℝ (MorseModel n) H}
  {f : M→ℝ} {p : M}

/-- Convert a REAL given handle chart into the reference gradient model
chart, retaining its whole actual chart map. No Morse lemma or Boundaryless
is assumed: the given normal-form chart is the original geometric data. -/
theorem exists_normal_chart_of_handle_chart
    (D : MorseChart n k hk (f p) I f) (hp : D.p=p)
    (hi : morseIndex I f p=k) (R₀ : ℝ) (hR₀ : 0<R₀) :
    ∃d : MorseNormalChart I f p,
      d.χ=D.χ ∧ d.k=k ∧ d.R≤R₀ ∧ 8*d.r₀<d.R := by
  have hz : (0:MorseModel n)∈D.χ.source := D.closedBall_subset_source 0 (by
    simp only [morseNorm_zero]
    exact D.radius_pos.le)
  obtain ⟨ρ,hρ,hρsrc⟩ := Metric.isOpen_iff.mp D.χ.open_source 0 hz
  let R' := min ρ D.smoothRadius/2
  have hR' : 0<R' := half_pos (lt_min hρ D.smoothRadius_pos)
  have hR'ρ : R'≤ρ := (half_le_self (lt_min hρ D.smoothRadius_pos).le).trans
    (min_le_left _ _)
  have hR'S : R'≤D.smoothRadius := (half_le_self (lt_min hρ D.smoothRadius_pos).le).trans
    (min_le_right _ _)
  let R := min R₀ (min D.R (R'/2))
  have hR : 0<R := lt_min hR₀ (lt_min D.radius_pos (half_pos hR'))
  have hRR' : R<R' := by
    have hle : R≤R'/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let d : MorseNormalChart I f p := {
    k := k
    hk := hk
    hkidx := hi
    χ := D.χ
    R := R
    R' := R'
    r₀ := R/16
    hr₀ := by positivity
    hr₀R := by linarith
    hRR' := hRR'
    hχ0 := D.map_zero.trans hp
    hball := (Metric.ball_subset_ball hR'ρ).trans hρsrc
    hsrc := fun y hy => D.closedBall_subset_source y
      (hy.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hnorm := fun y hy => D.normalForm_on y
      (hy.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hχ := D.contMDiffOn.mono (Metric.ball_subset_ball hR'S)
    hχsymm := D.symm_contMDiffOn.mono (image_mono (Metric.ball_subset_ball hR'S)) }
  exact ⟨d,rfl,rfl,min_le_left _ _,by dsimp [d]; linarith⟩

end HandleAdapter

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

omit [T2Space P] in
/-- A true original critical point has the precise normal chart required
by gradient-strip constructions, entirely inside a prescribed ORIGINAL
open neighborhood, while the whole native W retains its physical boundary. -/
theorem exists_original_native_normal_chart (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel g p)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hpO : p∈O)
    (R₀ : ℝ) (hR₀ : 0<R₀) :
    ∃d : MorseNormalChart fiveModel g p,
      d.R≤R₀ ∧ 8*d.r₀<d.R ∧
      d.χ '' Metric.ball 0 d.R' ⊆ O ∧
      ∀x∈d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint x := by
  let W := CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ W := by
    change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ W
    infer_instance
  have hpint : nativeModel.IsInteriorPoint p :=
    (ActualRelativeIndexOrdering.original_critical_interior D₀ p hc).2
  let e : W ≃ₘ^∞⟮nativeModel,fiveModel⟯ W :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel W fiveCoordinates
  have hInt (x:W) : nativeModel.IsInteriorPoint x ↔ fiveModel.IsInteriorPoint x :=
    (e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr D₀.smooth
  have hnd5 : IsNondegenerateCriticalPointAt fiveModel g p :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff nativeModel
      fiveCoordinates D₀.smooth hpint).mpr (D₀.morse p hc)
  obtain ⟨D,hDp,h0,hpt,hDO,hDI,hnorm⟩ := exists_morse_chart_in fiveModel hg5 p
    ((hInt p).mp hpint) (morseIndex fiveModel g p) (morseIndex_le p) hnd5 rfl O hO hpO
  obtain ⟨d,hdχ,hdk,hdR,hdr⟩ := exists_normal_chart_of_handle_chart D hDp rfl R₀ hR₀
  refine ⟨d,hdR,hdr,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    apply hDO
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)
  · intro x hx
    apply (hInt x).mpr
    apply hDI
    obtain ⟨y,hy,rfl⟩ := hx
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)

end Poincare4D.NativeRelativeCriticalSwap
