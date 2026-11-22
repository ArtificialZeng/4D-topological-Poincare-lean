import H3YGaugeR5F
import H3XStatementsR5Final
import ReferenceWhitneyIsotopy

/-! # H3YFramingR5F — Point 2 (Whitney attaching framing datum for selected H3d towers)
Self-contained Whitney framing comparison (Freedman 1982, §10, l. 3325–3334, 3351–3354,
3372–3379, 3875–3886) matching `R10F.R44.SourceTowerFramingRead` and `R11F.RelativePhaseRead`
verbatim, plus Row 10 `FOR_MASTER.md` §3 invariants (`frame_in_tower` and `ClosedCollarDatum`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace Poincare4D.H3Y

open OriginalCountableMorseDecomposition Section10Skeleton
open FiniteBranchingPlumbingTower (LevelTree)
open ReferenceWhitneyIsotopy

def rootR (Q : LevelTree) : ℝ :=
  FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)

theorem rootR_pos (Q : LevelTree) : 0 < rootR Q :=
  FiniteKinkPorts.outerRadius_pos _

abbrev Standard := Fin 4 → ℝ
abbrev modelD : Set Standard := whitneyA 4 2
abbrev modelA : Set Standard := whitneyB 4 2

/-- Fixed outer two-sheet Whitney ray (Freedman l. 3325–3334), matching
`R10F.R44.OuterWhitneyRay` and `R11F.OuterWhitneyRay` verbatim. -/
structure OuterWhitneyRay {S : Type} [TopologicalSpace S] (r n : ℝ)
    (g : C(disk (2 * r), S)) (D A : Set S) where
  reference : OpenPartialHomeomorph (ℂ × ℂ) Standard
  collar : OpenPartialHomeomorph Standard S
  center_domain : ∀ z : GaugeCircle r, (2 * z.val, 0) ∈ reference.source ∧
    reference (2 * z.val, 0) ∈ collar.source
  center_read : ∀ z : GaugeCircle r, collar (reference (2 * z.val, 0)) = g (outerPoint z)
  sample_domain : ∀ z : GaugeCircle r, (2 * z.val, normalProbe n) ∈ reference.source ∧
    reference (2 * z.val, normalProbe n) ∈ collar.source
  sample_normal : ∀ z : GaugeCircle r,
    coordN (reference (2 * z.val, normalProbe n)) 2 = n / 2 ∧
    coordN (reference (2 * z.val, normalProbe n)) 3 = 0
  d_read : ∀ x ∈ collar.source, collar x ∈ D ↔ x ∈ modelD
  a_read : ∀ x ∈ collar.source, collar x ∈ A ↔ x ∈ modelA

def OuterWhitneyRay.sample {S : Type} [TopologicalSpace S] {r n : ℝ}
    {g : C(disk (2 * r), S)} {D A : Set S} (K : OuterWhitneyRay r n g D A) :
    C(GaugeCircle r, S) :=
  ⟨fun z => K.collar (K.reference (2 * z.val, normalProbe n)),
    K.collar.continuousOn.comp_continuous
      (K.reference.continuousOn.comp_continuous
        ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
        (fun z => (K.sample_domain z).1)) (fun z => (K.sample_domain z).2)⟩

def normalValue {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph (ℂ × ℂ) S) (f : C(X, S)) (hf : ∀ x, f x ∈ e.target) : C(X, ℂ) :=
  ⟨fun x => (e.symm (f x)).2, continuous_snd.comp
    (e.symm.continuousOn.comp_continuous f.continuous hf)⟩

def normalizePhase {X : Type} [TopologicalSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    C(X, Circle) := by
  have hnorm (x : X) : ((‖f x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h x)
  have hUnit (x : X) : ‖f x / ((‖f x‖ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (h x))]
  exact ⟨fun x => ⟨f x / ((‖f x‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.mpr (hUnit x)⟩,
    (f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) hnorm).subtype_mk
      (fun x => mem_sphere_zero_iff_norm.mpr (hUnit x))⟩

/-- Generic collar probe for any topological space `S` and attaching collar `frame`. -/
def collarSeamProbe {S : Type} [TopologicalSpace S] {Q : LevelTree} {cut : ℝ}
    (hcut : cut < rootR Q) (frame : C(ThreadingContract.OpenCollar Q cut, S))
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) : C(GaugeCircle (rootR Q), S) :=
  ⟨fun z => frame ⟨ThreadingContract.compactInOpen Q r hr.2 (seamProbeParam hr.1 z), by
      change cut < ‖z.val‖; rw [mem_sphere_zero_iff_norm.mp z.property]; exact hcut⟩,
    frame.continuous.comp
      (((ThreadingContract.compactInOpen Q r hr.2).continuous.comp
        ((continuous_subtype_val.subtype_mk
          (fun z : GaugeCircle (rootR Q) => (innerPoint z).property)).prodMk
          continuous_const)).subtype_mk _)⟩

/-- Generic source-tower Whitney framing comparison (Freedman l. 3372–3379),
usable identically on both the actual anchored `W U` and the MODEL ambient space. -/
structure GenericSourceFramingRead {S : Type} [TopologicalSpace S] {Q : LevelTree} {cut : ℝ}
    (hcut : cut < rootR Q) (frame : C(ThreadingContract.OpenCollar Q cut, S))
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius)
    (g₀ : C(disk (2 * rootR Q), S)) (D₀ A₀ : Set S) where
  outer : OuterWhitneyRay (rootR Q) r g₀ D₀ A₀
  tube : OpenPartialHomeomorph (ℂ × ℂ) S
  center_read : ∀ z : annulus (rootR Q), (z.val, 0) ∈ tube.source ∧
    tube (z.val, 0) = g₀ (annulusInDisk z)
  seam_in : ∀ z, collarSeamProbe hcut frame r hr z ∈ tube.target
  outer_in : ∀ z, outer.sample z ∈ tube.target
  seam_base : ∀ z, (tube.symm (collarSeamProbe hcut frame r hr z)).1 = z.val
  outer_base : ∀ z, (tube.symm (outer.sample z)).1 = 2 * z.val
  seam_nonzero : ∀ z, (tube.symm (collarSeamProbe hcut frame r hr z)).2 ≠ 0
  outer_nonzero : ∀ z, (tube.symm (outer.sample z)).2 ≠ 0

def GenericSourceFramingRead.seamGauge {S : Type} [TopologicalSpace S] {Q : LevelTree} {cut : ℝ}
    {hcut : cut < rootR Q} {frame : C(ThreadingContract.OpenCollar Q cut, S)}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S)} {D₀ A₀ : Set S}
    (K : GenericSourceFramingRead hcut frame r hr g₀ D₀ A₀) : C(GaugeCircle (rootR Q), Circle) :=
  normalizePhase (normalValue K.tube (collarSeamProbe hcut frame r hr) K.seam_in) K.seam_nonzero

def GenericSourceFramingRead.outerGauge {S : Type} [TopologicalSpace S] {Q : LevelTree} {cut : ℝ}
    {hcut : cut < rootR Q} {frame : C(ThreadingContract.OpenCollar Q cut, S)}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S)} {D₀ A₀ : Set S}
    (K : GenericSourceFramingRead hcut frame r hr g₀ D₀ A₀) : C(GaugeCircle (rootR Q), Circle) :=
  normalizePhase (normalValue K.tube K.outer.sample K.outer_in) K.outer_nonzero

def GenericSourceFramingRead.defect {S : Type} [TopologicalSpace S] {Q : LevelTree} {cut : ℝ}
    {hcut : cut < rootR Q} {frame : C(ThreadingContract.OpenCollar Q cut, S)}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S)} {D₀ A₀ : Set S}
    (K : GenericSourceFramingRead hcut frame r hr g₀ D₀ A₀) : ℤ :=
  gaugeWinding (rootR_pos Q) K.outerGauge - gaugeWinding (rootR_pos Q) K.seamGauge

theorem GenericSourceFramingRead.defect_zero_iff_extension {S : Type} [TopologicalSpace S]
    {Q : LevelTree} {cut : ℝ} {hcut : cut < rootR Q}
    {frame : C(ThreadingContract.OpenCollar Q cut, S)}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S)} {D₀ A₀ : Set S}
    (K : GenericSourceFramingRead hcut frame r hr g₀ D₀ A₀) :
    K.defect = 0 ↔ RelativeGaugeExtension (rootR_pos Q) K.seamGauge K.outerGauge := by
  rw [relativeGaugeExtension_iff_winding]; unfold GenericSourceFramingRead.defect
  rw [sub_eq_zero, eq_comm]

section AnchoredTowerFraming

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S : Set (W U)} {Q : LevelTree}

/-- Anchored source-tower Whitney framing read on `F : ThreadingContract.ActualFramedTower`,
field-for-field matching `R10F.R44.SourceTowerFramingRead`. -/
abbrev SourceTowerFramingRead (F : ThreadingContract.ActualFramedTower R S Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius)
    (g₀ : C(disk (2 * rootR Q), S)) (D₀ A₀ : Set S) :=
  GenericSourceFramingRead F.framed.cut_lt F.framed.frame r hr g₀ D₀ A₀

/-- Point 2 datum attached to a selected H3d tower: fixed glued disk `g₀`, sheets `D₀, A₀`,
measured `SourceTowerFramingRead`, and vanishing linking-number / winding defect (`defect = 0`,
Freedman l. 3372–3379). Consumed by both `H345.R4.H4WhitneyFramingLeaf` and Row 10's
`R10F.R44.H4WhitneyFramingCert` via `same_track_preserves_defect_zero`. -/
structure TowerWhitneyFramingDatum (F : ThreadingContract.ActualFramedTower R S Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) where
  gluedDisk : C(disk (2 * rootR Q), S)
  sheetD : Set S
  sheetA : Set S
  read : SourceTowerFramingRead F r hr gluedDisk sheetD sheetA
  defect_zero : read.defect = 0

/-- Target-pinned variant for towers whose sheets `D, A` live directly in `S` (X towers in
`T.M2 i` and B-minus target frames in `T.N (i+1) 7`). -/
structure PinnedWhitneyFramingDatum (F : ThreadingContract.ActualFramedTower R S Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) (D A : Set S) where
  gluedDisk : C(disk (2 * rootR Q), S)
  read : SourceTowerFramingRead F r hr gluedDisk D A
  defect_zero : read.defect = 0

/-- Row 10 `FOR_MASTER.md` §3 source-tower invariants: `frame_in_tower` (blocking
`R10F.R44.offTower_framedTower_no_markedLift`) and closed collar extendability inside
the tower carrier (supplying `R10F.R45.ClosedFrameLeafR45`). -/
structure TowerCollarInvariants (F : ThreadingContract.ActualFramedTower R S Q) where
  frame_in_tower : range F.framed.frame ⊆ range F.framed.tower.e
  closedCut : ℝ
  closedCut_pos : 0 < closedCut
  closedCut_lt : closedCut < F.framed.cut
  closed_in_source : ∀ (z : ℂ) (w : ℂ), closedCut ≤ ‖z‖ → ‖z‖ ≤ rootR Q →
    ‖w‖ < GlobalSelfPlumbing.normalRadius → (z, w) ∈ F.frameExtension.source
  closed_in_tower : ∀ (z : ℂ) (w : ℂ), closedCut ≤ ‖z‖ → ‖z‖ ≤ rootR Q →
    ‖w‖ < GlobalSelfPlumbing.normalRadius →
    F.frameExtension (z, w) ∈ range F.framed.tower.e

end AnchoredTowerFraming

#print axioms GenericSourceFramingRead.defect_zero_iff_extension
end Poincare4D.H3Y
