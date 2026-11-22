import A9AUnfoldSphere
import GPLRow4CompressionWindows
import R4DAssembly

/-!
# A9AGlobalWindows: Repaired Row 3 / A9 interfaces, GPL finite-window globalisation, and reductions (T3)

Defines the minimal consumer-preserving repair of `Row3Geometry` (`Row3GeometryInward`,
pushing only `torus_eq` radially inward to `inwardTorus` at `r₀ ∈ (2/3, 1)` off `∂(Handle Q)`),
globalises over finitely many GPL windows via `compactWindow_holds` and
`globalDiskTransversality_holds`, and proves compiled reductions of
`torusTransverseOnceTargetInward`, `torusCompressionBridgeTargetInward`, and `a9TargetInward`
to the exact named open statements documented in `LANE_STATUS.md`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.A9A
open Set Metric Topology
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Handle GeometricTower)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.Row4Design
open Poincare4D.GPL.Global

/-- Inward-pushed torus at interior radius `r₀ ∈ (0, 1)`, lying strictly off `∂(Handle Q)`. -/
def inwardTorus (Q : LevelTree) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ < 1) (a : PortIndex Q 1) :
    C(S1 × S1, Complement Q) :=
  (row3InwardStripMap Q a).comp
    ⟨fun p => ⟨(r₀ • (p.1 : ℂ), (p.2 : ℂ)), by
        have h1 := mem_sphere_zero_iff_norm.mp p.1.property
        have h2 := mem_sphere_zero_iff_norm.mp p.2.property
        refine ⟨?_, by rw [h2]; norm_num,
          smul_ne_zero hr₀.1.ne' (norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)),
          norm_ne_zero_iff.mp (by rw [h2]; exact one_ne_zero)⟩
        rw [norm_smul, Real.norm_of_nonneg hr₀.1.le, h1, mul_one]; exact hr₀.2.le⟩,
      (((continuous_const_smul r₀).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The inward-pushed torus is radially homotopic to `R.torus a.1 a.2` inside `row3InwardStripMap`. -/
theorem inwardTorus_homotopic_torus {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ < 1)
    (a : PortIndex Q 1) : (inwardTorus Q r₀ hr₀ a).Homotopic (R.torus a.1 a.2) := by
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * r₀ + (t : ℝ)
  have hrad_pos (t : unitInterval) : 0 < rad t := by
    have := unitInterval.nonneg t; have := unitInterval.le_one t; dsimp [rad]; nlinarith
  have hrad_le (t : unitInterval) : rad t ≤ 1 := by
    have := unitInterval.nonneg t; have := unitInterval.le_one t; dsimp [rad]; nlinarith
  have hrad_cont : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val
  have hmem (q : unitInterval × (S1 × S1)) : (rad q.1 • (q.2.1 : ℂ), (q.2.2 : ℂ)) ∈ row3InwardStrip := by
    have h1 := mem_sphere_zero_iff_norm.mp q.2.1.property
    have h2 := mem_sphere_zero_iff_norm.mp q.2.2.property
    refine ⟨?_, by rw [h2]; norm_num,
      smul_ne_zero (hrad_pos q.1).ne' (norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)),
      norm_ne_zero_iff.mp (by rw [h2]; exact one_ne_zero)⟩
    rw [norm_smul, Real.norm_of_nonneg (hrad_pos q.1).le, h1, mul_one]; exact hrad_le q.1
  let track : C(unitInterval × (S1 × S1), row3InwardStrip) :=
    ⟨fun q => ⟨(rad q.1 • (q.2.1 : ℂ), (q.2.2 : ℂ)), hmem q⟩,
      (((hrad_cont.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk hmem⟩
  refine ⟨{
    toContinuousMap := (row3InwardStripMap Q a).comp track
    map_zero_left := fun p => by
      change row3InwardStripMap Q a (track (0, p)) = row3InwardStripMap Q a _
      apply congrArg (row3InwardStripMap Q a); apply Subtype.ext; simp [track, rad]
    map_one_left := fun p => by
      have h : track (1, p) = row3StripTorusPoint p.1 p.2 := by
        apply Subtype.ext; simp [track, rad, row3StripTorusPoint]
      change row3InwardStripMap Q a (track (1, p)) = R.torus a.1 a.2 p
      rw [h]; exact row3InwardStrip_torus_read R a p.1 p.2 }⟩

/-- **Minimal repaired `Row3Geometry` under D6:** identical to `R2.Row3Geometry` except that
`torus_eq` places the torus at interior radius `torus_radius ∈ (2/3, 1)` inside `row3InwardStripMap`,
avoiding the refuted `∂(Handle T)` locus while staying isotopic to `distinguishedTorus`. -/
structure Row3GeometryInward (T : LevelTree) where
  charts : OrientedCharts FourSpace (Handle T)
  base : Complement T
  core : PortIndex T 1 → C(Plane, Complement T)
  core_proper : ∀ a, IsProperMap (core a)
  core_image : ∀ a, Subtype.val '' range (core a) = extendedCoreSet T a
  core_immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 charts) (core a)
  core_regular : ∀ a, (core_immersion a).source.regular = univ
  core_based : ∀ a, BasedSurface (core a) base
  torus_radius : ℝ
  torus_radius_mem : torus_radius ∈ Ioo (2 / 3 : ℝ) 1
  torus : PortIndex T 1 → C(S1 × S1, Complement T)
  torus_eq : ∀ a p, torus a p = inwardTorus T torus_radius
    ⟨by linarith [torus_radius_mem.1], torus_radius_mem.2⟩ a p
  torus_immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 charts) (torus a)
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  single : ∀ a, TransverseSingle (torus_immersion a) (core_immersion a)
  other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))

abbrev coreAmbientInward {Q : LevelTree} (E : Row3GeometryInward Q) :=
  complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 E.charts

def torusTransverseOnceTargetInward : Prop :=
  ∀ T : LevelTree, Nonempty (Row3GeometryInward T)

structure Row3AlgebraicDualOutputInward {T : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3GeometryInward T) where
  sphere : PortIndex T 1 → C(CylinderSphere, Complement T)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface (coreAmbientInward E) (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  pairing : ∀ a b, groupRingPairing (intersections a b) (based a) (E.core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement T) E.base)) else 0

structure Row3WhitneyDualInward {T : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3GeometryInward T) where
  sphere : PortIndex T 1 → C(CylinderSphere, Complement T)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface (coreAmbientInward E) (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  point : ∀ a b, Option (Fin (intersections a b).count)
  point_isSome : ∀ a b, (point a b).isSome ↔ a = b
  paired : ∀ a b, WhitneyPaired (intersections a b) (based a) (E.core_based b) (point a b)

/-- Freedman's paired form yields the group-ring Kronecker pairing (exact reuse of `pairing_of_whitneyPaired`). -/
def Row3WhitneyDualInward.toOutput {T : LevelTree}
    {R : Row3Output (SpinesR3Assembly.finiteSpines T 2)} {E : Row3GeometryInward T}
    (D : Row3WhitneyDualInward R E) : Row3AlgebraicDualOutputInward R E where
  sphere := D.sphere
  from_compression := D.from_compression
  immersion := D.immersion
  regular := D.regular
  based := D.based
  intersections := D.intersections
  pairing a b := by
    rw [pairing_of_whitneyPaired _ _ _ _ (D.paired a b)]
    by_cases h : a = b
    · rw [if_pos ((D.point_isSome a b).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((D.point_isSome a b).mp h')), if_neg h]

def torusCompressionBridgeTargetInward : Prop :=
  ∀ (T : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines T 2))
    (E : Row3GeometryInward T), Nonempty (Row3AlgebraicDualOutputInward R E)

def a9TargetInward : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3GeometryInward Q),
      RootChartsCompatible G.smoothStage E.charts ∧
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) ∧ Nonempty (Row3WhitneyDualInward R E)

/-! ## Globalisation over finitely many GPL windows (using proved `compactWindow_holds` & `globalDiskTransversality_holds`) -/

/-- Any regular immersion of a sphere homotopic to `row3UnfoldedRounded` (hence to the original
compression) admits a finite GPL window covering `univ : Set CylinderSphere` simultaneously with
finite GPL windows on every proper extended core `E.core b ⁻¹' L`. -/
theorem a9_finite_windows_of_unfolded {Q : LevelTree}
    (E : Row3GeometryInward Q) (D : Geometry (coreAmbientInward E))
    {f : C(CylinderSphere, Complement Q)} (S : ImmersedSurface (coreAmbientInward E) f)
    (hS : S.source.regular = univ) (L : Set (Complement Q)) (hL : IsCompact L) :
    (∃ W : Window D S, W.window = (univ : Set CylinderSphere)) ∧
      ∀ b : PortIndex Q 1, ∃ V : Window D (E.core_immersion b), V.window = E.core b ⁻¹' L := by
  refine ⟨compactWindow_holds S D univ isCompact_univ (by rw [hS]), fun b => ?_⟩
  exact compactWindow_holds (E.core_immersion b) D (E.core b ⁻¹' L)
    ((E.core_proper b).isCompact_preimage hL) (by rw [E.core_regular b]; exact subset_univ _)

/-- One global GPL transversality step from an unfolded/smoothed sphere `f` homotopic to
`row3UnfoldedRounded`: produces a time-one native moved immersion with finite transverse
intersections against `E.core_immersion b`, a finite window covering `univ`, and preserves
the literal `Row3WhitneyDual.from_compression` homotopy to `(R.compression a.1 a.2).sphere`. -/
theorem a9_transverse_step_from_unfolded {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3GeometryInward Q)
    (D : Geometry (coreAmbientInward E)) (a b : PortIndex Q 1)
    {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)
    {f : C(CylinderSphere, Complement Q)} (hf : (row3UnfoldedRounded R a hδ hw).Homotopic f)
    (S : ImmersedSurface (coreAmbientInward E) f) (hS : S.source.regular = univ)
    (P : Problem D S (E.core_immersion b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : Result P ε, ∃ W : Window D J.immersion,
      W.window = (univ : Set CylinderSphere) ∧
      ((R.compression a.1 a.2).sphere).Homotopic (moved (J.lift 1) f) := by
  obtain ⟨J⟩ := globalDiskTransversality_holds (Complement Q) CylinderSphere Plane
    (coreAmbientInward E) D f (E.core b) S (E.core_immersion b) P ε hε
  obtain ⟨W, hW⟩ := compactWindow_holds J.immersion D univ isCompact_univ (by rw [J.same_source, hS])
  have hmove : f.Homotopic (moved (J.lift 1) f) := ⟨{
    toContinuousMap := ⟨fun q => J.lift q.1 (f q.2),
      J.lift_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (f.continuous.comp continuous_snd))⟩
    map_zero_left := fun x => by change J.lift 0 (f x) = f x; rw [J.lift_initial 0 le_rfl]; rfl
    map_one_left := fun _ => rfl }⟩
  exact ⟨J, W, hW, ((row3UnfoldedRounded_from_compression R a hδ hw).trans hf).trans hmove⟩

/-! ## Named OPEN remaining obligations from `LANE_STATUS.md` and compiled reductions -/

/-- OPEN: compatible inward Row 3 geometry with normal crossings on the extended cores. -/
def CompatibleInwardGeometryTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ E : Row3GeometryInward Q,
      RootChartsCompatible G.smoothStage E.charts ∧
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a)))

/-- OPEN: smooth rank-2 cap-interior regularization relative to the unfolded collar (`ρ ≤ 3/4`). -/
def CapInteriorSmoothingTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (E : Row3GeometryInward Q) (a : PortIndex Q 1),
    ∃ (f : C(CylinderSphere, Complement Q)) (S : ImmersedSurface (coreAmbientInward E) f),
      S.source.regular = univ ∧
      (row3UnfoldedRounded R a (by norm_num : (0 : ℝ) < 1 / 7) le_rfl).Homotopic f

/-- OPEN: simultaneous GPL transversality across all `b : PortIndex Q 1` + parallel-cap Whitney pairing. -/
def ParallelCapWhitneyPairingTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3GeometryInward Q),
    (∀ a : PortIndex Q 1,
      ∃ (f : C(CylinderSphere, Complement Q)) (S : ImmersedSurface (coreAmbientInward E) f),
        S.source.regular = univ ∧ ((R.compression a.1 a.2).sphere).Homotopic f) →
    Nonempty (Row3WhitneyDualInward R E)

/-- **T3 Reduction 1:** Repaired `torusCompressionBridgeTargetInward` from cap-interior smoothing
and parallel-cap Whitney pairing (using T2 `row3UnfoldedRounded_from_compression` and
`R4DAssembly.pairing_of_whitneyPaired`). -/
theorem torusCompressionBridgeTargetInward_of_parts
    (hcap : CapInteriorSmoothingTarget) (hpair : ParallelCapWhitneyPairingTarget) :
    torusCompressionBridgeTargetInward := by
  intro Q R E
  have hsm : ∀ a : PortIndex Q 1,
      ∃ (f : C(CylinderSphere, Complement Q)) (S : ImmersedSurface (coreAmbientInward E) f),
        S.source.regular = univ ∧ ((R.compression a.1 a.2).sphere).Homotopic f := by
    intro a
    obtain ⟨f, S, hreg, hhom⟩ := hcap Q R E a
    exact ⟨f, S, hreg,
      (row3UnfoldedRounded_from_compression R a (by norm_num : (0 : ℝ) < 1 / 7) le_rfl).trans hhom⟩
  obtain ⟨W⟩ := hpair Q R E hsm
  exact ⟨W.toOutput⟩

/-- **T3 Reduction 2:** Repaired `a9TargetInward` from the three named open obligations + proved
`r2_row3OutputTarget_holds` + T2 `row3UnfoldedRounded_from_compression`. -/
theorem a9TargetInward_of_parts
    (hgeom : CompatibleInwardGeometryTarget)
    (hcap : CapInteriorSmoothingTarget)
    (hpair : ParallelCapWhitneyPairingTarget) :
    a9TargetInward := by
  intro Q G pin
  have hQ : LowNonterminal Q 2 := fun d hd v => G.nonterminal ⟨d, by omega⟩ v
  obtain ⟨R⟩ := r2_row3OutputTarget_holds Q hQ
  obtain ⟨E, hcompat, hN⟩ := hgeom Q G pin
  have hsm : ∀ a : PortIndex Q 1,
      ∃ (f : C(CylinderSphere, Complement Q)) (S : ImmersedSurface (coreAmbientInward E) f),
        S.source.regular = univ ∧ ((R.compression a.1 a.2).sphere).Homotopic f := by
    intro a
    obtain ⟨f, S, hreg, hhom⟩ := hcap Q R E a
    exact ⟨f, S, hreg,
      (row3UnfoldedRounded_from_compression R a (by norm_num : (0 : ℝ) < 1 / 7) le_rfl).trans hhom⟩
  exact ⟨R, E, hcompat, hN, hpair Q R E hsm⟩

end Poincare4D.A9A
