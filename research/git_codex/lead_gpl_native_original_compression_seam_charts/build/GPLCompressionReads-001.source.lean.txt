import GPLCompressionMeridian
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped ContDiff
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {X : Type*} [TopologicalSpace X] {τ : C(S1 × S1, X)}
  (K : TorusCompression τ)

/-- Evaluation of the frozen closed-cover paste on the original pieces. -/
theorem compressionSphere_piece (b : Bool) (p : CylinderSphere) (hp : p ∈ TorusCompression.piece b) :
    K.sphere p = K.pieceMap b ⟨p, hp⟩ :=
  ContinuousMap.liftClosedCover_coe (S := TorusCompression.piece) (φ := K.pieceMap)
    (hφ := K.pieceMap_compatible) (hcov := TorusCompression.piece_cover)
    (hclosed := TorusCompression.isClosed_piece) (hfinite := locallyFinite_of_finite _) ⟨p, hp⟩

theorem compressionSphere_cap (p : CylinderSphere) (hp : p ∈ TorusCompression.piece false) :
    K.sphere p = K.cap p.val.1 :=
  compressionSphere_piece K false p hp

theorem compressionSphere_side (p : CylinderSphere) (hp : p ∈ TorusCompression.piece true) :
    K.sphere p = τ (⟨(p.val.1 : ℂ), mem_sphere_zero_iff_norm.mpr hp⟩, turn K.phase p.val.2) :=
  compressionSphere_piece K true p hp

/-- The same angular read of the actual side, extended to a real argument
through the existing periodic circle map. -/
def compressionPhase (c : S1) (t : ℝ) : S1 :=
  ⟨(c : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp c.property,
      Circle.norm_coe, mul_one]⟩

theorem compressionPhase_one_add (c : S1) (t : ℝ) :
    compressionPhase c (1 + t) = compressionPhase c t := by
  apply Subtype.ext
  change (c : ℂ) * (Circle.exp (2 * Real.pi * (1 + t)) : ℂ) =
    (c : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ)
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, one_mul]

theorem compressionMeridian_cap_same (u : S1) {s : ℝ} (hs : 0 ≤ s) :
    K.sphere (compressionMeridian u false s) = K.sphere (compressionMeridian u true s) := by
  rw [compressionSphere_cap K _ (compressionMeridian_caps u false hs),
    compressionSphere_cap K _ (compressionMeridian_caps u true hs)]
  rfl

theorem compressionMeridian_torus (u : S1) (upper : Bool) {s : ℝ} (hs : s ≤ 0) (h₀ : -1 ≤ s) :
    K.sphere (compressionMeridian u upper s) =
      τ (u, compressionPhase K.phase (if upper then s / 2 else -s / 2)) := by
  rw [compressionSphere_side K _ (compressionMeridian_side u upper hs)]
  have hu : (⟨((compressionMeridian u upper s).val.1 : ℂ),
      mem_sphere_zero_iff_norm.mpr (compressionMeridian_side u upper hs)⟩ : S1) = u :=
    compressionMeridian_rim u upper hs
  rw [hu]
  change τ (u, compressionPhase K.phase ((compressionMeridian u upper s).val.2 : ℝ)) = _
  rw [compressionMeridian_height u upper hs h₀]
  cases upper
  · rfl
  · exact congrArg (fun v : S1 => τ (u, v)) (compressionPhase_one_add K.phase (s / 2))

/-- In any common ambient coordinate read at the rim, the two total
meridian derivatives cannot both exist when the periodic side velocity
is nonzero. Both cap traces are literally the same, and the two
cylinder traces run with opposite velocities. -/
theorem compressionMeridian_derivative_conflict
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (read : X → V) (u : S1) {v : V}
    (hv : HasDerivAt (fun s : ℝ => read (τ (u, compressionPhase K.phase (s / 2)))) v 0)
    (hn : v ≠ 0) :
    ¬ (DifferentiableAt ℝ (fun s : ℝ => read (K.sphere (compressionMeridian u false s))) 0 ∧
      DifferentiableAt ℝ (fun s : ℝ => read (K.sphere (compressionMeridian u true s))) 0) := by
  let upper := fun s : ℝ => read (K.sphere (compressionMeridian u true s))
  let lower := fun s : ℝ => read (K.sphere (compressionMeridian u false s))
  let side := fun s : ℝ => read (τ (u, compressionPhase K.phase (s / 2)))
  intro ⟨hl, hu⟩
  have hsideU : upper =ᶠ[𝓝[Iic 0] (0 : ℝ)] side := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Ioi (-1) by norm_num))] with s hs h₀
    exact congrArg read (compressionMeridian_torus K u true hs h₀.le)
  have hsideL : lower =ᶠ[𝓝[Iic 0] (0 : ℝ)] (fun s => side (-s)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Ioi (-1) by norm_num))] with s hs h₀
    exact congrArg read (compressionMeridian_torus K u false hs h₀.le)
  have hcap : lower =ᶠ[𝓝[Ici 0] (0 : ℝ)] upper := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrArg read (compressionMeridian_cap_same K u hs)
  have hneg : HasDerivAt (fun s => side (-s)) (-v) 0 := by
    have h := HasDerivAt.comp_const_sub (0 : ℝ) (0 : ℝ) (by simpa only [sub_zero] using hv)
    simpa only [zero_sub] using h
  have hu' : deriv upper 0 = v := by
    have h := hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hsideU (show (0 : ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)
    exact (hu.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hl' : deriv lower 0 = -v := by
    have h := hneg.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hsideL (show (0 : ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)
    exact (hl.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Iic 0))
  have he : deriv lower 0 = deriv upper 0 := by
    have h := hu.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hcap
      (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    exact (hl.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h_v : v = -v := hu'.symm.trans (he.symm.trans hl')
  apply hn
  have hh : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h_v]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem row3Compression_torus_eq {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) : R.torus a.1 a.2 = E.torus a := by
  apply ContinuousMap.ext
  intro q
  exact Subtype.ext ((R.torus_eq a.1 a.2 q).trans (E.torus_eq a q).symm)

/-- The original torus used in the compression possesses the admitted
smooth rank-two reads in the actual Row3 torus atlas. -/
theorem row3Compression_torus_nativeRead {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (q : S1 × S1) :
    let U := (E.torus_immersion a).source
    let f := R.torus a.1 a.2
    let F := sheetCoordinates (Row4Design.coreAmbient E) U f q (f q)
    ContDiffAt ℝ ∞ F (U.chart q q) ∧
      Function.Injective (fderiv ℝ F (U.chart q q)) := by
  have hq : q ∈ (E.torus_immersion a).source.regular := by rw [E.torus_regular]; trivial
  dsimp only
  rw [row3Compression_torus_eq R E a]
  exact ⟨(E.torus_immersion a).smooth q hq, (E.torus_immersion a).rank_two q hq⟩

/-- The actual Row3 torus supplies ambient regularity on the closed
cylinder side, including both rims. -/
theorem row3Compression_side_regular {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (p : CylinderSphere) (hp : p ∈ TorusCompression.piece true) :
    (Row4Design.coreAmbient E).into ((R.compression a.1 a.2).sphere p) ∈
      (Row4Design.coreAmbient E).charts.regular := by
  let q : S1 × S1 := (⟨(p.val.1 : ℂ), mem_sphere_zero_iff_norm.mpr hp⟩,
    turn (R.compression a.1 a.2).phase p.val.2)
  have he : R.torus a.1 a.2 q = E.torus a q := congrArg (fun f => f q)
    (row3Compression_torus_eq R E a)
  rw [compressionSphere_side _ _ hp]
  change (Row4Design.coreAmbient E).into (R.torus a.1 a.2 q) ∈ _
  rw [he]
  apply (E.torus_immersion a).image_regular
  rw [E.torus_regular]
  trivial

end Poincare4D.Thm51Rows34
