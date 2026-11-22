import B2SManifoldCurveBoundaryRank
import Lean

open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

section ExactType

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

example (D : DiskInput L) (f : ℂ → L)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (e : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞)
    (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hChart : MapsTo f K e.source) (hV : MapsTo f K D.V)
    (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set L)
    (hB : ∀ j, IsCompact (B j)) (hO : ∀ j, IsOpen (O j))
    (hBO : ∀ j, MapsTo f (B j) (O j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℂ → L) (χ : ℂ → ℝ) (v : E4),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∩ f ⁻¹' e.source ∧
      ‖v‖ < ε ∧ g = e.patchMap f (fun z => e (f z) + χ z • v) ∧
      (∀ z ∈ tsupport χ,
        e (f z) + χ z • v ∈ e.target ∧ g z = e.symm (e (f z) + χ z • v)) ∧
      (∀ z ∉ tsupport χ, g =ᶠ[𝓝 z] f) ∧ MapsTo g K (D.V \ D.A) ∧
      ∀ j, MapsTo g (B j) (O j) :=
  exists_manifold_curve_clear_tile D f hf e K U hK hU hKU hChart hV ι B O hB hO hBO hε

variable [IsManifold 𝓘(ℝ,E4) ∞ L]

example (D : DiskInput L) (f : ℂ → L) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (htrack : f '' closedBall 0 1 ⊆ D.V) (hboundary : ∀ z : Circle, f z.val = D.F z.val) :
    ∃ (g : ℂ → L) (C O : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ IsCompact C ∧ C ⊆ ball 0 1 ∧
      (∀ z ∉ C, g =ᶠ[𝓝 z] f) ∧ (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧
      IsOpen O ∧ sphere 0 1 ⊆ O ∧ EqOn g f O ∧
      (∀ z ∈ O, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z) :=
  manifold_disk_curve_avoidance D f hf htrack hboundary

example (D : DiskInput L) :
    ∃ g : ℂ → L, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧ g '' closedBall 0 1 ⊆ D.V \ D.A := by
  obtain ⟨g,_,_,hg,_,_,_,hb,ht,_⟩ :=
    manifold_disk_curve_avoidance D D.F D.smooth D.track_in (fun _ => rfl)
  exact ⟨g,hg,hb,ht⟩

-- Preserve the rank supplied by a previous boundary repair, on one open set.
example (D : DiskInput L) (f : ℂ → L) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (htrack : f '' closedBall 0 1 ⊆ D.V) (hboundary : ∀ z : Circle, f z.val = D.F z.val)
    (U : Set ℂ) (hU : IsOpen U) (hCircle : sphere 0 1 ⊆ U)
    (hRank : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z)) :
    ∃ (g : ℂ → L) (N : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧ g '' closedBall 0 1 ⊆ D.V \ D.A ∧
      IsOpen N ∧ sphere 0 1 ⊆ N ∧ EqOn g f N ∧
      (∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) := by
  obtain ⟨g,_,O,hg,_,_,_,hb,ht,hO,hCircleO,hEq,hDeriv⟩ :=
    manifold_disk_curve_avoidance D f hf htrack hboundary
  refine ⟨g,U ∩ O,hg,hb,ht,hU.inter hO,fun _ hz => ⟨hCircle hz,hCircleO hz⟩,
    fun _ hz => hEq hz.2,?_⟩
  intro z hz
  rw [hDeriv z hz.2]
  exact hRank z hz.1

end ExactType

example {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] [IsManifold 𝓘(ℝ,E4) ∞ L]
    [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : Set ℂ) (hR : IsOpen R) (hCircle : sphere 0 1 ⊆ R) :
    ∃ (g : ℂ → L) (N C : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      IsOpen N ∧ sphere 0 1 ⊆ N ∧ N ⊆ R ∧
      IsCompact C ∧ C ⊆ R ∪ ball 0 1 ∧
      (∀ z ∉ C, g =ᶠ[𝓝 z] D.F) ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧ g '' N ⊆ D.V \ D.A ∧
      (∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) :=
  exists_manifold_disk_avoiding_with_boundary_rank D R hR hCircle

#check exists_small_chart_curve_avoiding_vector
#check exists_manifold_curve_clear_tile
#check exists_manifold_curve_clear_finite_tiles
#check manifold_disk_curve_avoidance
#check exists_manifold_disk_avoiding_with_boundary_rank
#print axioms exists_small_chart_curve_avoiding_vector
#print axioms exists_manifold_curve_clear_tile
#print axioms exists_manifold_curve_clear_finite_tiles
#print axioms manifold_disk_curve_avoidance
#print axioms exists_manifold_disk_avoiding_with_boundary_rank

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let disk := ns ++ `DiskInput
  let cover := disk ++ `curve_cover
  let parameters := ns ++ `exists_small_chart_curve_avoiding_vector
  let tile := ns ++ `exists_manifold_curve_clear_tile
  let iteration := ns ++ `exists_manifold_curve_clear_finite_tiles
  let terminal := ns ++ `manifold_disk_curve_avoidance
  let combined := ns ++ `exists_manifold_disk_avoiding_with_boundary_rank
  let boundaryRank := ns ++ `ManifoldRank.boundaryRankTarget_holds
  let patch := `PartialDiffeomorph.exists_pos_contMDiffOn_patchMap_bump
  let chart := `DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart
  let tube := `Poincare4D.FiniteNativePatchFamily.compact_parameter_open_tube
  let jacobian := `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
  for (n,m) in #[(disk,`B2SLocalStatements),(cover,`B2SLocalStatements),
      (disk ++ `boundary_avoids,`B2SLocalStatements),(disk ++ `V,`B2SLocalStatements),
      (disk ++ `A,`B2SLocalStatements),(ns ++ `exists_disk_avoiding_shift,`B2SDiskCurveShift),
      (patch,`DifferentialGeometry.Topology.Manifold.MapPerturbation),
      (chart,`DifferentialGeometry.Topology.Manifold.PartialDiffeomorph),
      (tube,`CompactParameterTube),(jacobian,`Mathlib.MeasureTheory.Function.Jacobian),
      (boundaryRank,`B2SManifoldBoundaryRank)] do
    let some idx := env.getModuleIdxFor? n | throwError "CURVE_AVOIDANCE_MISSING_BINDING {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "CURVE_AVOIDANCE_WRONG_BINDING {n}"
  for (n,deps) in #[(tile,#[parameters,cover,patch,tube]),(iteration,#[tile]),
      (terminal,#[iteration,chart,disk ++ `boundary_avoids,`Filter.EventuallyEq.mfderiv_eq]),
      (combined,#[boundaryRank,terminal])] do
    let some ci := env.find? n | throwError "CURVE_AVOIDANCE_MISSING_PROOF {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "CURVE_AVOIDANCE_MISSING_TERM {n}"
    for dep in deps do
      unless v.getUsedConstants.contains dep do
        throwError "CURVE_AVOIDANCE_MISSING_DIRECT_DEPENDENCY {n} {dep}"
  let modules : Array Name := #[`B2SManifoldCurveParameters,`B2SManifoldCurveTile,
    `B2SManifoldCurveIteration,`B2SManifoldCurveAvoidance,`B2SManifoldCurveBoundaryRank]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "CURVE_AVOIDANCE_MISSING_MODULE {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "CURVE_AVOIDANCE_EMPTY_MODULE {m}"
    owned := owned ++ names
    logInfo m!"CURVE_AVOIDANCE_MODULE {m} OWNED {names.size}"
  for n in owned do
    let some ci := env.find? n | throwError "CURVE_AVOIDANCE_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "CURVE_AVOIDANCE_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "CURVE_AVOIDANCE_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "CURVE_AVOIDANCE_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "CURVE_AVOIDANCE_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless seen.contains jacobian do throwError "CURVE_AVOIDANCE_MISSING_JACOBIAN"
  unless allowed.all (fun n => axioms.contains n) do throwError "CURVE_AVOIDANCE_STANDARD_AXIOM_SET"
  logInfo "CURVE_AVOIDANCE_EXACT_TYPES_AND_FROZEN_DEPENDENCIES_PASS"
  logInfo m!"CURVE_AVOIDANCE_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
