import CleanPhysicalArcsLiteral
import BoundedPlanarArcCore
import FiniteSheetFootCore

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Function Metric
open scoped ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open RegularSphereArcsTakeover (exists_regular_smooth_sphere_arc_avoiding_finset)

theorem actual_clean_physical_arcs : cleanPhysicalArcsTarget := by
  classical
  intro X ι _ S g R hR E hPhysical hSelfSphere hSelfDisk i j hij hi hj
  let D := closedBall (0:ℂ) R
  let gDisk : D → X := fun z => g z.val
  let badSphere : Set (CellBoundary 3) :=
    Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S z.1 = S z.2} ∪
    (fun k : ι => (E k).val.1) '' {k | k ≠ i ∧ k ≠ j}
  let badDisk : Set D :=
    Prod.fst '' {z : D × D | z.1 ≠ z.2 ∧ gDisk z.1 = gDisk z.2} ∪
    (fun k : ι => (E k).val.2) '' {k | k ≠ i ∧ k ≠ j}
  obtain ⟨hBadSphere, hBadDisk, hiSphere, hjSphere, hiDisk, hjDisk, hSepSphere,
      hSepDisk, hPhysicalOn⟩ :=
    actual_finite_sheet_foot (CellBoundary 3) D X ι S gDisk E hPhysical hSelfSphere hSelfDisk
      i j hij
  change badSphere.Finite at hBadSphere
  change badDisk.Finite at hBadDisk
  let Fs := hBadSphere.toFinset
  have hiFs : (E i).val.1 ∉ Fs := by
    simpa only [Fs, Set.Finite.mem_toFinset] using hiSphere
  have hjFs : (E j).val.1 ∉ Fs := by
    simpa only [Fs, Set.Finite.mem_toFinset] using hjSphere
  obtain ⟨Γ, hΓ0, hΓ1, hΓInj, hΓSmooth, hΓRegular, hΓAvoidFin⟩ :=
    exists_regular_smooth_sphere_arc_avoiding_finset Fs (E i).val.1 (E j).val.1 hSepSphere hiFs hjFs
  let badPlane : Set ℂ := Subtype.val '' badDisk
  have hiPlane : (E i).val.2.val ∉ badPlane := by
    rintro ⟨z, hz, h⟩
    exact hiDisk ((Subtype.ext h) ▸ hz)
  have hjPlane : (E j).val.2.val ∉ badPlane := by
    rintro ⟨z, hz, h⟩
    exact hjDisk ((Subtype.ext h) ▸ hz)
  have hSepPlane : (E i).val.2.val ≠ (E j).val.2.val :=
    fun h => hSepDisk (Subtype.ext h)
  obtain ⟨Δ, hΔ0, hΔ1, hΔInj, hΔSmooth, hΔRegular, hΔAvoid⟩ :=
    boundedPlanarArcTarget_holds R hR (E i).val.2.val (E j).val.2.val hi hj hSepPlane
      badPlane (hBadDisk.image Subtype.val) hiPlane hjPlane

  let I : Set ℝ := Icc 0 1
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  let t0 : I := ⟨0, h0⟩
  let t1 : I := ⟨1, h1⟩
  let β : I → D := fun t => ⟨Δ t.val, ball_subset_closedBall (hΔAvoid t.val t.property).1⟩
  have hβInj : Injective β := by
    intro s t h
    exact Subtype.ext (hΔInj (congrArg Subtype.val h))
  have hΓAvoid (t : ℝ) (ht : t ∈ I) : Γ t ∉ badSphere := by
    simpa only [Fs, Set.Finite.mem_toFinset] using hΓAvoidFin t ht
  have hβAvoid (t : I) (_ : t ∈ (univ : Set I)) : β t ∉ badDisk := by
    intro ht
    exact (hΔAvoid t.val t.property).2 ⟨β t, ht, rfl⟩
  obtain ⟨hTraceSphere, hTraceDisk, hCross⟩ :=
    hPhysicalOn ℝ I Γ β I univ 0 1 t0 t1 h0 h1 (mem_univ _) (mem_univ _)
      hΓ0 hΓ1 (Subtype.ext hΔ0) (Subtype.ext hΔ1) hΓInj.injOn hβInj.injOn hΓAvoid hβAvoid
  have hTracePlane : InjOn (g ∘ Δ) I := by
    intro s hs t ht h
    have hSub : (⟨s,hs⟩ : I) = ⟨t,ht⟩ := hTraceDisk (mem_univ _) (mem_univ _) h
    exact congrArg Subtype.val hSub
  refine ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓInj, hΔInj, hΓSmooth, hΔSmooth,
    hΓRegular, hΔRegular, fun t ht => ⟨hΓAvoid t ht, hΔAvoid t ht⟩, hTraceSphere, hTracePlane, ?_⟩
  intro s hs t ht
  simpa only [Subtype.ext_iff] using hCross s hs (⟨t,ht⟩ : I) (mem_univ _)

theorem actual_clean_physical_arcs_literal : cleanPhysicalArcsLiteralTarget :=
  cleanPhysicalArcs_exact.mp actual_clean_physical_arcs

end Poincare4D.ActualRepairedSphereCleanArcs

#print axioms Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.actual_clean_physical_arcs_literal
