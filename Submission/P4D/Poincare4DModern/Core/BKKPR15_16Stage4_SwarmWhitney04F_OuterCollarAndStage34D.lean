import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E9_WhitneyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04F — wiring the Whitney family into `Stage3CleanDualOutput` (outer collar NOT built)

Module 04E9 produces, unconditionally and at the exact types, seven of the fifteen Whitney/collar
fields of `SwarmW02WhitneyDiscData`: `b_W`, `whitney`, `whitney_small`, `whitney_lf`,
`whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp`. This module packages the eight
remaining fields as ONE structure `SwarmW04FCollarData F b_W`:
- `b_W_pw`;
- `b_W_K`;
- `outerCollar`;
- `pair_in_collar`;
- `collar_in_N`: the collar lies in A4's neighbourhood `N k`.

From `collar_in_N`, Module 04's `swarmW04_collar_bookkeeping` derives the four collar bookkeeping
fields (`outerCollar_small`, `_lf`, `_pw`, `_avoid_bdy`).

- `SwarmW04EGPFamily.whitneyData_of_collar`: Whitney family + collar data ⇒
  `SwarmW02WhitneyDiscData A.F (stage4PieceRadius_A3 η_fill) F.D.pair`.
- **`swarmW04F_stage3_of_collar`**: ⇒ `Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)`
  keeping the cores of `A` (via Module 02's `swarmW02_exists_cleanDualOutput_of_A4`).

**This is a reduction, not a producer.** `SwarmW04FCollarData` is NOT constructed here. The
obstruction (see the report, §0000.7): the seam `b_W k` is the level-`κ` circle in A4's generic inner
disc. The collar must be an EMBEDDING of the thickened band from level `κ/2` to the lens boundary,
and the A4 family record does not exclude double points of the Whitney disc in that band. It also
does not exclude intersections between the bands of different pairs (`b_W_pw`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Collar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **The outer-collar data still missing** for the Whitney obligation, relative to a Whitney
boundary family `b_W` of the general-position A4 family `F`. -/
structure SwarmW04FCollarData {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A)
    (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F)) where
  b_W_pw : Pairwise (fun k l => Disjoint (Set.range (b_W k).map) (Set.range (b_W l).map))
  b_W_K : F.D.κ → FramedDiskBoundary M K
  outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k)
  pair_in_collar : ∀ k s,
    (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
      (outerCollar k).collarMap '' outerCollarClosedHalf
  collar_in_N : ∀ k, Set.range (outerCollar k).collarMap ⊆ F.N k

/-- **Whitney family + collar data ⇒ the Whitney obligation data.** -/
def SwarmW04EGPFamily.whitneyData_of_collar {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A)
    (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
    (Wd : ∀ k, CInfFramedDisc (b_W k))
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite)
    (C : SwarmW04FCollarData F b_W) :
    SwarmW02WhitneyDiscData A.F (stage4PieceRadius_A3 η_fill) F.D.pair :=
  have hbk := swarmW04_collar_bookkeeping F.N_small (swarmW04_loopRadius_le_piece η_fill) F.N_lf
    F.N_pw (fun k => (F.N_avoid k).mono_right Set.subset_union_left)
    (c := fun k => (C.outerCollar k).collarMap) C.collar_in_N
  { b_W := b_W
    b_W_pw := C.b_W_pw
    whitney := Wd
    whitney_small := hsmall
    whitney_lf := hlf
    whitney_bij_fderiv := hbij
    whitney_dp_open := hdo
    whitney_finite_dp := hdf
    b_W_K := C.b_W_K
    outerCollar := C.outerCollar
    pair_in_collar := C.pair_in_collar
    outerCollar_small := hbk.1
    outerCollar_lf := hbk.2.1
    outerCollar_pw := hbk.2.2.1
    outerCollar_avoid_bdy := hbk.2.2.2 }

/-- **`Stage3CleanDualOutput` from the Whitney family and the collar data**, keeping the disc and
dual cores of `A`. -/
theorem swarmW04F_stage3_of_collar (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (F : SwarmW04EGPFamily A)
    (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
    (Wd : ∀ k, CInfFramedDisc (b_W k))
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite)
    (C : SwarmW04FCollarData F b_W) :
    ∃ S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) :=
  swarmW02_exists_cleanDualOutput_of_A4 A (swarmW02_cassonRadius_le_piece η_fill) F.D
    (F.whitneyData_of_collar b_W Wd hsmall hlf hbij hdo hdf C)

/-- **Reduction of `Stage3CleanDualOutput` to the outer collar alone.** For every Casson datum,
`Stage3CleanDualOutput` (with the cores of `A`) follows as soon as SOME general-position A4 family and
SOME Whitney disc family with the seven Whitney fields (which Module 04E9 produces
unconditionally) carry collar data. -/
theorem swarmW04F_stage3_of_exists_collar (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (hC : ∃ (F : SwarmW04EGPFamily A)
      (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (Wd : ∀ k, CInfFramedDisc (b_W k)),
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap)
          (handleToEuc4 p))) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      Nonempty (SwarmW04FCollarData F b_W)) :
    ∃ S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) := by
  obtain ⟨F, b_W, Wd, hsmall, hlf, hbij, hdo, hdf, ⟨C⟩⟩ := hC
  exact swarmW04F_stage3_of_collar η_fill P A F b_W Wd hsmall hlf hbij hdo hdf C

end Collar

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SwarmW04EGPFamily.whitneyData_of_collar
#print axioms Poincare4DModern.Core.swarmW04F_stage3_of_collar
#print axioms Poincare4DModern.Core.swarmW04F_stage3_of_exists_collar
