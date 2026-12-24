import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FiniteBodySurgery4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Strengthening of the body-relative route obstruction from the zero
sheet to every normal fiber of the native full framed cap. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Geometry
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The entire fiber of the native cap chart over the base boundary
is contained in the protected old body, not merely its zero section. -/
theorem sepHeight2_normalBoundary_mem_body
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (z : Euc4) (hBase : ‖(euc4ToEuc2Prod z).1‖ = 1)
    (hNormal : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    C.disc.extMap z ∈ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  let p : StandardHandle :=
    (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hBase.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hNormal⟩)
  let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hBase⟩
  have hz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  apply height2CapBoundary_subset_body G i
  refine ⟨q,?_⟩
  rw [← C.disc.agrees_boundary q,← C.disc.extMap_eq q.1]
  exact congrArg C.disc.extMap hz

/-- A connected set in the native framed normal tube going from base
radius below one to base radius above one necessarily meets the old
body. This is independent of the choice of guiding arc, and allows
the normal coordinate to move arbitrarily within the closed fiber. -/
theorem sepHeight2_nativeNormalExit_hits_body
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (L : Set Euc4) (hL : IsPreconnected L)
    (hIn : ∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hOut : ∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hNormal : ∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ∃ z ∈ L, C.disc.extMap z ∈ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  obtain ⟨a,ha,hain⟩ := hIn
  obtain ⟨d,hd,hdout⟩ := hOut
  have hc : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) :=
    (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm
  obtain ⟨z,hz,hzbase⟩ :=
    hL.intermediate_value ha hd hc.continuousOn (show (1 : ℝ) ∈
      Icc ‖(euc4ToEuc2Prod a).1‖ ‖(euc4ToEuc2Prod d).1‖ from ⟨hain.le,hdout.le⟩)
  exact ⟨z,hz,sepHeight2_normalBoundary_mem_body G i C z hzbase (hNormal z hz)⟩

/-- Even moving off the zero sheet and choosing an arbitrarily long
arc in the native normal chart cannot meet the proposed protected
exit specification if the arc remains in the original normal fibers. -/
theorem sepHeight2_no_nativeNormalExit_in_exterior
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (L : Set Euc4) (hL : IsPreconnected L)
    (hIn : ∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hOut : ∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hNormal : ∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (U : Set M) (hU : Disjoint U G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ C.disc.extMap '' L ⊆ U := by
  intro hSub
  obtain ⟨z,hz,hBody⟩ := sepHeight2_nativeNormalExit_hits_body G i C L hL hIn hOut hNormal
  exact Set.disjoint_left.mp hU (hSub ⟨z,hz,rfl⟩) hBody

/-- There are infinitely many old-body parameters on every top
cap, so the finite-bad-parameter premise of the iterated across-caps
engine fails, even if the room is enlarged. -/
theorem sepHeight2_protectedParams_infinite
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (Z : Set M) (hZ : G.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Z) :
    {u : Euc2 | u ∈ ClosedD2 ∧ C.zeroSheetPush u ∈ Z}.Infinite := by
  have hSphere : (BoundaryS1 : Set Euc2).Infinite := by
    let e : Euc2 := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have he0 : e 0 = 1 := by simp [e]
    have h₁ : e ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr he
    have h₂ : -e ∈ BoundaryS1 := mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,he])
    have hc : IsPreconnected (BoundaryS1 : Set Euc2) :=
      isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc2),finrank_euclideanSpace_fin]
        norm_num) 0 1
    have hproj := hc.intermediate_value (f := fun u : Euc2 => u 0) h₂ h₁
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
    have hI : Icc (-1 : ℝ) 1 ⊆ (fun u : Euc2 => u 0) '' BoundaryS1 := by
      simpa [he0] using hproj
    intro hfin
    exact (Icc_infinite (by norm_num : (-1 : ℝ) < 1)) ((hfin.image _).subset hI)
  apply hSphere.mono
  intro u hu
  exact ⟨sphere_subset_closedBall hu,hZ
    (sepHeight2_boundary_zeroSheet_mem_body G i C u (mem_sphere_zero_iff_norm.mp hu))⟩

end Geometry

section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- The obstacle holds in the exact V3 working set, not only in an
abstract body-free region or a weakened transverse-copy interface. -/
theorem sepV3_no_nativeNormalExit_in_surgeryOpen
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k) (k l : OG.κ)
    (i : Height2CapIndex (G_W l))
    (L : Set Euc4) (hL : IsPreconnected L)
    (hIn : ∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hOut : ∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hNormal : ∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ¬ ((Cgen l).cap i).disc.extMap '' L ⊆ sepSurgeryOpen Q k := by
  apply sepHeight2_no_nativeNormalExit_in_exterior (G_W l) i ((Cgen l).cap i)
    L hL hIn hOut hNormal
  exact Set.disjoint_left.mpr fun x hx hb =>
    hx.2 (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))

end V3
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepHeight2_normalBoundary_mem_body
#print axioms Poincare4DModern.Core.sepHeight2_nativeNormalExit_hits_body
#print axioms Poincare4DModern.Core.sepHeight2_no_nativeNormalExit_in_exterior
#print axioms Poincare4DModern.Core.sepV3_no_nativeNormalExit_in_surgeryOpen

#print axioms Poincare4DModern.Core.sepHeight2_protectedParams_infinite
