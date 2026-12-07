import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- Normal thinning of an exterior grope and its dual cap, simultaneously
preserving their common attaching-region image, core map, and all clearance
properties inherited from the original carrier. -/
theorem cdxUltra3A_thin_exterior_dual
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 3) (C : SmoothCap4D b)
    (hCinj : InjOn C.disc.framing univ)
    (hInter : G.bodyCarrier ∩ range C.disc.framing = range b.map)
    (hOpen : Disjoint G.openCapsCarrier (range C.disc.framing))
    {Z : Set M} (hZ : IsClosed Z)
    (hCoreZ : Disjoint (range C.disc.core) Z) :
    ∃ (b' : FramedDiskBoundary M K) (G' : SmoothModelGrope4D b' 3) (C' : SmoothCap4D b'),
      G'.carrier ⊆ G.carrier ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      InjOn C'.disc.framing univ ∧
      G'.bodyCarrier ∩ range C'.disc.framing = range b'.map ∧
      Disjoint G'.openCapsCarrier (range C'.disc.framing) ∧
      Disjoint (range C'.disc.framing) Z ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) := by
  have hFar (u : ClosedD2) (_ : ∀ k : Fin 0,
      (fun _ : Fin 0 => (1 : ℝ)) k ≤ ‖(u : Euc2) - (Fin.elim0 k : ClosedD2)‖) :
      C.disc.core u ∉ Z := fun hz => disjoint_left.mp hCoreZ (mem_range_self u) hz
  obtain ⟨ρ, hρ0, hρ32, hρZ⟩ := fplus_subCap_far_disj_closed C hZ
    (fun k : Fin 0 => k.elim0) (fun _ => 1) hFar
  have h0 : |(0 : ℝ)| ≤ gropeShiftBound 3 := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let b' := b.subDisc (α := 0) (by norm_num) hρ0 hρ32
  let C' : SmoothCap4D b' := C.subCap (α := 0) (by norm_num) hρ0 hρ32
  let SG := G.subGrope h0 hρ0 hρ32
  let G' : SmoothModelGrope4D b' 3 := SG.1
  have hCRng : range C'.disc.framing ⊆ range C.disc.framing :=
    C.subCap_range_subset (α := 0) (by norm_num) hρ0 hρ32
  have hGBody : G'.bodyCarrier ⊆ G.bodyCarrier := SG.2.1
  have hGCaps : G'.capsCarrier ⊆ G.capsCarrier := SG.2.2.1
  have hGOpen : G'.openCapsCarrier ⊆ G.openCapsCarrier := SG.2.2.2.1
  have hCExt (z : Euc4) : C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)) := by
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0, Real.sin 0 + ρ * (euc4ToEuc2Prod z).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  let q (s : StandardHandle) : StandardHandle :=
    (s.1, ⟨ρ • s.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      nlinarith only [hρ0, hρ32, norm_nonneg s.2.1, mem_closedBall_zero_iff.mp s.2.2])⟩)
  have hfr (p : StandardHandle) : C'.disc.framing p = C.disc.framing (q p) := by
    rw [← C'.disc.extMap_eq p, hCExt, ← C.disc.extMap_eq (q p)]
    dsimp [handleToEuc4, q]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨b', G', C', union_subset_union hGBody hGCaps, hCRng, ?_, ?_,
    hOpen.mono hGOpen hCRng, ?_, ?_, step1_subCap_zero_core C hρ0 hρ32⟩
  · intro p _ s _ hEq
    have hqs := hCinj (mem_univ _) (mem_univ _) ((hfr p).symm.trans (hEq.trans (hfr s)))
    have hfst := congrArg (fun x : StandardHandle => x.1) hqs
    have hsnd := congrArg (fun x : StandardHandle => (x.2 : Euc2)) hqs
    exact Prod.ext (show p.1 = s.1 from hfst)
      (Subtype.ext (smul_right_injective Euc2 hρ0.ne' hsnd))
  · apply Subset.antisymm
    · rintro x ⟨hxG, p, rfl⟩
      have hxI : C'.disc.framing p ∈ G.bodyCarrier ∩ range C.disc.framing :=
        ⟨hGBody hxG, hCRng (mem_range_self p)⟩
      rw [hInter] at hxI
      obtain ⟨t, ht⟩ := hxI
      have hEq : C.disc.framing t.1 = C.disc.framing (q p) :=
        (C.disc.agrees_boundary t).trans (ht.trans (hfr p))
      have hq := hCinj (mem_univ _) (mem_univ _) hEq
      have hp : p.1.1 ∈ sphere (0 : Euc2) 1 := by
        have h := congrArg (fun x : StandardHandle => (x.1 : Euc2)) hq
        exact h ▸ t.2
      exact ⟨⟨p,hp⟩, (C'.disc.agrees_boundary ⟨p,hp⟩).symm⟩
    · intro x hx
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G' hx, ?_⟩
      rcases hx with ⟨t,rfl⟩
      exact ⟨t.1, C'.disc.agrees_boundary t⟩
  · refine hρZ.mono_left ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨p, (fun k => k.elim0), rfl⟩
  · funext u
    unfold discCoreMap4D
    rw [hCExt, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_thin_exterior_dual
