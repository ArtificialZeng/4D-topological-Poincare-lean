import ResidualQuotient

/-!
# CL-ACTUAL-4D-BOUNDARY-TRACE, CP0: the original one-cap boundary iff

Root dispatch `c1a237c59`, CP0. For EVERY parent kink count `n`, every sign, every cap `k`, every child kink count `m`
(including `m = 0`) and EVERY point of the child handle, including the attaching/coattaching seam rim:

  `cap sign k m x ∈ boundarySet n ↔ x ∈ range (cofaceParam m)`   (**`cap_mem_boundary_iff`**).

* The coface ⟹ boundary direction is the existing `cap_cofaceParam` with `multiCoface_mem_boundary`.
* The REVERSE direction (the real obligation) goes through the ORIGINAL maps:
  1. `cap_eq_block`: `cap sign k m x = finitePair (filledBlock k (capCell x))`, where `capCell x` is the local child
     cell at `localChildCoordinates (capCoordinates m x)` (library `filledBlock_child`). No `Classical.choose`
     witness is evaluated.
  2. `block_mem_boundary_iff` (MC1) puts the local-pair normal on the normal circle, so the local pair point is on
     `boundarySet 1`.
  3. Invariance of domain (`localPair_mem_boundary_iff`, through the library `homeomorph_mem_bidiskBoundary_iff`)
     puts the cell on the library filled boundary. `localPair` is NEVER assumed to preserve the normal coordinate.
  4. `cell_mem_filledBoundary_iff` puts the child normal on its circle, and `capCell_normal` reads it back as the
     original normal coordinate of `x`.
* `cap_mem_coface_iff`: since a cap misses the WHOLE parent attaching torus (library `outer_not_mem_cap`), a cap
  point is in the parent's coattaching solid torus iff its child point is in the child's.

No boundary preservation, unknottedness, normal form or cap recognition is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryTrace

open Set Metric Topology Function
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualMultiChildFramed
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.CoreFramedTubeBridge

variable {n : ℕ}

/-- The original normal coordinate survives the cap coordinates, for every child kink count. -/
theorem zeroHomeomorph_capCoordinates_snd (m : ℕ) (x : CompactHandle m) :
    ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates m x)).2 : ℂ) = (x.2 : ℂ) :=
  congrArg (fun y : CompactHandle 0 => ((y.2 : closedBall (0 : ℂ) GlobalSelfPlumbing.normalRadius) : ℂ))
    ((zeroParentCoordinates Fin.elim0).apply_symm_apply (CassonMarkedFamily.Arbitrary.baseRescale m x))

/-- The local child cell of a cap point, through the ORIGINAL `capCoordinates` and `localChildCoordinates`. -/
def capCell (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) : LocalFilled sign k :=
  adjunctionCell (ReferenceCancellation.attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
    (SingleKinkCancellation.restrictedTube (sign k)
      (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt (sign k))).le))
    (localChildCoordinates sign k (CassonDesignRealization.ArbitraryTree.capCoordinates m x))

/-- **The original cap is the block image of its local child cell.** -/
theorem cap_eq_block (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) :
    CassonDesignRealization.ArbitraryTree.cap sign k m x = finitePair sign (filledBlock sign k (capCell sign k m x)) := by
  change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
      ⟨k, CassonDesignRealization.ArbitraryTree.capCoordinates m x⟩) =
    finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
      ⟨k, (localChildCoordinates sign k).symm
        (localChildCoordinates sign k (CassonDesignRealization.ArbitraryTree.capCoordinates m x))⟩)
  rw [Homeomorph.symm_apply_apply]

/-- The child normal coordinate of the cap cell is the original normal coordinate, rescaled to the block radius. -/
theorem capCell_normal (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) :
    ((localChildCoordinates sign k (CassonDesignRealization.ArbitraryTree.capCoordinates m x)).2 : ℂ) =
      (ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius) • (x.2 : ℂ) := by
  change (ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius) •
    ((FiniteKinkPlumbing.zeroHomeomorph FiniteSingleCancellation.zeroSign
      (CassonDesignRealization.ArbitraryTree.capCoordinates m x)).2 : ℂ) = _
  rw [zeroHomeomorph_capCoordinates_snd]

/-- A handle point whose normal is on the normal circle is an original coface point. -/
theorem mem_range_cofaceParam_of_normal {q : ℕ} (x : CompactHandle q)
    (hn : ‖(x.2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius) : x ∈ range (cofaceParam q) :=
  ⟨cofaceInv q ⟨⟨x, Or.inr hn⟩, hn⟩,
    congrArg (fun y : CofacePart q => (y.1.1 : CompactHandle q)) (cofaceMap_cofaceInv q ⟨⟨x, Or.inr hn⟩, hn⟩)⟩

/-- **The original one-cap boundary iff.** -/
theorem cap_mem_boundary_iff (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) :
    CassonDesignRealization.ArbitraryTree.cap sign k m x ∈ boundarySet n ↔ x ∈ range (cofaceParam m) := by
  constructor
  · intro hx
    rw [cap_eq_block, block_mem_boundary_iff] at hx
    have h1 : localPair sign k (capCell sign k m x) ∈ boundarySet 1 := Or.inr hx
    have h2 : capCell sign k m x ∈ LocalBoundary sign k := (localPair_mem_boundary_iff sign k _).1 h1
    have h3 : ‖((localChildCoordinates sign k (CassonDesignRealization.ArbitraryTree.capCoordinates m x)).2 : ℂ)‖ =
        ExplicitFiniteGeneratorTubes.radius sign k :=
      (cell_mem_filledBoundary_iff (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
        (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt (sign k))).le)
        _ _).1 h2
    have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have hnr : (0 : ℝ) < GlobalSelfPlumbing.normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
    rw [capCell_normal, norm_smul, Real.norm_of_nonneg (div_pos hr hnr).le] at h3
    have h4 : ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius * ‖(x.2 : ℂ)‖ =
        ExplicitFiniteGeneratorTubes.radius sign k / GlobalSelfPlumbing.normalRadius *
          GlobalSelfPlumbing.normalRadius := by
      rw [h3, div_mul_cancel₀ _ hnr.ne']
    exact mem_range_cofaceParam_of_normal x (mul_left_cancel₀ (div_pos hr hnr).ne' h4)
  · rintro ⟨a, rfl⟩
    rw [cap_cofaceParam]
    exact multiCoface_mem_boundary sign k a

/-- A cap point never has its base on the parent's outer circle (library `outer_not_mem_cap`). -/
theorem cap_base_ne (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) :
    ‖((CassonDesignRealization.ArbitraryTree.cap sign k m x).1 : ℂ)‖ ≠ FiniteKinkPorts.outerRadius n := by
  intro h
  exact CassonDesignRealization.ArbitraryTree.outer_not_mem_cap sign k m
    (⟨((CassonDesignRealization.ArbitraryTree.cap sign k m x).1 : GlobalSelfPlumbing.Plane),
      mem_sphere_zero_iff_norm.2 h⟩, (CassonDesignRealization.ArbitraryTree.cap sign k m x).2)
    ⟨x, Prod.ext (Subtype.ext rfl) rfl⟩

/-- **The coface form**: a cap point is in the parent's coattaching solid torus iff its child point is in the
child's. -/
theorem cap_mem_coface_iff (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (x : CompactHandle m) :
    CassonDesignRealization.ArbitraryTree.cap sign k m x ∈ range (cofaceParam n) ↔ x ∈ range (cofaceParam m) := by
  rw [← cap_mem_boundary_iff sign k m x]
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact Or.inr (cofaceParam_normal n a)
  · intro h
    exact mem_range_cofaceParam_of_normal _ (h.resolve_left (cap_base_ne sign k m x))

end Poincare4D.ActualBoundaryTrace
