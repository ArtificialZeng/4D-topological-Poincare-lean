import PureEndCorridor
import PuncturedRadialStemFamily

/-! Actual countable regular ray charts from the ORIGINAL radial configuration.
The open corridors and the individual charts are both produced by their actual
proofs; neither is an input to the public producer. -/
noncomputable section
set_option autoImplicit false
namespace PuncturedRegularRayFamily
open Set Topology
open LashofTubeAssembly.AnchoredFlatChartFamily
abbrev E4 := PuncturedRadialStemFamily.E4
abbrev P := PuncturedRadialStemFamily.P

private theorem assemble (q : ℕ → P) (O : ℕ → Set P)
    (hO : ∀ n, IsOpen (O n))
    (hS : ∀ n, PuncturedRadialStemFamily.stem (q n) ⊆ O n)
    (hbound : ∀ n, closure (O n) ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖})
    (hdisj : ∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j)))
    (hLF : LocallyFinite O) :
    ∃ r : ℕ → RegularRayChart P 3,
      (∀ n, (r n).center = q n) ∧
      (∀ n, range (r n).F ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (r i).F) (range (r j).F)) ∧
      LocallyFinite (fun n => range (r n).F) := by
  have hcharts (n : ℕ) : ∃ r : RegularRayChart P 3,
      r.center = q n ∧ range r.F ⊆ O n :=
    PureEndCorridor.exists_regular_in_radial_corridor (q n) (O n) (hO n) (hS n)
  choose r hcenter hrange using hcharts
  refine ⟨r, hcenter, ?_, ?_, hLF.subset hrange⟩
  · intro n x hx
    exact hbound n (subset_closure (hrange n hx))
  · intro i j hij
    exact (hdisj i j hij).mono
      (fun _ hx => subset_closure (hrange i hx))
      (fun _ hx => subset_closure (hrange j hx))

/-- Both the actual corridors and the actual charts are constructed from only
the original radial points, convergence to the deleted zero, and separation. -/
theorem exists_regular_ray_family (q : ℕ → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ r : ℕ → RegularRayChart P 3,
      (∀ n, (r n).center = q n) ∧
      (∀ n, range (r n).F ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (r i).F) (range (r j).F)) ∧
      LocallyFinite (fun n => range (r n).F) := by
  obtain ⟨O, ho, hs, hb, hd, hl⟩ :=
    PuncturedRadialStemFamily.exists_controlled_corridors q hfinite hsep
  exact assemble q O ho hs hb hd hl

/-- The SAME literal anchored family type is populated from the produced charts;
every point field is the original q, and whole chart-domain control is retained. -/
theorem exists_anchored_family (q : ℕ → P)
    (hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 ℕ,
      (∀ n, A.p n = q n) ∧
      (∀ n, A.U n ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U := by
  obtain ⟨r, hc, hb, hd, hl⟩ := exists_regular_ray_family q hfinite hsep
  let F : RayTubeChartFamily P 3 ℕ :=
    { chart := fun n => (r n).toRayTubeChart
      hdisj := fun i j hij => (hd i j hij).mono
        (r i).tube_subset_chartDomain (r j).tube_subset_chartDomain
      hlf := hl.subset fun n => (r n).tube_subset_chartDomain }
  let A := F.toAnchoredFlatChartFamily hl
  exact ⟨A, hc, hb, hd, hl⟩

/-- Infinitely many actual charts, each nonempty and centered at the original
explicit q_n=(n+1)^(-1)e0+(n+1)^(-2)e1. No new configuration certificate is input. -/
theorem infinite_calibration :
    ∃ r : ℕ → RegularRayChart P 3,
      (∀ n, (r n).center = PuncturedRadialStemFamily.calibrationPoint n) ∧
      (∀ n, range (r n).F ⊆ {x : P | ‖(x : E4)‖ <
        3 * ‖(PuncturedRadialStemFamily.calibrationPoint n : E4)‖}) ∧
      (∀ i j, i ≠ j → Disjoint (range (r i).F) (range (r j).F)) ∧
      LocallyFinite (fun n => range (r n).F) ∧
      (∀ n, (range (r n).F).Nonempty) := by
  obtain ⟨O, _, ho, hs, hb, hd, hl⟩ := PuncturedRadialStemFamily.infinite_calibration
  obtain ⟨r, hc, hr, hd', hl'⟩ :=
    assemble PuncturedRadialStemFamily.calibrationPoint O ho hs hb hd hl
  exact ⟨r, hc, hr, hd', hl', fun n => ⟨(r n).F (1, 0), mem_range_self _⟩⟩

end PuncturedRegularRayFamily
