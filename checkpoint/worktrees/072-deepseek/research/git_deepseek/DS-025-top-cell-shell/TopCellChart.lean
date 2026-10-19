import DerivedChartNormBridge

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def roundE4Equiv : RoundFactors 4 ≃ₜ E4 :=
  Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))

theorem roundE4Equiv_apply (p : RoundFactors 4) : roundE4Equiv p = p.1 := rfl

theorem subsingleton_roundSecond : Subsingleton (EuclideanSpace ℝ (Fin (4 - 4))) := by
  have h : (4 - 4 : ℕ) = 0 := rfl
  rw [h]
  infer_instance

attribute [local instance] subsingleton_roundSecond

theorem roundE4Equiv_symm_apply (y : E4) : roundE4Equiv.symm y = (y, 0) := by
  refine Prod.ext ?_ ?_
  · rfl
  · show ((Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))).symm y).2 =
      (0 : EuclideanSpace ℝ (Fin 0))
    rw [Homeomorph.prodUnique_symm_apply_snd]
    exact Subsingleton.elim _ _

theorem roundE4Equiv_symm_image_ball :
    roundE4Equiv.symm '' closedBall (0 : E4) 1 = roundCore 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _

theorem roundE4Equiv_symm_image_sphere :
    roundE4Equiv.symm '' sphere (0 : E4) 1 = roundAttaching 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _

/-- A point with both coordinates strictly inside the unit balls is interior to the core. -/
theorem mem_interior_roundCore {x : RoundFactors 4}
    (h1 : ‖x.1‖ < 1) (h2 : ‖x.2‖ < 1) : x ∈ interior (roundCore 4) := by
  have hcont : Continuous (fun y : RoundFactors 4 => ‖y.1‖) :=
    continuous_norm.comp continuous_fst
  have hcont2 : Continuous (fun y : RoundFactors 4 => ‖y.2‖) :=
    continuous_norm.comp continuous_snd
  have hopen : IsOpen {y : RoundFactors 4 | ‖y.1‖ < 1 ∧ ‖y.2‖ < 1} :=
    (isOpen_lt hcont continuous_const).inter (isOpen_lt hcont2 continuous_const)
  exact interior_maximal (by intro y hy; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩) hopen ⟨h1, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart: the bridge chart composed with the factor removal. -/
theorem exists_top_cell_chart
    (h4 : Module.finrank ℝ E = 4) (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R) {s : Finset E} (hs : s ∈ R.faces)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
    (V : TopologicalSpace.Opens E) (htrace : lowerTrace R s ⊆ V)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) :
    ∃ c : OpenPartialHomeomorph E4 E,
      c.source = univ ∧
      c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere (0 : E4) 1 = lowerTrace R s ∧
      c '' closedBall (0 : E4) (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space := by
  obtain ⟨c₀, hsrc, _hstar, _hUV, _hVside, _hcell, _htrace, hcore, hattach, _hprev, _hsame⟩ :=
    exists_round_protected_expanded_chart (k := 4) (K := R) hs h4 hR hsB (by omega) (by norm_num)
      univ (V : Set E) ∅ isOpen_univ V.isOpen isClosed_empty
      (by intro x _; trivial) (by simp) htrace
  let e := roundE4Equiv
  have hc₀ : Topology.IsOpenEmbedding (c₀ : RoundFactors 4 → E) :=
    c₀.isOpenEmbedding hsrc
  have hsymm : Topology.IsOpenEmbedding (e.symm : E4 → RoundFactors 4) :=
    e.symm.isOpenEmbedding
  have hcomp : Topology.IsOpenEmbedding (fun x : E4 => c₀ (e.symm x)) :=
    hc₀.comp hsymm
  let c : OpenPartialHomeomorph E4 E := hcomp.toOpenPartialHomeomorph (fun x => c₀ (e.symm x))
  have hcapply (x : E4) : c x = c₀ (e.symm x) :=
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply (fun x => c₀ (e.symm x)) hcomp) x
  have hcsrc : c.source = univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hcimg (S : Set E4) : c '' S = c₀ '' (e.symm '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, (hcapply x).symm⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hcapply x⟩
  refine ⟨c, hcsrc, ?_, ?_, ?_⟩
  · rw [hcimg, roundE4Equiv_symm_image_ball, hcore]
  · rw [hcimg, roundE4Equiv_symm_image_sphere, hattach]
  · -- the doubled hole
    intro y hy
    rw [hcimg] at hy
    obtain ⟨z, hzS, hzy⟩ := hy
    obtain ⟨w, hwS, hwz⟩ := hzS
    rw [← hzy, ← hwz]
    rw [Metric.mem_closedBall, dist_zero_right] at hwS
    have hlt : ‖w‖ < 1 := by linarith
    have hsymmw : e.symm w = (w, 0) := roundE4Equiv_symm_apply w
    have hy_int : e.symm w ∈ interior (roundCore 4) := by
      refine mem_interior_roundCore ?_ ?_
      · rw [hsymmw]; simpa using hlt
      · rw [hsymmw]; simp
    refine interior_maximal ?_ ?_
      (show c₀ (e.symm w) ∈ c₀ '' interior (roundCore 4) from ⟨e.symm w, hy_int, rfl⟩)
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [← hcore]
      exact ⟨v, interior_subset hv, rfl⟩
    · exact hc₀.isOpenMap _ isOpen_interior

end DSTopCellShell
