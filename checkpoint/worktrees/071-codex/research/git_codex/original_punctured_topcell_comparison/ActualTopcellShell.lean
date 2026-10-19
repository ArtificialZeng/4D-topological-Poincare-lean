import OriginalChartShell
import Contract

/-! The previously uninhabited original top-cell shell contract is now proved
from the actual all-index derived chart and the supported outward shell move.
No formal comparison or source-isotopy conclusion is asserted by this file. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge
namespace LashofOriginalPuncturedTopcell

/-- Delete only the genuinely zero-dimensional free factor of the actual
round index-four model. The physical Euclidean4 coordinate is unchanged. -/
def fourToRound : E4 ≃ₜ RoundFactors 4 where
  toFun x := (x,0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (by ext i; exact Fin.elim0 i)
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

theorem fourToRound_image_core :
    fourToRound '' closedBall (0 : E4) 1 = roundCore 4 := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_closedBall_zero_iff.mp hx,by simp [fourToRound]⟩
  · intro hp
    exact ⟨p.1,mem_closedBall_zero_iff.mpr hp.1,
      Prod.ext rfl (by ext i; exact Fin.elim0 i)⟩

theorem fourToRound_image_attaching :
    fourToRound '' sphere (0 : E4) 1 = roundAttaching 4 := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by change ‖x‖ = 1; simpa only [mem_sphere,dist_zero_right] using hx,by simp [fourToRound]⟩
  · intro hp
    refine ⟨p.1,?_,Prod.ext rfl (by ext i; exact Fin.elim0 i)⟩
    simpa only [mem_sphere,dist_zero_right] using hp.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The original maximal derived cell and its entire proper-face attaching
trace are the images of the unit ball and sphere under one actual chart. -/
theorem exists_topcell_round_chart
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {s : Finset E} (hs : s ∈ R.faces) (hdim : Module.finrank ℝ E = 4)
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5) :
    ∃ c : OpenPartialHomeomorph E4 E,
      c.source = univ ∧
      c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere (0 : E4) 1 = lowerTrace R s := by
  obtain ⟨c₀,hsrc,_hstar,_hwhole,_hside,_hcell,_htrace,hcore,hattach,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart R hs hdim hR hsB (k := 4) hcard
      (by norm_num) univ univ ∅ isOpen_univ isOpen_univ isClosed_empty
      (subset_univ _) (disjoint_empty _) (subset_univ _)
  let F : E4 → E := fun x => c₀ (fourToRound x)
  have hF : IsOpenEmbedding F := (c₀.isOpenEmbedding hsrc).comp fourToRound.isOpenEmbedding
  let c := hF.toOpenPartialHomeomorph F
  have hc (x : E4) : c x = c₀ (fourToRound x) := rfl
  refine ⟨c,rfl,?_,?_⟩
  · calc
      c '' closedBall (0 : E4) 1 = c₀ '' (fourToRound '' closedBall (0 : E4) 1) := by
        rw [image_image]
        rfl
      _ = (derivedNeighborhoodCell R s).space := by rw [fourToRound_image_core,hcore]
  · calc
      c '' sphere (0 : E4) 1 = c₀ '' (fourToRound '' sphere (0 : E4) 1) := by
        rw [image_image]
        rfl
      _ = lowerTrace R s := by rw [fourToRound_image_attaching,hattach]

/-- The stronger open-hole version of the original contract. The closed
shell, its original outer trace, and the doubled hole carrier all use the
same produced chart and the originally prescribed radius. -/
theorem exists_actual_topcell_shell
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    {s : Finset E} (hs : s ∈ R.faces) (hdim : Module.finrank ℝ E = 4)
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
    (V : TopologicalSpace.Opens E) (hTrace : lowerTrace R s ⊆ V)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1/2) :
    ∃ c : OpenPartialHomeomorph E4 E,
      c.source = univ ∧
      c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere (0 : E4) 1 = lowerTrace R s ∧
      c '' closedBall (0 : E4) (2*ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      ∃ H : E ≃ₜ E,
        H '' (derivedNeighborhoodCell R s).space = (derivedNeighborhoodCell R s).space ∧
        H '' ((derivedNeighborhoodCell R s).space \ c '' ball (0 : E4) ρ) ⊆ V ∧
        (∀ x : E, x ∉ interior (derivedNeighborhoodCell R s).space → H x = x) ∧
        ∃ O : TopologicalSpace.Opens E,
          lowerTrace R s ⊆ O ∧ ∀ x : E, x ∈ O → H x = x := by
  obtain ⟨c,hc,hcore,hatt⟩ := exists_topcell_round_chart R hs hdim hR hsB hcard
  have hTrace' : c '' sphere (0 : E4) 1 ⊆ V := hatt ▸ hTrace
  obtain ⟨H,hHcore,hHshell,hHout,O,hO,hHfix⟩ :=
    exists_original_chart_shell c hc V V.isOpen hTrace' hρ (by linarith)
  have hcarrier : c '' closedBall (0 : E4) (2*ρ) ⊆
      interior (derivedNeighborhoodCell R s).space := by
    rw [← hcore]
    exact chart_closedBall_subset_interior c hc (by linarith)
  refine ⟨c,hc,hcore,hatt,hcarrier,H,?_,?_,?_,O,?_,hHfix⟩
  · simpa only [hcore] using hHcore
  · simpa only [hcore] using hHshell
  · simpa only [hcore] using hHout
  · simpa only [hatt] using hO

/-- Discharge the original frozen `TopCellShellContract` itself. This weakens
only the output from an open-hole shell to its subset with a closed hole. -/
theorem topCellShellContract : LashofTopCellShellContract.TopCellShellContract E := by
  intro hdim R _hFinite hR s hs hsB hcard V hTrace ρ hρ hρhalf
  obtain ⟨c,hc,hcore,hatt,hcarrier,H,hHcore,hHshell,hHout,O,hO,hHfix⟩ :=
    exists_actual_topcell_shell R hs hdim hR hsB hcard V hTrace ρ hρ hρhalf
  refine ⟨c,hc,hcore,hatt,hcarrier,H,hHcore,?_,hHout,O,hO,hHfix⟩
  apply Subset.trans (image_mono (sdiff_subset_sdiff_right (image_mono ball_subset_closedBall)))
  exact hHshell

#print axioms fourToRound
#print axioms fourToRound_image_core
#print axioms fourToRound_image_attaching
#print axioms exists_topcell_round_chart
#print axioms exists_actual_topcell_shell
#print axioms topCellShellContract
end LashofOriginalPuncturedTopcell
