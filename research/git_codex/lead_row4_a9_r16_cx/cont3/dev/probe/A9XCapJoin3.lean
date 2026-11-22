import A9XRootRim
import R3CInwardWitness

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def unfoldedAtOneSeventh {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) :
    C(CylinderSphere, Complement Q) :=
  A9A.row3UnfoldedRounded R a (by norm_num : (0 : ℝ) < 1 / 7) le_rfl

def unfoldedInnerJoin (b : Bool) : Set CylinderSphere :=
  range (fun u : S1 => compressionMeridian u b (1 / 3))

/-- At radius 3/4 the collar again reads the original boundary meridian. -/
theorem unfoldedInnerJoin_read {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (b : Bool) (u : S1) :
    unfoldedAtOneSeventh R a (compressionMeridian u b (1 / 3)) =
      R.torus a.1 a.2 (u,(R.compression a.1 a.2).phase) := by
  let θ := Complex.arg (u : ℂ)
  have hu : Circle.exp θ = u := Circle.exp_arg (show Circle from u)
  have hδ : (0 : ℝ) < 1 / 7 := by norm_num
  obtain ⟨hm,hread⟩ := A9A.row3UnfoldedRounded_meridian R a hδ le_rfl b θ (1 / 3) (by norm_num) le_rfl
  have hv : inwardPositive (1 / 7) (1 / 3) = 1 / 3 := by
    rw [inwardPositive,Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ (1 / 3) / (1 / 7)),
      mul_one]
  have hr : (1 + (1 / 3 : ℝ))⁻¹ = 3 / 4 := by norm_num
  have hangle : roundingAngle b (1 / 3) (1 / 3) = 0 := by
    simp [roundingAngle]
  unfold unfoldedAtOneSeventh
  rw [← hu,hread,← row3InwardStrip_torus_read R a (show S1 from Circle.exp θ)
    (R.compression a.1 a.2).phase]
  apply congrArg (row3InwardStripMap Q a)
  apply Subtype.ext
  change A9A.unfoldedRoundingRead (R.compression a.1 a.2).phase (1 / 7) b (θ,1 / 3) = _
  unfold A9A.unfoldedRoundingRead
  dsimp only
  rw [hv,hr,hangle,A9A.unfoldR1_inner,A9A.unfoldR2_inner,
    compressionPhase_zero,one_smul,one_smul]
  rfl

theorem unfoldedInnerJoin_has_no_open_chart {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (b : Bool) :
    ∃ p ∈ unfoldedInnerJoin b, ∀ c : OpenPartialHomeomorph (Handle Q) FourSpace,
      (unfoldedAtOneSeventh R a p).val.val ∉ c.source := by
  obtain ⟨u,hu⟩ := rootRim_no_open_chart R a (R.compression a.1 a.2).phase
  refine ⟨compressionMeridian u b (1 / 3),mem_range_self u,?_⟩
  intro c
  rw [unfoldedInnerJoin_read]
  exact hu c

/-- Any proposed repair that fixes the cap join pointwise retains a
nonregular point. The unrestricted homotopy in the frozen leaf is separate. -/
theorem unfoldedInnerJoin_no_relative_smoothing {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (b : Bool)
    (C : OrientedCharts FourSpace (Handle Q)) {f : C(CylinderSphere, Complement Q)}
    (H : (unfoldedAtOneSeventh R a).HomotopyRel f (unfoldedInnerJoin b)) :
    ¬ ∃ S : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f,
      S.source.regular = univ := by
  rintro ⟨S,hS⟩
  obtain ⟨p,hp,hn⟩ := unfoldedInnerJoin_has_no_open_chart R a b
  have he : f p = unfoldedAtOneSeventh R a p :=
    (H.map_one_left p).symm.trans (H.prop' 1 p hp)
  have hreg : p ∈ S.source.regular := hS.symm ▸ mem_univ p
  have hC : (f p).val.val ∈ C.regular := S.image_regular p hreg
  exact hn _ (he ▸ C.mem_source _ hC)

end Poincare4D.A9X
