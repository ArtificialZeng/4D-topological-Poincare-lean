import RGXStatements
import LocalAdmissibleCollar

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 GlobalSelfPlumbing ThreadingContract
open LocalCollar (RoundedRootChart collarRestriction_embedding)

/-- Local chart in exactly the source selected by the caller. -/
structure SourceRootChartR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) where
  mark : C(RootTorus Q, S.defining.K)
  mark_eq : ∀ a, S.intoTower (mark a) = rootMark Q 5 a
  coordinates : RoundedRootChart Q S.defining.K S.defining.positiveFrontier mark

/-- Conditional local row-8 target; source/chart existence is not asserted. -/
def localCollarTargetR4 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (S : SourcePlacementR4 G)
    (_R : SourceRootChartR4 S),
    ∃ cut : ℝ, ∃ C : AdmissibleCollar Q cut, Nonempty (CollarLiftR4 C S)

namespace SourceRootChartR4
variable {Q : LevelTree} {G : GeometricTower Q 5} {S : SourcePlacementR4 G}
  (R : SourceRootChartR4 S)

def closedCut : ℝ := Classical.choose R.coordinates.exists_closed_shell

theorem closedCut_spec : 0 < R.closedCut ∧
    R.closedCut < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) ∧
    ∀ z : FullHandle Q, R.closedCut ≤ ‖(z.1 : ℂ)‖ → z ∈ R.coordinates.chart.source :=
  Classical.choose_spec R.coordinates.exists_closed_shell

def cut : ℝ := (R.closedCut + FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)) / 2

theorem cut_bounds : 0 < R.closedCut ∧ R.closedCut < R.cut ∧
    R.cut < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) := by
  have h := R.closedCut_spec
  dsimp [cut]
  constructor
  · exact h.1
  constructor <;> linarith [h.2.1]

def closedChart : C(ClosedCollar Q R.closedCut, S.defining.K) :=
  ⟨fun z => R.coordinates.chart z.val,
    R.coordinates.chart.continuousOn.comp_continuous continuous_subtype_val
      (fun z => R.closedCut_spec.2.2 z.val z.property)⟩

theorem closedChart_embedding : IsEmbedding R.closedChart :=
  R.coordinates.chart.isEmbedding_restrict.comp
    (IsEmbedding.subtypeVal.codRestrict R.coordinates.chart.source
      (fun z : ClosedCollar Q R.closedCut => R.closedCut_spec.2.2 z.val z.property))

def admissible : AdmissibleCollar Q R.cut where
  cut_pos := R.cut_bounds.1.trans R.cut_bounds.2.1
  cut_lt := R.cut_bounds.2.2
  closedCut := R.closedCut
  closedCut_pos := R.cut_bounds.1
  closedCut_lt := R.cut_bounds.2.1
  closedFrame := S.intoTower.comp R.closedChart
  embedding := S.embedding.comp R.closedChart_embedding
  root_eq := by
    intro a z hz
    change S.intoTower (R.coordinates.chart z.val) = _
    rw [hz, R.coordinates.root_value, R.mark_eq]
  boundary_contact := by
    intro z hz
    have hm : (S.intoTower.comp R.closedChart) z ∈
        range S.intoTower ∩ physicalBoundary Q 5 := ⟨mem_range_self _, hz⟩
    rwa [S.boundary_meet] at hm

theorem openChart_retained (x : OpenCollar Q R.cut) :
    R.closedChart (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x) ∈
      S.defining.positiveFrontierᶜ := by
  intro hp
  have hroom := R.closedCut_spec.2.2
    (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x).val
    (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x).property
  have hn := (R.coordinates.positive_coordinates _ hroom).mp hp
  exact (ne_of_lt (mem_ball_zero_iff.mp x.val.2.property)) hn

def openChart : C(OpenCollar Q R.cut, S.defining.Retained) :=
  ⟨fun x => ⟨R.closedChart (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x),
      R.openChart_retained x⟩,
    (R.closedChart.continuous.comp
      (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1).continuous).subtype_mk _⟩

theorem openChart_embedding : IsEmbedding R.openChart :=
  (R.closedChart_embedding.comp
    (collarRestriction_embedding Q R.closedCut R.cut R.cut_bounds.2.1)).codRestrict _ _

def lift : CollarLiftR4 R.admissible S where
  collar := R.openChart
  embedding := R.openChart_embedding
  root_eq := by
    intro a x hx
    have hz : (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x).val =
        standardMark _ (fullParameter _ a) := by
      apply Prod.ext
      · exact congrArg (fun z : OpenHandle Q => z.1) hx
      · apply Subtype.ext
        exact congrArg (fun z : OpenHandle Q => (z.2 : ℂ)) hx
    exact R.admissible.root_eq (fullParameter _ a) _ hz
  closedCollar := R.closedChart
  closed_embedding := R.closedChart_embedding
  closed_eq := fun _ => rfl
  restrict_eq := fun _ => rfl

def controlled : ControlledSBPlacementR4 G R.admissible := ⟨S, R.lift⟩

theorem closed_same_source : range R.admissible.closedFrame ⊆ range S.intoTower := by
  rintro _ ⟨z, rfl⟩
  exact ⟨R.closedChart z, rfl⟩

theorem open_same_source : range (S.intoTower.comp
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(S.defining.Retained, S.defining.K)).comp R.openChart)) ⊆ range S.intoTower := by
  rintro _ ⟨z, rfl⟩
  exact mem_range_self _

theorem closed_lift_eq (z : ClosedCollar Q R.closedCut) :
    S.intoTower (R.lift.closedCollar z) = R.admissible.closedFrame z := rfl

theorem restriction_lift_eq (x : OpenCollar Q R.cut) :
    (R.lift.collar x).val =
      R.lift.closedCollar (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x) := rfl

end SourceRootChartR4

theorem localCollarTargetR4_holds : localCollarTargetR4 := by
  intro Q G S R
  exact ⟨R.cut, R.admissible, ⟨R.lift⟩⟩

end Poincare4D.PlacementContractR4
