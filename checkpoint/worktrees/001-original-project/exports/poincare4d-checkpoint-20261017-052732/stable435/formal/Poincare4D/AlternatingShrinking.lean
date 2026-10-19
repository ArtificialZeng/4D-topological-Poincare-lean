import Poincare4D.FiniteAdmissibleShrinking
import Poincare4D.AdmissibleTranspose
import Poincare4D.ClosedRelation
import Poincare4D.RelationLimit

/-!
Actual alternating shrinking and closed-relation convergence on the standard
four-sphere. Every finite step is the constructed finite admissible update;
there is no assumed shrinking-step oracle or existence field. Two proved
closed-neighborhood steps in each round control both fiber directions, and the
nested limit is an actual homeomorphism.
-/

noncomputable section

namespace Poincare4D

open Set Metric _root_.Topology

namespace AlternatingShrinking

/-- A stage retains an actual admissible diagram inside an actual open relation
and its closed containing relation. -/
private structure RelationStage where
  diagram : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere
  openRel : Relation DiagramSphere DiagramSphere
  closedRel : Relation DiagramSphere DiagramSphere
  open_openRel : IsOpen openRel
  closed_closedRel : IsClosed closedRel
  diagram_subset_open : diagram.relation ⊆ openRel
  open_subset_closed : openRel ⊆ closedRel

/-- Two actual finite replacements with opposite orientations, and two actual
closed-neighborhood constructions, yield a closed relation small in both
fiber directions. -/
private theorem exists_two_sided_stage
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {Ω : Relation DiagramSphere DiagramSphere} (hΩ : IsOpen Ω) (hdΩ : d.relation ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : RelationStage, t.closedRel ⊆ Ω ∧
      (∀ x, diam (leftFiber t.closedRel x) < ε) ∧
      (∀ y, diam (rightFiber t.closedRel y) < ε) := by
  obtain ⟨d₁, _, hd₁Ω, hright₁⟩ := d.exists_finite_right_shrinking hΩ hdΩ hε
  obtain ⟨O₁, N₁, hO₁, hN₁, hd₁O₁, hO₁N₁, hN₁Ω, hrightN₁⟩ :=
    exists_closed_neighborhood_rightFiber_diam_lt_within d₁.relation_closed
      hε hright₁ hΩ hd₁Ω
  have htranspose : d₁.transpose.relation ⊆ Prod.swap ⁻¹' O₁ := by
    rintro ⟨y, x⟩ hxy
    exact hd₁O₁ hxy
  obtain ⟨d₂t, _, hd₂tO₁, hright₂t⟩ :=
    d₁.transpose.exists_finite_right_shrinking (hO₁.preimage continuous_swap) htranspose hε
  let d₂ := d₂t.transpose
  have hd₂O₁ : d₂.relation ⊆ O₁ := by
    rintro ⟨x, y⟩ hxy
    exact hd₂tO₁ hxy
  have hleft₂ : ∀ x, diam (leftFiber d₂.relation x) < ε := hright₂t
  obtain ⟨O₂, N₂, hO₂, hN₂, hd₂O₂, hO₂N₂, hN₂O₁, hleftN₂⟩ :=
    exists_closed_neighborhood_leftFiber_diam_lt_within d₂.relation_closed
      hε hleft₂ hO₁ hd₂O₁
  refine ⟨⟨d₂, O₂, N₂, hO₂, hN₂, hd₂O₂, hO₂N₂⟩,
    hN₂O₁.trans (hO₁N₁.trans hN₁Ω), hleftN₂, ?_⟩
  intro y
  have hsub : rightFiber N₂ y ⊆ rightFiber N₁ y :=
    fun _ hx => hO₁N₁ (hN₂O₁ hx)
  exact (diam_mono hsub isBounded_of_compactSpace).trans_lt (hrightN₁ y)

private def stageRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem stageRadius_pos (n : ℕ) : 0 < stageRadius n := by
  unfold stageRadius
  positivity

private def advance (n : ℕ) (s : RelationStage) : RelationStage :=
  (exists_two_sided_stage s.diagram s.open_openRel s.diagram_subset_open
    (stageRadius_pos n)).choose

private theorem advance_spec (n : ℕ) (s : RelationStage) :
    (advance n s).closedRel ⊆ s.openRel ∧
      (∀ x, diam (leftFiber (advance n s).closedRel x) < stageRadius n) ∧
      (∀ y, diam (rightFiber (advance n s).closedRel y) < stageRadius n) :=
  (exists_two_sided_stage s.diagram s.open_openRel s.diagram_subset_open
    (stageRadius_pos n)).choose_spec

private def stages (seed : RelationStage) : ℕ → RelationStage
  | 0 => seed
  | n + 1 => advance n (stages seed n)

/-- Every open neighborhood of the actual relation of an admissible standard-
sphere diagram contains the graph of an actual homeomorphism. The infinite
sequence is constructed by recursive actual finite updates. -/
theorem exists_homeomorph_in_open_relation
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {Ω : Relation DiagramSphere DiagramSphere} (hΩ : IsOpen Ω) (hdΩ : d.relation ⊆ Ω) :
    ∃ e : DiagramSphere ≃ₜ DiagramSphere, ∀ x, (x, e x) ∈ Ω := by
  let seed : RelationStage := ⟨d, Ω, univ, hΩ, isClosed_univ, hdΩ, subset_univ _⟩
  let R : ℕ → Relation DiagramSphere DiagramSphere :=
    fun n => (stages seed (n + 1)).closedRel
  have hclosed (n : ℕ) : IsClosed (R n) := (stages seed (n + 1)).closed_closedRel
  have hnested (n : ℕ) : R (n + 1) ⊆ R n :=
    (advance_spec (n + 1) (stages seed (n + 1))).1.trans
      (stages seed (n + 1)).open_subset_closed
  have hleft (n : ℕ) (x : DiagramSphere) : (leftFiber (R n) x).Nonempty := by
    obtain ⟨y, hy⟩ := (stages seed (n + 1)).diagram.relation_left_full x
    exact ⟨y, (stages seed (n + 1)).open_subset_closed
      ((stages seed (n + 1)).diagram_subset_open hy)⟩
  have hright (n : ℕ) (y : DiagramSphere) : (rightFiber (R n) y).Nonempty := by
    obtain ⟨x, hx⟩ := (stages seed (n + 1)).diagram.relation_right_full y
    exact ⟨x, (stages seed (n + 1)).open_subset_closed
      ((stages seed (n + 1)).diagram_subset_open hx)⟩
  have hdiamLeft (n : ℕ) (x : DiagramSphere) :
      diam (leftFiber (R n) x) ≤ 1 / ((n : ℝ) + 1) :=
    ((advance_spec n (stages seed n)).2.1 x).le
  have hdiamRight (n : ℕ) (y : DiagramSphere) :
      diam (rightFiber (R n) y) ≤ 1 / ((n : ℝ) + 1) :=
    ((advance_spec n (stages seed n)).2.2 y).le
  obtain ⟨e, he, _⟩ := exists_unique_homeomorph_of_shrinking_relations R hclosed hnested
    hleft hright hdiamLeft hdiamRight
  refine ⟨e, fun x => ?_⟩
  have hx : (x, e x) ∈ R 0 := mem_iInter.mp ((he x (e x)).mpr rfl) 0
  exact (advance_spec 0 seed).1 hx

end AlternatingShrinking

/-- Freedman's sphere shrinking theorem for the explicit flat-cell-neighborhood
hypothesis used in this project. The singular set's sigma-compactness is proved
from continuity on the compact source sphere in `AdmissibleDiagram.initial`.
Actual finite replacements and an actual closed-relation limit construct each
approximating homeomorphism. -/
theorem nearHomeomorphism_of_flat_singularValues
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f)) : NearHomeomorphism f := by
  intro ε hε
  let d := AdmissibleDiagram.initial f hf hfsurj hflat hND
  let Ω : Relation DiagramSphere DiagramSphere := {p | dist (f p.1) p.2 < ε}
  have hΩ : IsOpen Ω := isOpen_lt ((hf.comp continuous_fst).dist continuous_snd) continuous_const
  have hdΩ : d.relation ⊆ Ω := by
    rintro ⟨x, y⟩ hxy
    change f x = y at hxy
    change dist (f x) y < ε
    rw [hxy, dist_self]
    exact hε
  obtain ⟨e, he⟩ := AlternatingShrinking.exists_homeomorph_in_open_relation d hΩ hdΩ
  exact ⟨e, he⟩

end Poincare4D
