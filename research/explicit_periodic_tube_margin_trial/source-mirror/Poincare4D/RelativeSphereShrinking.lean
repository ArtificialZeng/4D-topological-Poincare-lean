import Poincare4D.RelativeFiniteShrinking
import Poincare4D.AdmissibleTranspose
import Poincare4D.ClosedRelation
import Poincare4D.RelationLimit

/-!
Relative sphere shrinking by actual protected finite replacements. A fixed
relation graph is retained in every actual diagram and hence in every closed
relation neighborhood. The constructed infinite limit therefore agrees exactly
with the original map over a closed regular target set.
-/

noncomputable section

namespace Poincare4D

open Set Metric _root_.Topology

namespace RelativeSphereShrinking

private structure RelationStage (C : Set DiagramSphere)
    (G : Relation DiagramSphere DiagramSphere) where
  diagram : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere
  openRel : Relation DiagramSphere DiagramSphere
  closedRel : Relation DiagramSphere DiagramSphere
  open_openRel : IsOpen openRel
  closed_closedRel : IsClosed closedRel
  diagram_subset_open : diagram.relation ⊆ openRel
  open_subset_closed : openRel ⊆ closedRel
  protected_closed : IsClosed C
  protected_regular : Disjoint C (SingularValues diagram.r ∪ SingularValues diagram.s)
  graph_subset : G ⊆ diagram.relation
  graph_base : ∀ p ∈ G, diagram.r p.1 ∈ C

private theorem exists_two_sided_stage
    {C : Set DiagramSphere} {G : Relation DiagramSphere DiagramSphere}
    (s : RelationStage C G) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : RelationStage C G, t.closedRel ⊆ s.openRel ∧
      (∀ x, diam (leftFiber t.closedRel x) < ε) ∧
      (∀ y, diam (rightFiber t.closedRel y) < ε) := by
  obtain ⟨d₁, hr₁, hd₁Ω, hright₁, hregular₁, _, _, hprotected₁⟩ :=
    s.diagram.exists_relative_finite_right_shrinking s.protected_closed s.protected_regular
      s.open_openRel s.diagram_subset_open hε
  have hG₁ : G ⊆ d₁.relation := by
    intro p hp
    exact (hprotected₁ p (s.graph_base p hp)).mpr (s.graph_subset hp)
  have hG₁base : ∀ p ∈ G, d₁.r p.1 ∈ C := by
    intro p hp
    rw [hr₁]
    exact s.graph_base p hp
  let Gt : Relation DiagramSphere DiagramSphere := Prod.swap ⁻¹' G
  have hGt : Gt ⊆ d₁.transpose.relation := by
    rintro ⟨y, x⟩ hp
    exact hG₁ hp
  have hGtbase : ∀ p ∈ Gt, d₁.transpose.r p.1 ∈ C := by
    rintro ⟨y, x⟩ hp
    change d₁.s y ∈ C
    exact (d₁.relation_base (x, y) (hG₁ hp)) ▸ (hG₁base (x, y) hp)
  have hregular₁t : Disjoint C
      (SingularValues d₁.transpose.r ∪ SingularValues d₁.transpose.s) := by
    simpa only [AdmissibleDiagram.transpose_r, AdmissibleDiagram.transpose_s, union_comm]
      using hregular₁
  obtain ⟨O₁, N₁, hO₁, hN₁, hd₁O₁, hO₁N₁, hN₁Ω, hrightN₁⟩ :=
    exists_closed_neighborhood_rightFiber_diam_lt_within d₁.relation_closed
      hε hright₁ s.open_openRel hd₁Ω
  have htranspose : d₁.transpose.relation ⊆ Prod.swap ⁻¹' O₁ := by
    rintro ⟨y, x⟩ hp
    exact hd₁O₁ hp
  obtain ⟨q, hqr, hqO₁, hrightq, hregularq, _, _, hprotectedq⟩ :=
    d₁.transpose.exists_relative_finite_right_shrinking s.protected_closed hregular₁t
      (hO₁.preimage continuous_swap) htranspose hε
  have hGq : Gt ⊆ q.relation := by
    intro p hp
    exact (hprotectedq p (hGtbase p hp)).mpr (hGt hp)
  let d₂ := q.transpose
  have hd₂O₁ : d₂.relation ⊆ O₁ := by
    rintro ⟨x, y⟩ hp
    exact hqO₁ hp
  have hG₂ : G ⊆ d₂.relation := by
    rintro ⟨x, y⟩ hp
    exact hGq hp
  have hG₂base : ∀ p ∈ G, d₂.r p.1 ∈ C := by
    rintro ⟨x, y⟩ hp
    have hqbase : q.r y ∈ C := by
      rw [hqr]
      exact hGtbase (y, x) hp
    change q.s x ∈ C
    exact (q.relation_base (y, x) (hGq hp)) ▸ hqbase
  have hregular₂ : Disjoint C
      (SingularValues d₂.r ∪ SingularValues d₂.s) := by
    simpa only [d₂, AdmissibleDiagram.transpose_r, AdmissibleDiagram.transpose_s, union_comm]
      using hregularq
  have hleft₂ : ∀ x, diam (leftFiber d₂.relation x) < ε := hrightq
  obtain ⟨O₂, N₂, hO₂, hN₂, hd₂O₂, hO₂N₂, hN₂O₁, hleftN₂⟩ :=
    exists_closed_neighborhood_leftFiber_diam_lt_within d₂.relation_closed
      hε hleft₂ hO₁ hd₂O₁
  refine ⟨⟨d₂, O₂, N₂, hO₂, hN₂, hd₂O₂, hO₂N₂, s.protected_closed,
    hregular₂, hG₂, hG₂base⟩, hN₂O₁.trans (hO₁N₁.trans hN₁Ω), hleftN₂, ?_⟩
  intro y
  have hsub : rightFiber N₂ y ⊆ rightFiber N₁ y :=
    fun _ hx => hO₁N₁ (hN₂O₁ hx)
  exact (diam_mono hsub isBounded_of_compactSpace).trans_lt (hrightN₁ y)

private def stageRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem stageRadius_pos (n : ℕ) : 0 < stageRadius n := by
  unfold stageRadius
  positivity

private def advance {C : Set DiagramSphere} {G : Relation DiagramSphere DiagramSphere}
    (n : ℕ) (s : RelationStage C G) : RelationStage C G :=
  (exists_two_sided_stage s (stageRadius_pos n)).choose

private theorem advance_spec {C : Set DiagramSphere}
    {G : Relation DiagramSphere DiagramSphere} (n : ℕ) (s : RelationStage C G) :
    (advance n s).closedRel ⊆ s.openRel ∧
      (∀ x, diam (leftFiber (advance n s).closedRel x) < stageRadius n) ∧
      (∀ y, diam (rightFiber (advance n s).closedRel y) < stageRadius n) :=
  (exists_two_sided_stage s (stageRadius_pos n)).choose_spec

private def stages {C : Set DiagramSphere} {G : Relation DiagramSphere DiagramSphere}
    (seed : RelationStage C G) : ℕ → RelationStage C G
  | 0 => seed
  | n + 1 => advance n (stages seed n)

/-- The actual infinite construction retains an arbitrary marked regular
subgraph in the limiting homeomorphism, while staying in the desired open
relation neighborhood. No relative finite-step oracle is an input. -/
theorem exists_homeomorph_in_open_relation_fixing_graph
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {C : Set DiagramSphere} (hC : IsClosed C)
    (hregular : Disjoint C (SingularValues d.r ∪ SingularValues d.s))
    {G : Relation DiagramSphere DiagramSphere} (hG : G ⊆ d.relation)
    (hGbase : ∀ p ∈ G, d.r p.1 ∈ C)
    {Ω : Relation DiagramSphere DiagramSphere} (hΩ : IsOpen Ω) (hdΩ : d.relation ⊆ Ω) :
    ∃ e : DiagramSphere ≃ₜ DiagramSphere,
      (∀ x, (x, e x) ∈ Ω) ∧ ∀ p ∈ G, e p.1 = p.2 := by
  let seed : RelationStage C G :=
    ⟨d, Ω, univ, hΩ, isClosed_univ, hdΩ, subset_univ _, hC, hregular, hG, hGbase⟩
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
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hx : (x, e x) ∈ R 0 := mem_iInter.mp ((he x (e x)).mpr rfl) 0
    exact (advance_spec 0 seed).1 hx
  · intro p hp
    apply (he p.1 p.2).mp
    apply mem_iInter.mpr
    intro n
    exact (stages seed (n + 1)).open_subset_closed
      ((stages seed (n + 1)).diagram_subset_open ((stages seed (n + 1)).graph_subset hp))

end RelativeSphereShrinking

/-- The sphere shrinking approximants can agree exactly with the original map
over any closed regular target set. The actual protected finite updates and
closed-relation limit construct these approximants. -/
theorem exists_homeomorph_approximating_flat_singularValues_fixing_closed
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f))
    {C : Set DiagramSphere} (hC : IsClosed C) (hregular : Disjoint C (SingularValues f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : DiagramSphere ≃ₜ DiagramSphere,
      (∀ x, dist (f x) (e x) < ε) ∧ ∀ x, f x ∈ C → e x = f x := by
  let d := AdmissibleDiagram.initial f hf hfsurj hflat hND
  have hregularD : Disjoint C (SingularValues d.r ∪ SingularValues d.s) := by
    change Disjoint C (SingularValues f ∪ SingularValues (id : DiagramSphere → DiagramSphere))
    rw [AdmissibleDiagram.singularValues_id, union_empty]
    exact hregular
  let G : Relation DiagramSphere DiagramSphere := {p | f p.1 = p.2 ∧ p.2 ∈ C}
  have hG : G ⊆ d.relation := fun _ hp => hp.1
  have hGbase : ∀ p ∈ G, d.r p.1 ∈ C := by
    intro p hp
    change f p.1 ∈ C
    rw [hp.1]
    exact hp.2
  let Ω : Relation DiagramSphere DiagramSphere := {p | dist (f p.1) p.2 < ε}
  have hΩ : IsOpen Ω := isOpen_lt ((hf.comp continuous_fst).dist continuous_snd) continuous_const
  have hdΩ : d.relation ⊆ Ω := by
    rintro ⟨x, y⟩ hxy
    change f x = y at hxy
    change dist (f x) y < ε
    rw [hxy, dist_self]
    exact hε
  obtain ⟨e, heΩ, heG⟩ :=
    RelativeSphereShrinking.exists_homeomorph_in_open_relation_fixing_graph
      d hC hregularD hG hGbase hΩ hdΩ
  exact ⟨e, heΩ, fun x hx => heG (x, f x) ⟨rfl, hx⟩⟩

/-- A homeomorphism realizing the actual restricted map, with its pointwise
marking, proves regularity over that target set. An unrelated homeomorphism
between the same underlying spaces would not suffice. -/
theorem disjoint_singularValues_of_marked_preimage_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (C : Set Y) (k : (f ⁻¹' C) ≃ₜ C)
    (hk : ∀ x : f ⁻¹' C, (k x).1 = f x.1) :
    Disjoint C (SingularValues f) := by
  apply disjoint_left.mpr
  rintro a haC ⟨x, x', hne, hx, hx'⟩
  let u : f ⁻¹' C := ⟨x, by change f x ∈ C; rw [hx]; exact haC⟩
  let u' : f ⁻¹' C := ⟨x', by change f x' ∈ C; rw [hx']; exact haC⟩
  have hvalues : (k u).1 = (k u').1 := by
    rw [hk u, hk u']
    exact hx.trans hx'.symm
  exact hne (congrArg Subtype.val (k.injective (Subtype.ext hvalues)))

/-- A marked actual homeomorphism of the restricted map supplies the regular
closed-set premise of relative sphere shrinking. -/
theorem exists_homeomorph_approximating_flat_singularValues_fixing_marked_homeomorph
    (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hND : IsNowhereDense (SingularValues f))
    {C : Set DiagramSphere} (hC : IsClosed C)
    (k : (f ⁻¹' C) ≃ₜ C) (hk : ∀ x : f ⁻¹' C, (k x).1 = f x.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : DiagramSphere ≃ₜ DiagramSphere,
      (∀ x, dist (f x) (e x) < ε) ∧ ∀ x, f x ∈ C → e x = f x :=
  exists_homeomorph_approximating_flat_singularValues_fixing_closed f hf hfsurj hflat hND
    hC (disjoint_singularValues_of_marked_preimage_homeomorph f C k hk) hε

end Poincare4D
