import PCollStatements
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set
namespace Poincare4D.RevPC
open Poincare4D.SmoothStageLead Poincare4D.ParentCollarLead
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn physicalBoundary)
open GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology (loopCircle)

theorem parentPiece_im {δ ε : ℝ} {q : ℂ × ℂ} (h : q ∈ parentPiece δ ε) : q.1.im ≤ 0 := by
  rcases h with ⟨⟨_, _, h3⟩, h4⟩
  rcases h4 with h4 | h4
  · exact h4.le
  · rcases h3 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h4)

/-- The plug, type-checked against the frozen `SeamCollar` constructor: the plug supplies `ε, ε_pos, ε_lt`,
`parent`, `seam` (modulo the Stage gluing `parentMark = childMark`), `parentChart`, `parentChart_source`,
`parentChart_apply`; everything else is a hypothesis. -/
theorem seamCollar_of_plug {T : LevelTree} {m : ℕ} (B : StageBase T m) (s : SeamIndex T m)
    (P : ParentCollar (T.sign s.d s.parent) s.port s.count) (hplug : pcollParentHalfTarget)
    (Γ : ℂ × ℂ → Stage T m)
    (hΓ : ∀ q : ℂ × ℂ, q.1.im ≤ 0 → Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q))
    (hmark : ∀ a, s.parentMark a = s.childMark a)
    (periodic : ∀ q ∈ seamModel s.delta P.ε, Γ (q.1 + 1, q.2) = Γ q)
    (inj : ∀ q ∈ seamModel s.delta P.ε, ∀ q' ∈ seamModel s.delta P.ε, Γ q = Γ q' →
      q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ n : ℤ, q'.1.re = q.1.re + n)
    (emb : ∀ τ₀ : ℝ, Topology.IsOpenEmbedding
      (fun q : (seamModel s.delta P.ε ∩ phaseWindow τ₀ : Set (ℂ × ℂ)) => Γ q))
    (off_seams : ∀ q ∈ seamModel s.delta P.ε, Γ q ∈ seamLocus T m → q ∈ seamModelCore s.delta)
    (off_others : ∀ q ∈ seamModel s.delta P.ε, ∀ s' : SeamIndex T m, s' ≠ s → Γ q ∉ closedSeam T m s')
    (child : ∀ q ∈ seamModel s.delta P.ε, 0 < q.1.im →
      ∃ o : FiniteKinkPorts.Outside s.count,
        ((o.1 : ℂ), (o.2 : ℂ)) = childCoord s.count s.twist s.delta q ∧
        Γ q = blockIn T m (s.d + 1) s.hd s.w (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o))
    (child_interior : ∀ q ∈ seamModel s.delta P.ε, 0 < q.1.im → ‖q.2‖ < s.delta →
      ∃ h : childCoord s.count s.twist s.delta q ∈
          ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label s.count)),
        Γ q = stageBlockMap T m (s.d + 1) s.hd s.w none ⟨_, h⟩)
    (boundary : ∀ q ∈ seamModel s.delta P.ε, (Γ q ∈ physicalBoundary T m ↔ q ∈ seamModelBoundary s.delta))
    (hbase : ∀ pc : ℝ → OpenPartialHomeomorph (Stage T m) H4,
      (∀ τ₀, (pc τ₀).source = Γ '' (parentPiece s.delta P.ε ∩ phaseWindow τ₀)) → ∀ τ₀ j, Compat (pc τ₀) (B.chart j))
    (childChart : ℝ → ℝ → OpenPartialHomeomorph (Stage T m) H4)
    (childChart_source : ∀ τ₀ θ₀, (childChart τ₀ θ₀).source = Γ '' (childPiece s.delta P.ε θ₀ ∩ phaseWindow τ₀))
    (childChart_apply : ∀ τ₀ θ₀, ∀ q ∈ childPiece s.delta P.ε θ₀ ∩ phaseWindow τ₀,
      (childChart τ₀ θ₀ (Γ q)).val = !₂[s.delta - ‖q.2‖, q.1.re, q.1.im, argNear θ₀ q.2])
    (childChart_base : ∀ τ₀ θ₀ j, Compat (childChart τ₀ θ₀) (B.chart j)) :
    Nonempty (SeamCollar B s) := by
  obtain ⟨hpar, hseam, hch⟩ := hplug T m s P
  have himg : ∀ τ₀, Γ '' (parentPiece s.delta P.ε ∩ phaseWindow τ₀) =
      (fun q => blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q)) ''
        (parentPiece s.delta P.ε ∩ phaseWindow τ₀) :=
    fun τ₀ => image_congr (fun q hq => hΓ q (parentPiece_im hq.1))
  choose pc hsrc happ using hch
  have hsrc' : ∀ τ₀, (pc τ₀).source = Γ '' (parentPiece s.delta P.ε ∩ phaseWindow τ₀) :=
    fun τ₀ => (hsrc τ₀).trans (himg τ₀).symm
  exact ⟨{
    ε := P.ε, ε_pos := P.ε_pos, ε_lt := P.ε_lt, Γ := Γ, periodic := periodic, inj := inj, emb := emb
    seam := fun q hq h0 hd => by
      obtain ⟨a, h1, h2, h3⟩ := hseam q hq (le_of_eq h0) h0 hd
      exact ⟨a, h1, h2, by rw [hΓ q (le_of_eq h0), ← hmark a]; exact h3⟩
    off_seams := off_seams, off_others := off_others, child := child, child_interior := child_interior
    parent := fun q hq h0 => by rw [hΓ q h0]; exact hpar q hq h0
    boundary := boundary
    parentChart := pc, parentChart_source := hsrc'
    parentChart_apply := fun τ₀ q hq => by rw [hΓ q (parentPiece_im hq.1)]; exact happ τ₀ q hq
    parentChart_base := hbase pc hsrc'
    childChart := childChart, childChart_source := childChart_source, childChart_apply := childChart_apply
    childChart_base := childChart_base }⟩

end Poincare4D.RevPC
