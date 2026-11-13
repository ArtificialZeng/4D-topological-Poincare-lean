import PCollStatementsR2
import RevPCPlug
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

/-- Revision 2: the plug of `ParentCollarR2`, type-checked against the frozen `SeamCollar` constructor: the plug supplies `ε, ε_pos, ε_lt`,
`parent`, `seam` (modulo the Stage gluing `parentMark = childMark`), `parentChart`, `parentChart_source`,
`parentChart_apply`; everything else is a hypothesis. -/
theorem seamCollar_of_plugR2 {T : LevelTree} {m : ℕ} (B : StageBase T m) (s : SeamIndex T m)
    (P : ParentCollarR2 (T.sign s.d s.parent) s.port s.count) (hplug : pcollParentHalfTargetR2)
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

namespace Poincare4D.RevPC
open Poincare4D.ParentCollarLead ThreeStageSmoothAtlas

theorem parentSide_mono {δ ε ε' : ℝ} (h : ε' ≤ ε) : parentSide δ ε' ⊆ parentSide δ ε := by
  rintro q ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨⟨lt_of_lt_of_le h1 h, by linarith, h3⟩, h4⟩

theorem compatOn_mono_left {S₁ S₁' S₂ : Set GlobalSelfPlumbing.Ambient} {X : Type*} (hS : S₁' ⊆ S₁)
    {f : S₁ → X} {g : S₂ → X} (h : compatOn f g) : compatOn (fun p : S₁' => f ⟨p, hS p.2⟩) g := by
  obtain ⟨τ, hτ, hτ'⟩ := h
  refine ⟨τ, hτ.mono ?_, fun p q hpq => hτ' ⟨p, hS p.2⟩ q hpq⟩
  rintro x ⟨hx, hr⟩; exact ⟨hS hx, hr⟩

theorem compatOn_mono_right {S₁ S₂ S₂' : Set GlobalSelfPlumbing.Ambient} {X : Type*} (hS : S₂' ⊆ S₂)
    {f : S₁ → X} {g : S₂ → X} (h : compatOn f g) : compatOn f (fun p : S₂' => g ⟨p, hS p.2⟩) := by
  obtain ⟨τ, hτ, hτ'⟩ := h
  refine ⟨τ, hτ.mono ?_, fun p q hpq => hτ' p ⟨q, hS q.2⟩ hpq⟩
  rintro x ⟨hx, y, hy⟩; exact ⟨hx, ⟨y, hS y.2⟩, hy⟩

/-- **F3 is fixed (COMPILED).** Every revision-2 collar restricts to every smaller width `ε' ≤ ε`, with the SAME
profile, `κ`, `η₀` and `G`. (In revision 1 the field `IsProfile lam δ (1/4) ε` blocked this.) -/
def ParentCollarR2.restrict {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ} (P : ParentCollarR2 sign k N)
    (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ P.ε) : ParentCollarR2 sign k N where
  ε := ε'
  ε_pos := h0
  ε_lt := lt_of_le_of_lt h1 P.ε_lt
  ε_small := by linarith [P.ε_small]
  η₀ := P.η₀
  η₀_pos := P.η₀_pos
  η₀_small := P.η₀_small
  κ := P.κ
  lam := P.lam
  lam_profile := P.lam_profile
  cone_fits := by linarith [P.cone_fits]
  G := P.G
  periodic := fun q hq => P.periodic q (parentSide_mono h1 hq)
  inj := fun q hq q' hq' => P.inj q (parentSide_mono h1 hq) q' (parentSide_mono h1 hq')
  emb := fun τ₀ => by
    have hsub : parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε' ∩ SmoothStageLead.phaseWindow τ₀ ⊆
        parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ SmoothStageLead.phaseWindow τ₀ :=
      fun q hq => ⟨parentSide_mono h1 hq.1, hq.2⟩
    have hincl : Topology.IsOpenEmbedding (Set.inclusion hsub) := by
      refine ⟨Topology.IsEmbedding.inclusion hsub, ?_⟩
      rw [Set.range_inclusion]
      have : {x : (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩
          SmoothStageLead.phaseWindow τ₀ : Set (ℂ × ℂ)) |
            (x : ℂ × ℂ) ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) ε' ∩
              SmoothStageLead.phaseWindow τ₀} =
          Subtype.val ⁻¹' {q : ℂ × ℂ | |q.1.im| < ε' ∧ ‖q.2‖ < ExplicitFiniteGeneratorTubes.radius sign k + ε'} := by
        ext ⟨x, ⟨⟨⟨_, _, hx3⟩, hx4⟩, hx5⟩⟩
        simp only [Set.mem_preimage]
        constructor
        · rintro ⟨⟨⟨a, b, _⟩, _⟩, _⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨⟨a, b, hx3⟩, hx4⟩, hx5⟩
      rw [this]
      refine IsOpen.preimage continuous_subtype_val (IsOpen.inter ?_ ?_)
      · exact isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const
      · exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    exact (P.emb τ₀).comp hincl
  trace := fun q hq => P.trace q (parentSide_mono h1 hq)
  boundary := fun q hq => P.boundary q (parentSide_mono h1 hq)
  off_tubes := fun q hq => P.off_tubes q (parentSide_mono h1 hq)
  off_outer := fun q hq => P.off_outer q (parentSide_mono h1 hq)
  local_formula := fun q hq => P.local_formula q (parentSide_mono h1 hq)
  outside_formula := fun q hq => P.outside_formula q (parentSide_mono h1 hq)
  cone_formula := fun j q hq => P.cone_formula j q (parentSide_mono h1 hq)
  smooth_neg := fun τ₀ i => by
    have hsub : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) ε' τ₀ ⊆
        negWindow (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ₀ :=
      fun q hq => ⟨⟨parentSide_mono h1 hq.1.1, hq.1.2⟩, hq.2⟩
    exact ⟨compatOn_mono_left hsub (P.smooth_neg τ₀ i).1, compatOn_mono_right hsub (P.smooth_neg τ₀ i).2⟩

end Poincare4D.RevPC
