import PCA2Boundary

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Closed-core collisions already have the correct label, for arbitrary source counts. -/
theorem core_attach_label {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hz : q.1.im = 0) (hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k'))
    (heq : pieceMap C N q = CoreFramedTubeBridge.explicitAttachMap sign count k' a) : k' = k := by
  obtain ⟨a0, _, _, htrace⟩ := pieceMap_trace C N q hq hz hζ
  by_contra hne
  have hdis := disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes sign (Ne.symm hne))
  have hsame := htrace.symm.trans heq
  change ExplicitFiniteGeneratorTubes.tube sign k _ = ExplicitFiniteGeneratorTubes.tube sign k' _ at hsame
  exact hdis ⟨_, rfl⟩ ⟨_, hsame.symm⟩

/-- The only unproved tube-separation part: annular points of this actual chosen map.
There is no quantification over arbitrary preparations. -/
def OffTubesAnnulusProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (q : ℂ × ℂ),
    q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε →
    q.1.im = 0 → ExplicitFiniteGeneratorTubes.radius sign k < ‖q.2‖ →
    ∀ (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k')),
      producedMap hJ sign k N ε₀ hε₀ q ≠ CoreFramedTubeBridge.explicitAttachMap sign count k' a

/-- Boundary plus the exact trace reduces the full field to that annular statement. -/
theorem off_tubes_of_annulus (hJ : junctionSmallTarget) (hAnn : OffTubesAnnulusProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε)
    (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k'))
    (heq : producedMap hJ sign k N ε₀ hε₀ q = CoreFramedTubeBridge.explicitAttachMap sign count k' a) :
    k' = k ∧ q ∈ SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  have hb : producedMap hJ sign k N ε₀ hε₀ q ∈ FiniteKinkBoundary.boundarySet sign := by
    rw [heq]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary sign count k' a
  have hz : q.1.im = 0 := (pieceMap_boundary T N q hq).mp hb
  by_cases hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · exact ⟨core_attach_label T.coordinates N q hq hz hζ count k' a heq, ⟨hz, hζ⟩⟩
  · exact False.elim (hAnn n sign k N ε₀ hε₀ q hq hz (lt_of_not_ge hζ) count k' a heq)

end PCA2
end Poincare4D.ParentCollarLead
