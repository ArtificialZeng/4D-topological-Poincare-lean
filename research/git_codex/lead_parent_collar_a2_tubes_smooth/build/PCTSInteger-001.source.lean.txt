import PCTSEdgePreflight

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

def phaseShift (s : ℝ) (q : Ambient) : Ambient := (q.1+s,q.2)

theorem contDiff_phaseShift (s : ℝ) : ContDiff ℝ ∞ (phaseShift s) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

theorem phaseShift_neg (s : ℝ) (q : Ambient) : phaseShift (-s) (phaseShift s q) = q := by
  apply Prod.ext
  · simp [phaseShift,add_assoc]
  · rfl

theorem phaseShift_window (δ ε τ s : ℝ) (q : Ambient) :
    phaseShift s q ∈ negWindow δ ε (τ+s) ↔ q ∈ negWindow δ ε τ := by
  rw [negWindow_eq,negWindow_eq]
  change (|(q.1+(s:ℂ)).im| < ε ∧ ‖q.2‖ < δ+ε ∧ |(q.1+(s:ℂ)).re-(τ+s)| < 1/4 ∧ (q.1+(s:ℂ)).im < 0) ↔ _
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re]
  have he : q.1.re+s-(τ+s) = q.1.re-τ := by ring
  rw [he] <;> rfl

theorem phaseReduce_int_shift (z : ℤ) (q : Ambient) : phaseReduce (phaseShift (z:ℝ) q) = phaseReduce q := by
  apply Prod.ext
  · apply Complex.ext
    · simp [phaseReduce,phaseShift,Int.fract_add_intCast]
    · simp [phaseReduce,phaseShift]
  · rfl

theorem pieceMap_int_shift {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (z : ℤ) (q : Ambient) :
    pieceMap C N (phaseShift (z:ℝ) q) = pieceMap C N q := by
  have he := phaseReduce_int_shift z q
  by_cases h : phaseReduce q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε
  · have hL : phaseReduce (phaseShift (z:ℝ) q) ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
      rw [he]
      exact h
    unfold pieceMap
    rw [dite_eq_left hL,dite_eq_left h]
    exact rawPoint_congr C N he hL h _ _
  · have hL : ¬ phaseReduce (phaseShift (z:ℝ) q) ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
      rw [he]
      exact h
    unfold pieceMap
    rw [dite_eq_right hL,dite_eq_right h]

/-- Both compatibility directions transport through a phase translation, including
restriction to a smaller translated source. This needs no unsupported inverse chart. -/
theorem compatOn_phaseShift {X : Type*} {S U R : Set Ambient}
    (s : ℝ) (f : S → X) (F : U → X) (g : R → X)
    (hmem : ∀ q ∈ S, phaseShift s q ∈ U)
    (hform : ∀ q : S, f q = F ⟨phaseShift s q,hmem q q.2⟩)
    (hcomp : compatOn F g ∧ compatOn g F) : compatOn f g ∧ compatOn g f := by
  constructor
  · obtain ⟨τ,hτ,hτeq⟩ := hcomp.1
    have hO : ∀ q ∈ {p | ∃ hp : p ∈ S, f ⟨p,hp⟩ ∈ range g},
        phaseShift s q ∈ {p | ∃ hp : p ∈ U, F ⟨p,hp⟩ ∈ range g} := by
      intro q hq
      obtain ⟨hq,p,he⟩ := hq
      exact ⟨hmem q hq,p,he.trans (hform ⟨q,hq⟩)⟩
    refine ⟨τ ∘ phaseShift s,hτ.comp (contDiff_phaseShift s).contDiffOn hO,?_⟩
    intro p q he
    exact hτeq ⟨phaseShift s p,hmem p p.2⟩ q ((hform p).symm.trans he)
  · obtain ⟨τ,hτ,hτeq⟩ := hcomp.2
    have hO : {p | ∃ hp : p ∈ R, g ⟨p,hp⟩ ∈ range f} ⊆
        {p | ∃ hp : p ∈ R, g ⟨p,hp⟩ ∈ range F} := by
      intro p hp
      obtain ⟨hp,q,he⟩ := hp
      exact ⟨hp,⟨phaseShift s q,hmem q q.2⟩,(hform q).symm.trans he⟩
    refine ⟨phaseShift (-s) ∘ τ,(contDiff_phaseShift (-s)).comp_contDiffOn (hτ.mono hO),?_⟩
    intro p q he
    have hh := hτeq p ⟨phaseShift s q,hmem q q.2⟩ (he.trans (hform q))
    change (q : Ambient) = phaseShift (-s) (τ p)
    rw [← hh,phaseShift_neg]

def phaseShiftHomeomorph (s : ℝ) : Ambient ≃ₜ Ambient where
  toFun := phaseShift s
  invFun := phaseShift (-s)
  left_inv := phaseShift_neg s
  right_inv := by intro q; simpa using phaseShift_neg (-s) q
  continuous_toFun := (contDiff_phaseShift s).continuous
  continuous_invFun := (contDiff_phaseShift (-s)).continuous

/-- Open chart images and embeddings transport through the very same phase shift. -/
theorem openEmbedding_phaseShift {X : Type*} [TopologicalSpace X] {S U : Set Ambient}
    (s : ℝ) (hS : IsOpen S) (hU : IsOpen U) (f : S → X) (F : U → X)
    (hmem : ∀ q ∈ S, phaseShift s q ∈ U)
    (hform : ∀ q : S, f q = F ⟨phaseShift s q,hmem q q.2⟩)
    (hF : IsOpenEmbedding F) : IsOpenEmbedding f := by
  let σ : S → U := fun q => ⟨phaseShift s q,hmem q q.2⟩
  have hσ : IsOpenEmbedding σ := IsOpenEmbedding.of_comp σ hU.isOpenEmbedding_subtypeVal
    ((phaseShiftHomeomorph s).isOpenEmbedding.comp hS.isOpenEmbedding_subtypeVal)
  have he : f = F ∘ σ := funext hform
  rw [he]
  exact hF.comp hσ

end PCTS
end Poincare4D.ParentCollarLead
