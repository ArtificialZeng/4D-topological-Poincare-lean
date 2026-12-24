import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.TangentMicrobundle

noncomputable section

/-! Isomorphisms are germs near the entire section. Their charts need not
extend to homeomorphisms of the entire representative total spaces. -/
noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing
open Set Topology
open scoped ContinuousMap
universe u v w w' w''

namespace Microbundle
variable {E : Type v} [TopologicalSpace E] [Zero E]
variable {B : Type u} [TopologicalSpace B]
variable {T : Type w} [TopologicalSpace T]
variable {T' : Type w'} [TopologicalSpace T']
variable {T'' : Type w''} [TopologicalSpace T'']

/-- An isomorphism of microbundle germs over the identity of the base.
Only a neighbourhood of the section, encoded by the partial homeomorphism,
is identified. This deliberately does not require a global homeomorphism. -/
structure GermEquiv (ξ : Microbundle E B T) (η : Microbundle E B T') where
  chart : OpenPartialHomeomorph T T'
  section_mem_source : ∀ b, ξ.sectionMap b ∈ chart.source
  map_section : ∀ b, chart (ξ.sectionMap b) = η.sectionMap b
  projection_eq : ∀ z ∈ chart.source, η.projection (chart z) = ξ.projection z

namespace GermEquiv
variable {ξ : Microbundle E B T} {η : Microbundle E B T'}
variable {ζ : Microbundle E B T''}

theorem section_mem_target (g : GermEquiv ξ η) (b : B) :
    η.sectionMap b ∈ g.chart.target := by
  rw [← g.map_section b]
  exact g.chart.map_source (g.section_mem_source b)

def refl (ξ : Microbundle E B T) : GermEquiv ξ ξ where
  chart := OpenPartialHomeomorph.refl T
  section_mem_source _ := mem_univ _
  map_section _ := rfl
  projection_eq _ _ := rfl

def symm (g : GermEquiv ξ η) : GermEquiv η ξ where
  chart := g.chart.symm
  section_mem_source := g.section_mem_target
  map_section b := by
    rw [← g.map_section b]
    exact g.chart.left_inv (g.section_mem_source b)
  projection_eq z hz := by
    have h := g.projection_eq (g.chart.symm z) (g.chart.map_target hz)
    rw [g.chart.right_inv hz] at h
    exact h.symm

def trans (g : GermEquiv ξ η) (h : GermEquiv η ζ) : GermEquiv ξ ζ where
  chart := g.chart.trans h.chart
  section_mem_source b := by
    exact ⟨g.section_mem_source b, by
      change g.chart (ξ.sectionMap b) ∈ h.chart.source
      rw [g.map_section b]
      exact h.section_mem_source b⟩
  map_section b := by
    change h.chart (g.chart (ξ.sectionMap b)) = ζ.sectionMap b
    rw [g.map_section b, h.map_section b]
  projection_eq z hz := by
    change ζ.projection (h.chart (g.chart z)) = ξ.projection z
    exact (h.projection_eq (g.chart z) hz.2).trans (g.projection_eq z hz.1)

end GermEquiv

/-- The trivial microbundle has total space `B × E`, zero section, and first
projection. Unlike the tangent construction this has a global product chart. -/
def trivial (E : Type v) (B : Type u) [TopologicalSpace E] [Zero E]
    [TopologicalSpace B] : Microbundle E B (B × E) where
  sectionMap := ⟨fun b => (b, 0), continuous_id.prodMk continuous_const⟩
  projection := ⟨Prod.fst, continuous_fst⟩
  projection_section _ := rfl
  localChart _ := ⟨⊤, OpenPartialHomeomorph.refl (B × E), mem_univ _,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => mem_univ _⟩

/-- Global triviality of the germ is additional data, not part of local
microbundle triviality. It may not be inferred from a product total space. -/
def IsTrivial (ξ : Microbundle E B T) : Prop :=
  Nonempty (GermEquiv ξ (trivial E B))

theorem trivial_isTrivial : (trivial E B).IsTrivial := ⟨GermEquiv.refl _⟩

theorem IsTrivial.of_germEquiv {ξ : Microbundle E B T} {η : Microbundle E B T'}
    (g : GermEquiv ξ η) (h : η.IsTrivial) : ξ.IsTrivial := by
  obtain ⟨h⟩ := h
  exact ⟨g.trans h⟩

end Microbundle

section Euclidean
variable (E : Type v) [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- For the self-charted model space only, difference coordinates give a
germ equivalence with the trivial microbundle. No general manifold analogue
of this global trivialization is asserted. -/
def modelTangentGermEquiv :
    Microbundle.GermEquiv (tangentMicrobundle (E := E) (M := E))
      (Microbundle.trivial E E) where
  chart := tangentChart (OpenPartialHomeomorph.refl E)
  section_mem_source _ := ⟨mem_univ _, mem_univ _⟩
  map_section b := tangentChart_diagonal _ b
  projection_eq _ _ := rfl

theorem model_tangent_isTrivial :
    (tangentMicrobundle (E := E) (M := E)).IsTrivial :=
  ⟨modelTangentGermEquiv E⟩

end Euclidean
end PunctureSmoothing
