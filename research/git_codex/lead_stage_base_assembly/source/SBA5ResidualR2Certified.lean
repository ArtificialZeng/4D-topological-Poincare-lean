import SBA5ResidualR2Choice
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (normalRadius)
open SmoothStageLead
open SBase (Chart NormalChart Formula plumbingDomain plumbingCoord LocalRep outerDomain outerCoord OutsideRep rimDomain rimCoord portDomain normalCoord PortRep)
variable {n : ℕ}

/-- Literal copy of the A1BlockFamily shape conjunct, retained in the type. -/
def A1Shape (sign : Fin n → Bool) (e : Chart sign) : Prop :=
  (∃ c θ η, 0 < η ∧ η < normalRadius ∧ NormalChart sign c θ η e) ∨
  (∃ k σ α β η, 0 < η ∧ Formula sign (plumbingDomain σ η) (plumbingCoord α β) (LocalRep sign k) e) ∨
  (∃ α η, 0 < η ∧ η < 1/16 ∧ Formula sign (outerDomain η) (outerCoord n α) (OutsideRep sign) e) ∨
  (∃ α β η, 0 < η ∧ η < normalRadius ∧ Formula sign (rimDomain η) (rimCoord n α β) (OutsideRep sign) e) ∨
  (∃ a c θ η, 0 < η ∧ η < normalRadius ∧ Formula sign (portDomain a c η) (normalCoord θ) (PortRep sign a) e)

/-- Diagnostic repair candidate. No accepted consumer is changed to use it. -/
structure CertifiedRawAtlas (sign : Fin n → Bool) where
  raw : RawAtlas sign
  literal : ∀ i, A1Shape sign (raw.chart i) ∨
    ∃ b : Option (FiniteKinkPorts.Label n), raw.chart i = (SBase.blockPatch sign b).half

theorem certifiedRawAtlas_of_A1 (h : SBase.A1) (sign : Fin n → Bool) : Nonempty (CertifiedRawAtlas sign) := by
  obtain ⟨I,e,hg,hc,hcover,hshape⟩ := h.2.2.2.2.2 n sign
  let chart : I ⊕ Option (FiniteKinkPorts.Label n) → Chart sign := Sum.elim e (fun i => (SBase.blockPatch sign i).half)
  let R : RawAtlas sign := {
    I := I ⊕ Option (FiniteKinkPorts.Label n)
    chart := chart
    cover := by
      intro p
      by_cases hp : p ∈ FiniteKinkBoundary.boundarySet sign
      · obtain ⟨i,hi⟩ := hcover p hp
        exact ⟨Sum.inl i,hi⟩
      · obtain ⟨i,q,hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨p,hp⟩
        refine ⟨Sum.inr i,?_⟩
        change p ∈ (SBase.blockPatch sign i).half.source
        rw [AmbientPatch.half_source]
        exact ⟨q,congrArg Subtype.val hq⟩
    good := by
      intro i
      cases i with
      | inl i => exact hg i
      | inr i => exact blockPatch_good sign i
    compat := by
      intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact hc i j
        | inr j => exact (hg i).2 j
      | inr i =>
        cases j with
        | inl j => exact ((hg j).2 i).symm
        | inr j => exact blockPatch_compat sign i j }
  refine ⟨⟨R,?_⟩⟩
  intro i
  cases i with
  | inl i => exact Or.inl (hshape i)
  | inr i => exact Or.inr ⟨i,rfl⟩

def certifiedOfA1 (h : SBase.A1) (sign : Fin n → Bool) : CertifiedRawAtlas sign :=
  Classical.choice (certifiedRawAtlas_of_A1 h sign)

theorem certified_choice_retains_shape (h : SBase.A1) (sign : Fin n → Bool)
    (i : (certifiedOfA1 h sign).raw.I) :
    A1Shape sign ((certifiedOfA1 h sign).raw.chart i) ∨
      ∃ b, (certifiedOfA1 h sign).raw.chart i = (SBase.blockPatch sign b).half :=
  (certifiedOfA1 h sign).literal i
end Poincare4D.SBA5.R2
