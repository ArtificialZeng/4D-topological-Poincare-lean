import Submission.P4D.Port436
import Submission.P4D.FormalReparam

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LashofFormalTargetHomeomorph
open LashofFormalSpatialGerms
variable {E P M Q Q' : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace Q'] [ChartedSpace E M]
  [ChartedSpace E Q] [ChartedSpace E Q'] {X : Set M}

/-- Target transport acts on the two actual physical target points. The
original spatial domain and the actual near-diagonal source are unchanged. -/
def targetRepresentative (e : Q ≃ₜ Q') (F : FormalRepresentative (E := E) P M Q X) :
    FormalRepresentative (E := E) P M Q' X where
  domain := F.domain
  contains := F.contains
  base := ⟨fun z => e (F.base z), e.continuous.comp F.base.continuous⟩
  map := {
    source := F.map.source
    open_source := F.map.open_source
    section_mem_source := F.map.section_mem_source
    toFun := (e.prodCongr e) ∘ F.map.toFun
    continuousOn_toFun := (e.prodCongr e).continuous.comp_continuousOn F.map.continuousOn_toFun
    map_section := by
      intro b
      change e.prodCongr e (F.map.toFun ((FamilyBundle (E := E) P M F.domain).sectionMap b)) = _
      rw [F.map.map_section]
      rfl
    projection_eq := by
      intro z hz
      exact congrArg e (F.map.projection_eq z hz)
    fibre_injective := by
      intro b x hx y hy he
      exact F.map.fibre_injective b hx hy ((e.prodCongr e).injective he) }

@[simp] theorem targetRepresentative_source (e : Q ≃ₜ Q')
    (F : FormalRepresentative (E := E) P M Q X) :
    (targetRepresentative e F).map.source = F.map.source := rfl

@[simp] theorem targetRepresentative_apply (e : Q ≃ₜ Q')
    (F : FormalRepresentative (E := E) P M Q X)
    (z : FamilyTotal (E := E) P M F.domain) :
    (targetRepresentative e F).map.toFun z = e.prodCongr e (F.map.toFun z) := rfl

/-- The same uniform spatial and whole-section agreement witnesses work. -/
theorem targetRepresentative_agrees (e : Q ≃ₜ Q')
    {F G : FormalRepresentative (E := E) P M Q X} (h : UniformlyAgree F G) :
    UniformlyAgree (targetRepresentative e F) (targetRepresentative e G) := by
  obtain ⟨W,hXW,hWF,hWG,S,hS,hs,he⟩ := h
  refine ⟨W,hXW,hWF,hWG,S,hS,hs,?_⟩
  intro z hz
  exact ⟨(he z hz).1,(he z hz).2.1,congrArg (e.prodCongr e) (he z hz).2.2⟩

/-- Actual target transport on the original uniform formal germ quotient. -/
def targetGerm (e : Q ≃ₜ Q') (F : FormalGerm (E := E) P M Q X) :
    FormalGerm (E := E) P M Q' X :=
  Quotient.map (targetRepresentative e) (fun _ _ h => targetRepresentative_agrees e h) F

@[simp] theorem targetGerm_germ (e : Q ≃ₜ Q')
    (F : FormalRepresentative (E := E) P M Q X) :
    targetGerm e (germ F) = germ (targetRepresentative e F) := rfl

end LashofFormalTargetHomeomorph
#print axioms LashofFormalTargetHomeomorph.targetRepresentative
#print axioms LashofFormalTargetHomeomorph.targetRepresentative_agrees
#print axioms LashofFormalTargetHomeomorph.targetGerm
