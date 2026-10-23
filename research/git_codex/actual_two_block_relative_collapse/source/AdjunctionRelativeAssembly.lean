import AdjunctionRelativeSecond

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTwoBlockRelativeCollapse.Generic
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v w
variable {A : Type u} {B : Type v} {X : Type w}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable [CompactSpace A] [T2Space B] [T2Space X]
variable (i : C(A,B)) (f : C(A,X)) (hi : Injective i) (hf : Injective f)
variable (K : Set B) (hK : IsClosed K) (P : Set X)

include hi hf hK in
/-- Two relative phases on the original adjunction space, with the entire
attaching set retained in the first phase. -/
theorem exists_adjunction_relative_retract
    (Dchild : StrongDeformationRetract (K ∪ range i))
    (Dparent : StrongDeformationRetract P)
    (hattach : ∀ a, i a ∈ K → f a ∈ P) :
    Nonempty (StrongDeformationRetract (finalCore i f K P)) := by
  obtain ⟨F,hF0,_hFc,_hFl,hF1,hFfixed⟩ :=
    exists_second_phase i f hi hf K hK P Dparent hattach
  let R := firstRetraction i f K Dchild
  let mid : C(Q i f,Q i f) :=
    ⟨fun q => (R q).val,continuous_subtype_val.comp R.continuous⟩
  let ret : C(Q i f,finalCore i f K P) :=
    ⟨fun q => ⟨F (1,R q),hF1 (R q)⟩,
      (F.continuous.comp (continuous_const.prodMk R.continuous)).subtype_mk _⟩
  let last : C(Q i f,Q i f) :=
    ((ContinuousMap.id (Q i f)).restrict (finalCore i f K P)).comp ret
  let H₁ : HomotopyRel (ContinuousMap.id (Q i f)) mid (finalCore i f K P) := {
    toHomotopy := {
      toContinuousMap := ⟨firstMotion i f K Dchild,continuous_firstMotion i f K Dchild⟩
      map_zero_left := firstMotion_zero i f K Dchild
      map_one_left := fun _ => rfl }
    prop' := fun s q hq =>
      firstMotion_fixed i f K Dchild s q (finalCore_subset i f K P hq) }
  let H₂ : HomotopyRel mid last (finalCore i f K P) := {
    toHomotopy := {
      toContinuousMap := ⟨fun p => F (p.1,R p.2),
        F.continuous.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd))⟩
      map_zero_left := fun q => hF0 (R q)
      map_one_left := fun _ => rfl }
    prop' := by
      intro s q hq
      have hr : (R q).val = q :=
        firstMotion_fixed i f K Dchild 1 q (finalCore_subset i f K P hq)
      exact hFfixed s (R q) (hr.symm ▸ hq) }
  exact ⟨⟨ret,H₁.trans H₂⟩⟩

end Poincare4D.ActualTwoBlockRelativeCollapse.Generic
