import PlanarDiskRestrictionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation

def sourceFootDiskHomeomorph (h : ℂ ≃ₜ ℂ) (Q : ℝ) (hQ : 0<Q)
    (hext : ∀ z, z∉ball (0:ℂ) 1 → h z=Q • star z) :
    disk ≃ₜ closedBall (0:ℂ) Q :=
  h.subtype (sourceFoot_unitClosedBall_iff h Q hQ hext)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap disk}

/-- Restrict the SAME actual global h to BOTH the whole closed disk and the
genuine outside base. Neither restricted homeomorphism is a success premise. -/
def sourceFootNormalizationOfGlobalMap
    (G : CompatiblePlumbingData cap disk P) (a : ℝ) (ha : CutRadius G a)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (h : ℂ ≃ₜ ℂ)
    (hext : ∀ z, z∉ball (0:ℂ) 1 → h z=(FiniteKinkPorts.outerRadius n) • star z)
    (hfoot : ∀ (l : Label P) (u : ℂ), ‖u‖≤a →
      h (center l+u)=FiniteKinkPorts.center (κ l.1,l.2)+
        (GlobalSelfPlumbing.portRadius/a) • star u) :
    ActualSourceFootNormalization cap P G a ha n κ := by
  let hd := sourceFootDiskHomeomorph h (FiniteKinkPorts.outerRadius n)
    (FiniteKinkPorts.outerRadius_pos n) hext
  have hb : 0<GlobalSelfPlumbing.portRadius := by norm_num [GlobalSelfPlumbing.portRadius]
  have hOpen : ∀ (l : Label P) (z : ℂ),
      z∈ball (center l) a ↔ h z∈ball (FiniteKinkPorts.center (κ l.1,l.2))
        GlobalSelfPlumbing.portRadius := fun l z =>
    sourceFoot_openBall_iff h (center l) (FiniteKinkPorts.center (κ l.1,l.2))
      a GlobalSelfPlumbing.portRadius ha.positive hb (hfoot l) z
  have hOutside : ∀ z : disk,
      (∀ l : Label P,a≤dist z.val (center l)) ↔
        (hd z).val∈FiniteKinkPorts.outsideBase n := by
    intro z
    change (∀ l : Label P,a≤dist z.val (center l)) ↔
      h z.val∈closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n) ∧
        h z.val∉⋃ l : FiniteKinkPorts.Label n,
          ball (FiniteKinkPorts.center l) GlobalSelfPlumbing.portRadius
    constructor
    · intro hz
      refine ⟨(hd z).property,?_⟩
      intro hin
      obtain ⟨m,hm⟩ := mem_iUnion.mp hin
      let l : Label P := (κ.symm m.1,m.2)
      have hm' : h z.val∈ball (FiniteKinkPorts.center (κ l.1,l.2))
          GlobalSelfPlumbing.portRadius := by
        simpa only [l,Equiv.apply_symm_apply] using hm
      exact not_lt_of_ge (hz l) (mem_ball.mp ((hOpen l z.val).mpr hm'))
    · intro hz l
      by_contra hn
      have hin : z.val∈ball (center l) a := mem_ball.mpr (lt_of_not_ge hn)
      exact hz.2 (mem_iUnion.mpr ⟨(κ l.1,l.2),(hOpen l z.val).mp hin⟩)
  let B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n := {
    toFun := fun z => ⟨(hd z.val).val,(hOutside z.val).mp z.property⟩
    invFun := fun w => ⟨hd.symm ⟨w.val,w.property.1⟩,(hOutside _).mpr (by
      rw [hd.apply_symm_apply]
      exact w.property)⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change hd.symm (hd z.val)=z.val
      exact hd.symm_apply_apply z.val
    right_inv := by
      intro w
      apply Subtype.ext
      change (hd (hd.symm ⟨w.val,w.property.1⟩)).val=w.val
      rw [hd.apply_symm_apply]
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (hd.continuous.comp continuous_subtype_val)
    continuous_invFun := by
      have hw : Continuous (fun w : FiniteKinkPorts.Base n =>
          (⟨w.val,w.property.1⟩ : closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))) :=
        continuous_subtype_val.subtype_mk _
      exact (hd.symm.continuous.comp hw).subtype_mk _ }
  refine {
    h := hd
    exterior := ?_
    closed_foot := ?_
    outside := B
    outside_eq := ?_ }
  · intro z
    change h (z:ℂ)=(FiniteKinkPorts.outerRadius n) • star (z:ℂ)
    exact hext _ (by simp)
  · intro i side u hu
    change h (center (i,side)+u)=_
    exact hfoot (i,side) u hu
  · intro z
    rfl

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFootNormalizationOfGlobalMap
