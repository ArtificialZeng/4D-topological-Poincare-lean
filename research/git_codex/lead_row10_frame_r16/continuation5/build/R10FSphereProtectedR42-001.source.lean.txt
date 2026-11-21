import R10FProtectedDesignR42
import R10FSphereTargetR42

/-! A closed singular-free set on the actual induced β target chart. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign IdealHandleModel ActualAlphaDesign

def SphereProtectedOn {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (s : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere) : Prop :=
  ∃ C : Set DiagramSphere, IsClosed C ∧ Disjoint C (SingularValues (betaSphereMapR4 B s t)) ∧
    betaSphereMapR4 B s t (s ∞) ∈ C ∧
    ∀ x : B.Interior, x.val ∈ range B.collar →
      betaSphereMapR4 B s t (s (OnePoint.some x)) ∈ C

theorem sphereFromInterior_reads {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (g : BetaInteriorGeometryR4 B) (e : OnePoint (betaTargetInterior B) ≃ₜ DiagramSphere)
    (x : OnePoint B.Interior) :
    sphereFromInterior B g e (B.sphereQ x) = e (betaInteriorOnePoint B g x) := rfl

theorem b8_protected_of_meeting {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) (g : BetaInteriorGeometryR4 M.B)
    (s : OnePoint M.B.Interior ≃ₜ DiagramSphere)
    (e : OnePoint (betaTargetInterior M.B) ≃ₜ DiagramSphere) :
    SphereProtectedOn M.B s (sphereFromInterior M.B g e) := by
  let t := sphereFromInterior M.B g e
  let q := betaInteriorOnePoint M.B g
  have hrel := (actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid
    M.θ M.admissible).2.2 M.qA M.alpha_exact
  obtain ⟨a,_,ha⟩ := hrel.2.1 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  let Z : Set (betaTargetInterior M.B) := (fun y => M.r y.val) ⁻¹' (a '' protectedCollar)
  have hZ : IsClosed Z := by
    apply (a.isClosedMap _ ?_).preimage (M.r.continuous.comp continuous_subtype_val)
    exact isClosed_le continuous_const continuous_subtype_val.fst.norm
  let W : Set (OnePoint (betaTargetInterior M.B)) :=
    (OnePoint.some '' Zᶜ)ᶜ
  have hW : IsClosed W := (OnePoint.isOpenMap_coe _ hZ.isOpen_compl).isClosed_compl
  have hwInf : (∞ : OnePoint (betaTargetInterior M.B)) ∈ W := by
    rintro ⟨z,_,hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hwCoe (z : betaTargetInterior M.B) : (z : OnePoint (betaTargetInterior M.B)) ∈ W ↔ z ∈ Z := by
    constructor
    · intro hz
      by_contra hn
      exact hz ⟨z,hn,rfl⟩
    · rintro hz ⟨w,hw,he⟩
      exact hw (OnePoint.coe_injective he ▸ hz)
  have hunique (x y : OnePoint M.B.Interior) (hx : q x ∈ W) (hxy : q x = q y) : x = y := by
    cases x using OnePoint.rec <;> cases y using OnePoint.rec
    · rfl
    · exact (OnePoint.coe_ne_infty _ hxy.symm).elim
    · exact (OnePoint.coe_ne_infty _ hxy).elim
    · rename_i x y
      have hx' := (hwCoe (betaInteriorMap M.B g x)).mp hx
      obtain ⟨z,hzp,hza⟩ := hx'
      let d : designCarrier O.readout := ⟨z,protected_mem_carrier O.readout hzp⟩
      have hzq : M.B.q (meetDesign M d) = M.B.q x.val := by
        apply M.r.injective
        exact (meetDesign_read M d).trans ((ha _ hzp).symm.trans hza)
      have hqy : M.B.q x.val = M.B.q y.val :=
        congrArg Subtype.val (OnePoint.coe_injective hxy)
      have hd := protected_design_avoids_support M (x := d) hzp
      exact congrArg OnePoint.some (Subtype.ext
        ((M.B.singleton_off_support hd hzq).symm.trans
          (M.B.singleton_off_support hd (hzq.trans hqy))))
  have hread (z : DiagramSphere) : betaSphereMapR4 M.B s t z = e (q (s.symm z)) :=
    sphereFromInterior_reads _ _ _ _
  refine ⟨e '' W,e.isClosedMap _ hW,disjoint_left.mpr ?_,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩ ⟨x,y,hne,hx,hy⟩
    rw [hread] at hx hy
    have hx' := e.injective hx
    have hy' := e.injective hy
    exact hne (s.symm.injective (hunique _ _ (hx'.symm ▸ hw) (hx'.trans hy'.symm)))
  · rw [hread, Homeomorph.symm_apply_apply]
    exact ⟨∞,hwInf,rfl⟩
  · rintro x ⟨u,hu⟩
    rw [hread, Homeomorph.symm_apply_apply]
    refine ⟨q ↑x,(hwCoe _).mpr ?_,rfl⟩
    refine ⟨(M.designLift u).val,M.collar_protected u,?_⟩
    change a (M.designLift u).val = M.r (M.B.q x.val)
    rw [ha _ (M.collar_protected u), ← beta_collared_read M u, hu]

end Poincare4D.R10F.R42
