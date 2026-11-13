import JointMeetingTarget
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.JointAssociation
open FiniteBranchingPlumbingTower IdealHandleModel ActualAlphaDesign
variable {T : LevelTree} {O : OrderedAssociation T} {D : PlacementContractR2.SBDefiningData T}
variable {Y : Type} [MetricSpace Y] (M : Meeting O D Y)

/-- Specialize the exact frozen alpha target to this selected S,theta,qA.
The target remains an explicit hypothesis. -/
theorem alpha_instantiation (h : actualAlphaDesignQuotientTarget) :
    protectedCollar ⊆ designCarrier O.readout ∧
    range (fun a : designCarrier O.readout => M.qA a.val) = univ ∧
    ∃ f : DesignSpace O.readout → Y, IsQuotientMap f ∧ IsProperMap f ∧
      (∀ a : designCarrier O.readout, f (designProjection O.readout a) = M.qA a.val) ∧
      (∀ a b : designCarrier O.readout,
        f (designProjection O.readout a) = f (designProjection O.readout b) ↔
          HandleAlphaRel (pathDesignOf O.readout) M.θ a.val b.val) :=
  h T O.base_infinite O.readout O.readout_valid M.θ M.admissible M.qA M.alpha_exact

/-- Descent on a quotient is fixed by the representative equation. -/
theorem descent_unique (f : DesignSpace O.readout → Y)
    (hf : ∀ a : designCarrier O.readout, f (designProjection O.readout a) = M.qA a.val) :
    f = M.f := by
  funext z
  induction z using Quot.ind with
  | _ a => exact (hf a).trans (M.f_rep a).symm

/-- Alpha's selected descent certificates therefore apply to the SAME M.f. -/
theorem selected_descent (h : actualAlphaDesignQuotientTarget) :
    IsQuotientMap M.f ∧ IsProperMap M.f := by
  obtain ⟨_,_,f,hq,hp,hrep,_⟩ := alpha_instantiation M h
  have he := descent_unique M f hrep
  simpa only [he] using And.intro hq hp

/-- Exact instantiation of the frozen beta design target, with the same tuple. -/
theorem beta_design_instantiation :
    ActualBetaDesign.actualBetaDesignIdentificationTarget M.B M.f M.designCollar :=
  ⟨M.g,M.g_embedding,M.g_range,M.collar_lift,M.r,M.representative⟩

namespace Meeting.ConsumerBinding
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
variable {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
variable {P : ThreadingContract.OpenCassonPlacement F X} {model : X ≃ₜ D.Retained}
variable (C : M.ConsumerBinding P model)

def qAlpha : C(ThreadingContract.OpenHandle Q,Y) :=
  ⟨fun x => M.qA (C.nu x), M.qA.continuous.comp C.nu.continuous⟩

theorem protected_consumer (u : ThreadingContract.OpenCollar Q F.cut) :
    C.nu u.val ∈ protectedCollar := by
  rw [← C.collar_coordinates u]
  exact M.collar_protected (C.delta u)

theorem collar_commutes (u : ThreadingContract.OpenCollar Q F.cut) :
    qAlpha M C u.val = ActualBetaDesign.betaOnPlacement M.B P model M.r (P.collar u) := by
  change M.qA (C.nu u.val) = M.r (M.B.q (model (P.collar u)))
  rw [C.collar_model,← M.collar_lift,M.representative,M.f_rep,C.collar_coordinates]

/-- Conditional consumer, retaining the IDENTIFICATION's r. The beta recognition
proof is a separate explicit hypothesis. No geometric recognition is proved. -/
theorem beta_common_instantiation (h : M.recognitionTarget) :
    ActualBetaDesign.actualBetaToCommonQuotientTarget M.B P model (qAlpha M C) := by
  refine ⟨M.r,?_,?_,?_,collar_commutes M C⟩
  · exact (M.r.isQuotientMap.comp M.B.quotient_q).comp model.isQuotientMap
  · exact h.1.comp model.isProperMap
  · intro η hη hpos
    obtain ⟨b,hclose,hfix⟩ := h.2 (fun x => η (model.symm x))
      (hη.comp model.symm.continuous) (fun x => hpos (model.symm x))
    refine ⟨model.trans b,?_,?_⟩
    · intro x
      simpa [ActualBetaDesign.betaOnPlacement] using hclose (model x)
    · rintro x ⟨u,rfl⟩
      change b (model (P.collar u)) = M.r (M.B.q (model (P.collar u)))
      apply hfix
      exact ⟨C.delta u,(C.collar_model u).symm⟩

end Meeting.ConsumerBinding
end Poincare4D.JointAssociation
