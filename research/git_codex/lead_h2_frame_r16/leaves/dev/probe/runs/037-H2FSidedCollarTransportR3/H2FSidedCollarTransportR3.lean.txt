import H2FSidedPieceR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F.SidedCarrier

open DifferentialGeometry.Topology.Handle
open CompactTriadInterface (Corner5 triadModel CollaredFace collarZero)
open TriadContractR5 (EndCollar)

variable {X Y L : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace L]
  [ChartedSpace Corner5 X] [ChartedSpace Corner5 Y]
  [ChartedSpace (EuclideanHalfSpace 4) L]

/-- Transport an end-collar model along the whole-carrier diffeomorphism. -/
def pullEndCollarR3 (e : Y ≃ₘ^∞⟮triadModel,triadModel⟯ X)
    {F : Set X} (E : EndCollar L F) : EndCollar L (e ⁻¹' F) := by
  let h := e.toHomeomorph.toOpenPartialHomeomorph
  have hs : (h.trans E.collar).source = e ⁻¹' E.collar.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change univ ∩ e ⁻¹' E.collar.source = _
    exact univ_inter _
  have ht : (h.trans E.collar).target = E.collar.target := by
    rw [OpenPartialHomeomorph.trans_target]
    change E.collar.target ∩ E.collar.symm ⁻¹' univ = _
    rw [preimage_univ,inter_univ]
  refine { face := ⟨fun a => e.symm (E.face a),e.symm.contMDiff.continuous.comp E.face.continuous⟩
           embedding := e.symm.toHomeomorph.isClosedEmbedding.comp E.embedding
           range_eq := ?_
           smooth := e.symm.contMDiff.comp E.smooth
           collar := h.trans E.collar
           zero_target := fun a => ht.symm ▸ E.zero_target a
           zero_eq := fun a => congrArg e.symm (E.zero_eq a)
           face_iff := ?_
           forward_smooth := ?_
           inverse_smooth := ?_ }
  · ext x
    constructor
    · rintro ⟨a,rfl⟩
      change e (e.symm (E.face a)) ∈ F
      rw [e.apply_symm_apply]
      exact Eq.mp (congrArg (E.face a ∈ ·) E.range_eq) (mem_range_self a)
    · intro hx
      change e x ∈ F at hx
      rw [← E.range_eq] at hx
      obtain ⟨a,ha⟩ := hx
      exact ⟨a,(congrArg e.symm ha).trans (e.symm_apply_apply x)⟩
  · intro x hx
    have hm : x ∈ e ⁻¹' E.collar.source := hs ▸ hx
    exact E.face_iff _ hm
  · rw [hs]
    exact E.forward_smooth.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
  · rw [ht]
    exact e.symm.contMDiff.comp_contMDiffOn E.inverse_smooth

/-- Use the actual marked-face embedding to put the parameter charts on
the literal face. This preserves both specified collar coordinates. -/
def literalEndCollarR3 {F : Set X} (E : EndCollar L F)
    [IsManifold (𝓡∂ 4) ∞ L]
    (tan : ∀ a : L, Injective (mfderiv (𝓡∂ 4) triadModel E.face a)) :
    CollaredFace X F := by
  let e : F ≃ₜ L := (E.embedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr E.range_eq)).symm
  letI : ChartedSpace (EuclideanHalfSpace 4) F := chartedSpaceOfHomeomorph e
  letI : IsManifold (𝓡∂ 4) ∞ F := isManifoldOfHomeomorph (𝓡∂ 4) e
  let d : F ≃ₘ^∞⟮𝓡∂ 4,𝓡∂ 4⟯ L :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e (𝓡∂ 4) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e (𝓡∂ 4) ∞ }
  let p := (e.symm.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))).toOpenPartialHomeomorph
  have face_eq (a : F) : E.face (e a) = a.val :=
    congrArg Subtype.val (e.symm_apply_apply a)
  have incl_eq : (Subtype.val : F → X) = E.face ∘ d := by
    funext a
    exact (face_eq a).symm
  have hs : (E.collar.trans p).source = E.collar.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change E.collar.source ∩ E.collar ⁻¹' univ = _
    rw [preimage_univ,inter_univ]
  have ht : (E.collar.trans p).target = p.symm ⁻¹' E.collar.target := by
    rw [OpenPartialHomeomorph.trans_target]
    change univ ∩ p.symm ⁻¹' _ = _
    exact univ_inter _
  have hp : ContMDiff triadModel triadModel ∞ p :=
    d.symm.contMDiff.prodMap contMDiff_id
  have hpInv : ContMDiff triadModel triadModel ∞ p.symm :=
    d.contMDiff.prodMap contMDiff_id
  refine { charts := inferInstance
           manifold := inferInstance
           smooth := ?_
           tangent_injective := ?_
           collar := E.collar.trans p
           zero_in := ?_
           zero_eq := ?_
           face_iff := ?_
           forward_smooth := ?_
           inverse_smooth := ?_ }
  · rw [incl_eq]
    exact E.smooth.comp d.contMDiff
  · intro a
    rw [incl_eq,mfderiv_comp a (E.smooth.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))]
    exact (tan (d a)).comp (d.mfderivToContinuousLinearEquiv (by simp) a).injective
  · intro a
    rw [ht]
    exact E.zero_target (e a)
  · intro a
    change E.collar.symm (e a,collarZero) = a.val
    rw [E.zero_eq,face_eq]
  · intro x hx
    exact E.face_iff x (hs ▸ hx)
  · rw [hs]
    exact hp.comp_contMDiffOn E.forward_smooth
  · rw [ht]
    exact E.inverse_smooth.comp hpInv.contMDiffOn (fun _ hx => hx)

end Poincare4D.H2F.SidedCarrier
