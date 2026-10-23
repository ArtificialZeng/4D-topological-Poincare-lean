import StagePositiveBlockCoverTarget
import StagePositiveSuccessor
import MultiportAnnular

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveBlockCoverProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageMappingCylinder

example {m : ℕ} (sign : Fin m → Bool) : CompactSpace (FiniteKinkPlumbing.Space sign) := inferInstance

section Block
variable {m : ℕ} (sign : Fin m → Bool)

theorem norm_torusCoordinates_snd (c : ℕ) (r : ℝ) (hr : 0 < r) (a : FiniteKinkPorts.OuterTorus c) :
    ‖((FiniteOuterCoordinates.torusCoordinates c r hr a).2 : Plane)‖ = (r / normalRadius) * ‖(a.2 : Plane)‖ := by
  change ‖(r / normalRadius) • (a.2 : Plane)‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (by norm_num))]

/-- **Open-port identification, every parameter kept**: the explicit attaching map's open-trace image is exactly the
union of the explicit tubes' open normal interiors. -/
theorem parentMark_open_iff (count : Fin m → ℕ) (p : FiniteKinkPlumbing.Space sign) :
    p ∈ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) ''
        ActualCorrectedAttachmentBoundary.traceInterior count ↔
      ∃ (k : Fin m) (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k),
        ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k ∧ ExplicitFiniteGeneratorTubes.tube sign k q = p := by
  have hN : (0:ℝ) < normalRadius := by norm_num
  constructor
  · rintro ⟨⟨k,a⟩,ha,rfl⟩
    refine ⟨k,FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) a,?_,rfl⟩
    rw [norm_torusCoordinates_snd]
    have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
    have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
    calc ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * ‖(a.2 : Plane)‖
        < ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * normalRadius :=
          mul_lt_mul_of_pos_left ha' (div_pos hr hN)
      _ = ExplicitFiniteGeneratorTubes.radius sign k := div_mul_cancel₀ _ hN.ne'
  · rintro ⟨k,q,hq,rfl⟩
    let e := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    refine ⟨⟨k,e.symm q⟩,?_,?_⟩
    · have hn := norm_torusCoordinates_snd (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (e.symm q)
      rw [e.apply_symm_apply] at hn
      have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
      change ‖((e.symm q).2 : Plane)‖ < normalRadius
      by_contra hge
      push_neg at hge
      have : ExplicitFiniteGeneratorTubes.radius sign k ≤ ‖(q.2 : Plane)‖ := by
        rw [hn]
        calc ExplicitFiniteGeneratorTubes.radius sign k
            = ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * normalRadius := (div_mul_cancel₀ _ hN.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hge (div_pos hr hN).le
      linarith
    · change ExplicitFiniteGeneratorTubes.tube sign k (e (e.symm q)) = _
      rw [e.apply_symm_apply]

/-- Membership in the literal original `cut`, as a set of block points. -/
theorem mem_cut_iff (p : FiniteKinkPlumbing.Space sign) :
    p ∈ Subtype.val '' ActualMultiportAnnularNext.cut sign ↔
      p ∈ ActualReembeddingContract.positiveBoundary sign ∧
        ∀ (k : Fin m) (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k),
          ‖(q.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k → ExplicitFiniteGeneratorTubes.tube sign k q ≠ p := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨b.property,fun k q hq he => hb (mem_iUnion.mpr ⟨k,q,hq,Subtype.ext he⟩)⟩
  · rintro ⟨hp,hno⟩
    refine ⟨⟨p,hp⟩,fun hin => ?_,rfl⟩
    obtain ⟨k,q,hq,he⟩ := mem_iUnion.mp hin
    exact hno k q hq (congrArg Subtype.val he)

end Block

end Poincare4D.ActualStagePositiveBlockCoverProof
