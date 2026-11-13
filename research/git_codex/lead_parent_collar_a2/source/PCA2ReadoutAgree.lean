import PCA2ReadoutDef

/-! The exact overlap at the periodic seam: real lifts at 0 and 1 cannot agree. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ParentCollarLead
namespace PCA2
open GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology (loopCircle)

def coreParam (t : ℝ) : ℂ × ℂ := ((t : ℂ),0)

theorem coreParam_parent {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (t : ℝ) :
    coreParam t ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε := by
  have hd := ExplicitFiniteGeneratorTubes.radius_pos sign k
  simp only [coreParam, parentSide, SmoothStageLead.seamModel, mem_inter_iff,
    mem_setOf_eq, Complex.ofReal_im, abs_zero, norm_zero]
  exact ⟨⟨C.ε_pos,add_pos hd C.ε_pos,Or.inl le_rfl⟩,le_rfl⟩

def coreLoop {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (t : ℝ) :
    FiniteKinkPlumbing.Space sign :=
  CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k
    ((FiniteOuterCoordinates.circleCoordinate N).symm (t : loopCircle),
      ⟨0, mem_closedBall_zero_iff.mpr (by norm_num [normalRadius])⟩)

theorem continuous_coreLoop {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) :
    Continuous (coreLoop sign k N) := by
  apply (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign (fun _ => N) k).continuous.comp
  exact (((FiniteOuterCoordinates.circleCoordinate N).symm.continuous).comp
    (AddCircle.continuous_mk' (1 : ℝ))).prodMk continuous_const

theorem pieceMap_coreLoop {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (t : ℝ) :
    pieceMap C N (coreParam t) = coreLoop sign k N t := by
  have hζ : ‖(coreParam t).2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k := by
    simpa [coreParam] using (ExplicitFiniteGeneratorTubes.radius_pos sign k).le
  obtain ⟨a,ha,hζa,he⟩ := pieceMap_trace C N (coreParam t) (coreParam_parent C t) rfl hζ
  rw [he]
  congr 1
  apply Prod.ext
  · exact ha
  · apply Subtype.ext
    simpa [coreParam] using hζa

theorem coreLoop_one_eq_zero {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) :
    coreLoop sign k N 1 = coreLoop sign k N 0 := by
  simp only [coreLoop, AddCircle.coe_period, AddCircle.coe_zero]

/-- The point belongs to both window images, despite the lifted phases being 0 and 1. -/
theorem core_zero_in_two_window_images {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) :
    coreLoop sign k N 0 ∈ pieceMap C N ''
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow 0) ∧
    coreLoop sign k N 0 ∈ pieceMap C N ''
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow 1) := by
  constructor
  · exact ⟨coreParam 0,⟨coreParam_parent C 0, by norm_num [coreParam,SmoothStageLead.phaseWindow]⟩,
      pieceMap_coreLoop C N 0⟩
  · exact ⟨coreParam 1,⟨coreParam_parent C 1, by norm_num [coreParam,SmoothStageLead.phaseWindow]⟩,
      (pieceMap_coreLoop C N 1).trans (coreLoop_one_eq_zero sign k N)⟩

/-- Exact real local lifts at the two seam windows differ by one at their common point. -/
theorem seam_real_lifts_disagree {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (R₀ R₁ : FiniteKinkPlumbing.Space sign → ℂ × ℂ)
    (h₀ : (R₀ (coreLoop sign k N 0)).1.re = 0)
    (h₁ : (R₁ (coreLoop sign k N 1)).1.re = 1) :
    R₀ (coreLoop sign k N 0) ≠ R₁ (coreLoop sign k N 0) := by
  rw [coreLoop_one_eq_zero sign k N] at h₁
  intro he
  have hr := congrArg (fun q : ℂ × ℂ => q.1.re) he
  linarith only [h₀,h₁,hr]

end PCA2
end Poincare4D.ParentCollarLead
