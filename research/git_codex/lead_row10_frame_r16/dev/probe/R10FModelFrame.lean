import RGCNonVacuity

/-! A test frame on the real raw stage, with a product ambient chart.
The model allows any legitimate positive cutoff. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower ThreadingContract
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)

private theorem stepTo_closedEmbedding (Q : LevelTree) (m : ℕ) :
    IsClosedEmbedding (Consumers.stepTo Q m) := by
  induction m with
  | zero => exact IsClosedEmbedding.id
  | succ m ih => exact (isClosedEmbedding_step Q m).comp ih

theorem rootOpenIn_embedding (Q : LevelTree) : IsEmbedding (rootOpenIn Q) := by
  let sigmaMap : FiniteKinkPlumbing.Space (Q.sign 0 (rootVertex Q)) → Frontier Q 0 :=
    fun x => ⟨rootVertex Q, x⟩
  have hc : Continuous sigmaMap :=
    continuous_sigmaMk (σ := fun v : Vertex Q 0 => FiniteKinkPlumbing.Space (Q.sign 0 v))
  have hSigma : IsClosedEmbedding sigmaMap := hc.isClosedEmbedding
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hFrame : IsClosedEmbedding (Consumers.rootAttaching Q 5) :=
    (stepTo_closedEmbedding Q 5).comp
      (((isClosedEmbedding_frontierInclusion Q 0).comp hSigma).comp
        (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _))
  exact hFrame.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion ball_subset_closedBall))

private def rootRadial {Q : LevelTree} {a : ℝ} (ha : 0 < a)
    (u : OpenCollar Q a) : OpenAttachingRegion Q :=
  let r := ‖u.val.1.val‖
  let R := outerRadius (rootKinks Q)
  (⟨((R / r : ℝ) : ℂ) * u.val.1.val, by
    have hr : 0 < r := ha.trans u.property
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos (outerRadius_pos _) hr), div_mul_cancel₀ _ hr.ne']⟩,
    u.val.2)

private theorem rootRadial_continuous {Q : LevelTree} {a : ℝ} (ha : 0 < a) :
    Continuous (rootRadial (Q := Q) ha) := by
  have hc : Continuous (fun u : OpenCollar Q a => u.val.1.val) := by fun_prop
  have hr : Continuous (fun u : OpenCollar Q a => outerRadius (rootKinks Q) / ‖u.val.1.val‖) :=
    continuous_const.div hc.norm (fun u => (ha.trans u.property).ne')
  exact ((Complex.continuous_ofReal.comp hr).mul hc).subtype_mk _ |>.prodMk (by fun_prop)

private def collarProduct {Q : LevelTree} {a : ℝ} (ha : 0 < a) :
    C(OpenCollar Q a, OpenAttachingRegion Q × ℝ) :=
  ⟨fun u => (rootRadial ha u, outerRadius (rootKinks Q) - ‖u.val.1.val‖),
    (rootRadial_continuous ha).prodMk (by fun_prop)⟩

private theorem collarProduct_embedding {Q : LevelTree} {a : ℝ} (ha : 0 < a) :
    IsEmbedding (collarProduct (Q := Q) ha) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let recover : OpenAttachingRegion Q × ℝ → ℂ × ℂ :=
    fun w => (↑((R - w.2) / R) * w.1.1.val, w.1.2.val)
  have hrec : Continuous recover := by
    dsimp [recover]
    fun_prop (disch := exact hR.ne')
  have hcomp : recover ∘ collarProduct ha =
      fun u : OpenCollar Q a => (u.val.1.val, u.val.2.val) := by
    funext u
    have hr : 0 < ‖u.val.1.val‖ := ha.trans u.property
    apply Prod.ext
    · change ↑((R - (R - ‖u.val.1.val‖)) / R) * (↑(R / ‖u.val.1.val‖) * u.val.1.val) = _
      rw [sub_sub_cancel, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_div_cancel₀ hR.ne', div_self hr.ne']
      simp
    · rfl
  apply IsEmbedding.of_comp (collarProduct ha).continuous hrec
  rw [hcomp]
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

/-- Product ambient model of a frame. It preserves the literal raw tower and
attaching coordinates. Away from the root the frame can lie outside the tower,
so frame agreement is a separate geometric premise. -/
def modelFrame (Q : LevelTree) (a : ℝ) (ha : 0 < a) (hlt : a < outerRadius (rootKinks Q)) :
    FramedTower (Stage Q 5 × ℝ) Q where
  tower := ⟨fun x => (x, 0), (continuous_id.prodMk continuous_const).isClosedEmbedding
    (fun _ _ h => congrArg Prod.fst h)⟩
  cut := a
  cut_pos := ha
  cut_lt := hlt
  frame := ⟨Prod.map (rootOpenIn Q) id ∘ collarProduct ha,
    ((rootOpenIn Q).continuous.prodMap continuous_id).comp (collarProduct ha).continuous⟩
  frame_embedding := ((rootOpenIn_embedding Q).prodMap IsEmbedding.id).comp (collarProduct_embedding ha)
  frame_root := by
    intro z u hu
    have hbase : u.val.1.val = z.1.val := congrArg (fun v : OpenHandle Q => v.1.val) hu
    have hnormal : u.val.2 = z.2 := congrArg (fun v : OpenHandle Q => v.2) hu
    have hr : ‖u.val.1.val‖ = outerRadius (rootKinks Q) :=
      hbase ▸ mem_sphere_zero_iff_norm.mp z.1.property
    have hproj : rootRadial ha u = z := by
      apply Prod.ext
      · apply Subtype.ext
        change ↑(outerRadius (rootKinks Q) / ‖u.val.1.val‖) * u.val.1.val = z.1.val
        rw [hr, div_self (outerRadius_pos _).ne']
        simpa using hbase
      · exact hnormal
    change (rootOpenIn Q (rootRadial ha u), outerRadius (rootKinks Q) - ‖u.val.1.val‖) =
      (rootOpenIn Q z, 0)
    rw [hproj, hr, sub_self]

theorem nonempty_modelFrame (Q : LevelTree) (a : ℝ)
    (ha : 0 < a) (hlt : a < outerRadius (rootKinks Q)) :
    Nonempty (FramedTower (Stage Q 5 × ℝ) Q) :=
  ⟨modelFrame Q a ha hlt⟩

end Poincare4D.R10F
