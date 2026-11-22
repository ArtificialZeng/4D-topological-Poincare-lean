import R11FFramingModel

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap

section Rotation

variable {r n : ℝ} {a b : C(GaugeCircle r,Circle)} {hr : 0 < r}
    (E : AnnularCalibration hr a b)

private def unitMulDisk (u : Circle) (w : disk n) : disk n :=
  ⟨(u : ℂ) * w.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact mem_closedBall_zero_iff.mp w.property)⟩

private theorem continuous_unitMulDisk : Continuous (fun p : Circle × disk n => unitMulDisk p.1 p.2) :=
  ((continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : Circle × disk n → Circle))).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The collar extension calibrates every point of each compact normal
disk while preserving its radius and base point. -/
def AnnularCalibration.rotate : annulus r × disk n ≃ₜ annulus r × disk n where
  toFun p := (p.1,unitMulDisk (E.angle p.1) p.2)
  invFun p := (p.1,unitMulDisk (E.angle p.1)⁻¹ p.2)
  left_inv := by
    intro p
    refine Prod.ext rfl (Subtype.ext ?_)
    change (↑((E.angle p.1)⁻¹) : ℂ) * ((E.angle p.1 : ℂ) * p.2.val) = p.2.val
    rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel, Circle.coe_one,one_mul]
  right_inv := by
    intro p
    refine Prod.ext rfl (Subtype.ext ?_)
    change (E.angle p.1 : ℂ) * ((↑((E.angle p.1)⁻¹) : ℂ) * p.2.val) = p.2.val
    rw [← mul_assoc,← Circle.coe_mul,mul_inv_cancel, Circle.coe_one,one_mul]
  continuous_toFun := continuous_fst.prodMk (continuous_unitMulDisk.comp
    ((E.angle.continuous.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk (continuous_unitMulDisk.comp
    ((E.angle.continuous.comp continuous_fst).inv.prodMk continuous_snd))

theorem AnnularCalibration.rotate_seam (z : GaugeCircle r) (w : disk n) :
    ((E.rotate (seamOnAnnulus hr z,w)).2 : ℂ) = (a z : ℂ) * w.val := by
  change (E.angle (seamOnAnnulus hr z) : ℂ) * w.val = _
  rw [E.seam]

theorem AnnularCalibration.rotate_rim (z : GaugeCircle r) (w : disk n) :
    ((E.rotate (rimOnAnnulus hr z,w)).2 : ℂ) = (b z : ℂ) * w.val := by
  change (E.angle (rimOnAnnulus hr z) : ℂ) * w.val = _
  rw [E.rim]

end Rotation

section Tube

variable {S : Type} [TopologicalSpace S] {r n : ℝ} {ret : C(disk r × disk n,S)}
    {g : C(disk (2*r),S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)

/-- The actual normal chart must contain the whole prescribed compact
annulus times normal disk. This is separate from the winding condition. -/
def FullAnnularTube : Prop :=
  ∀ (z : annulus r) (w : disk n), (z.val,w.val) ∈ K.tube.source

def RelativePhaseRead.calibratedProduct (tubeRoom : FullAnnularTube K)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge) : C(annulus r × disk n,S) :=
  ⟨fun p => K.tube ((E.rotate p).1.val,(E.rotate p).2.val),
    K.tube.continuousOn.comp_continuous
      ((continuous_subtype_val.prodMap continuous_subtype_val).comp E.rotate.continuous)
      (fun p => tubeRoom (E.rotate p).1 (E.rotate p).2)⟩

theorem RelativePhaseRead.calibratedProduct_exact (tubeRoom : FullAnnularTube K)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge) (z : annulus r) (w : disk n) :
    K.calibratedProduct hr tubeRoom E (z,w) ∈ K.tube.target ∧
    K.tube.symm (K.calibratedProduct hr tubeRoom E (z,w)) = (z.val,(E.angle z : ℂ)*w.val) := by
  let p : annulus r × disk n := E.rotate (z,w)
  exact ⟨K.tube.map_source (tubeRoom p.1 p.2),K.tube.left_inv (tubeRoom p.1 p.2)⟩

theorem chartReadsCalibration_iff_exact_product {p q : S} (tubeRoom : FullAnnularTube K)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)
    (T : RelativeProductAtlas r n ret g D A p q) :
    ChartReadsCalibration K hr E T ↔ ∀ (z : annulus r) (w : disk n),
      T.adapted.chart (T.param (z.val,w.val)) = K.calibratedProduct hr tubeRoom E (z,w) := by
  constructor
  · intro h z w
    have ha := h z w
    have hc := K.calibratedProduct_exact hr tubeRoom E z w
    exact K.tube.symm.injOn ha.1 hc.1 (ha.2.trans hc.2.symm)
  · intro h z w
    dsimp only
    rw [h]
    exact K.calibratedProduct_exact hr tubeRoom E z w

theorem RelativePhaseRead.calibratedProduct_injective (tubeRoom : FullAnnularTube K)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge) :
    Function.Injective (K.calibratedProduct hr tubeRoom E) := by
  intro x y h
  apply E.rotate.injective
  let p := E.rotate x
  let q := E.rotate y
  have he := K.tube.injOn (tubeRoom p.1 p.2) (tubeRoom q.1 q.2) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem RelativePhaseRead.calibratedProduct_of_defect_zero [T2Space S] (tubeRoom : FullAnnularTube K)
    (defect_zero : K.defect hr = 0) :
    ∃ E : AnnularCalibration hr K.seamGauge K.outerGauge,
      IsClosedEmbedding (K.calibratedProduct hr tubeRoom E) := by
  obtain ⟨E⟩ := AnnularCalibration.nonempty_of_extension hr
    ((K.defect_zero_iff_extensions hr).mp defect_zero)
  have hclosed : IsClosed (annulus r) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  let : CompactSpace (annulus r) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : ℂ) (2*r)).of_isClosed_subset hclosed
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2))
  let : CompactSpace (disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 n)
  exact ⟨E,(K.calibratedProduct hr tubeRoom E).continuous.isClosedEmbedding
    (K.calibratedProduct_injective hr tubeRoom E)⟩

end Tube

theorem reference_annular_product_nonempty :
    ∃ M : FittedAmbientModel, ∃ K : RelativePhaseRead (1/2 : ℝ) (1/2 : ℝ)
      M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue modelD modelA,
      ∃ tubeRoom : FullAnnularTube K,
        ∃ E : AnnularCalibration (by norm_num) K.seamGauge K.outerGauge,
          IsClosedEmbedding (K.calibratedProduct (by norm_num) tubeRoom E) := by
  obtain ⟨M,⟨T⟩⟩ := referenceRelativeAtlas_nonempty
  let K := phaseReadOfAtlas T (by norm_num) (by norm_num)
  have hroom : FullAnnularTube K := by
    intro z w
    change (z.val,w.val) ∈ (T.param.trans T.adapted.chart).source
    rw [OpenPartialHomeomorph.trans_source]
    have hin : (z.val,w.val) ∈ disk (2*(1/2 : ℝ)) ×ˢ disk (1/2 : ℝ) :=
      ⟨(annulusInDisk z).property,w.property⟩
    exact ⟨T.domain hin,T.adapted.room (T.in_room hin)⟩
  obtain ⟨E,he⟩ := K.calibratedProduct_of_defect_zero (by norm_num) hroom
    (phaseReadOfAtlas_zero T (by norm_num) (by norm_num))
  exact ⟨M,K,hroom,E,he⟩

end Poincare4D.R11F
