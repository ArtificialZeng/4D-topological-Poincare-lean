import B7CylinderCarrier

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open SSRimCharts (rimChart)

section Chart

variable {X : Type} [TopologicalSpace X]

def chartChange (e f : OpenPartialHomeomorph X H4) (y : E4) : E4 :=
  (f (e.symm ((𝓡∂ 4).symm y))).val

theorem chartChange_read {e f : OpenPartialHomeomorph X H4} {x : X} (hx : x ∈ e.source) :
    chartChange e f (e x).val = (f x).val := by
  unfold chartChange
  rw [show (e x).val = (𝓡∂ 4) (e x) from rfl,(𝓡∂ 4).left_inv,e.left_inv hx]

private theorem change_domain_mem {e f : OpenPartialHomeomorph X H4} {x : X}
    (he : x ∈ e.source) (hf : x ∈ f.source) :
    e x ∈ (e.symm ≫ₕ f).source := by
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  exact ⟨e.map_source he,by rw [mem_preimage,e.left_inv he]; exact hf⟩

theorem chartChange_smoothAt {e f : OpenPartialHomeomorph X H4} (h : Compat e f)
    {x : X} (he : x ∈ e.source) (hf : x ∈ f.source) (hp : 0 < (e x).val 0) :
    ContDiffAt ℝ ∞ (chartChange e f) (e x).val := by
  have hh : e.symm ≫ₕ f ∈ contDiffGroupoid ∞ (𝓡∂ 4) := h
  have hr := (mem_groupoid_of_pregroupoid.mp hh).1
  have ho : IsOpen ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source) :=
    (e.symm ≫ₕ f).open_source.preimage (𝓡∂ 4).continuous_symm
  have hpre : (e x).val ∈ (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source := by
    change (𝓡∂ 4).symm ((𝓡∂ 4) (e x)) ∈ (e.symm ≫ₕ f).source
    rw [(𝓡∂ 4).left_inv]
    exact change_domain_mem he hf
  have hin : (e x).val ∈ interior (range (⇑(𝓡∂ 4) : H4 → E4)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hp
  exact hr.contDiffAt (inter_mem (ho.mem_nhds hpre) (mem_interior_iff_mem_nhds.mp hin))

theorem chartChange_eventual_inverse {e f : OpenPartialHomeomorph X H4} {x : X}
    (he : x ∈ e.source) (hf : x ∈ f.source) (hp : 0 < (e x).val 0) :
    chartChange f e ∘ chartChange e f =ᶠ[𝓝 (e x).val] id := by
  have ho : IsOpen ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source) :=
    (e.symm ≫ₕ f).open_source.preimage (𝓡∂ 4).continuous_symm
  have hpre : (e x).val ∈ (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source := by
    change (𝓡∂ 4).symm ((𝓡∂ 4) (e x)) ∈ (e.symm ≫ₕ f).source
    rw [(𝓡∂ 4).left_inv]
    exact change_domain_mem he hf
  have hin : (e x).val ∈ interior (range (⇑(𝓡∂ 4) : H4 → E4)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hp
  filter_upwards [ho.mem_nhds hpre,mem_interior_iff_mem_nhds.mp hin] with y hy hr
  let v := (𝓡∂ 4).symm y
  have hv : v ∈ (e.symm ≫ₕ f).source := hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hv
  change chartChange f e (f (e.symm v)).val = y
  rw [chartChange_read hv.2,e.right_inv hv.1]
  exact (𝓡∂ 4).right_inv hr

theorem chartChange_rank {e f : OpenPartialHomeomorph X H4} (h : Compat e f)
    {x : X} (he : x ∈ e.source) (hf : x ∈ f.source) (hp : 0 < (e x).val 0)
    (hq : 0 < (f x).val 0) :
    Injective (fderiv ℝ (chartChange e f) (e x).val) := by
  apply injective_fderiv_of_eventual_left_inverse (chartChange_smoothAt h he hf hp)
  · rw [chartChange_read he]
    exact chartChange_smoothAt h.symm hf he hq
  · exact chartChange_eventual_inverse he hf hp

end Chart

variable {Q : LevelTree}

def rootCarrierChart (i : CarrierLabel Q) : OpenPartialHomeomorph (Stage Q 3) H4 :=
  canonChart Q 3 0 (Nat.zero_le 3) (rootVertex Q) i

theorem rootCarrier_mem_atlas (i : CarrierLabel Q) :
    rootCarrierChart i ∈ (overlapAtlas Q).charts.atlas :=
  smoothStageOf_atlas (B7Theorem42Actual.certifiedCollars Q).base
    (fun s => SSRimRounding.roundedSeam ((B7Theorem42Actual.certifiedCollars Q).seam s))
    (Sum.inl ⟨⟨0,by omega⟩,rootVertex Q,i⟩)

theorem carrier_rim_compat (i : CarrierLabel Q) (k : RootPort Q) (τ θ : ℝ) :
    Compat (rootCarrierChart i) (rimChart (collar Q k) τ θ) := by
  let := (overlapAtlas Q).charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q 3) := (overlapAtlas Q).manifold
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).compatible (rootCarrier_mem_atlas i) (rim_mem_overlapAtlas k τ θ)

def encode (q : Ambient) : E4 := expMap (ambientEquiv q)

def decode (y : E4) : Ambient := ambientEquiv.symm (logMap y)

theorem encode_contDiff : ContDiff ℝ ∞ encode := contDiff_expMap.comp ambientEquiv.contDiff

theorem decode_contDiffAt {y : E4} (hy : 0 < y 0) : ContDiffAt ℝ ∞ decode y := by
  exact ambientEquiv.symm.contDiff.contDiffAt.comp y
    (contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).mem_nhds hy))

theorem decode_encode (q : Ambient) : decode (encode q) = q := by
  rw [decode,encode,AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]

theorem encode_pos (q : Ambient) : 0 < (encode q) 0 := InteriorHalfSpace.modelEmbedding_normal_pos _

theorem encode_rank (q : Ambient) : Injective (fderiv ℝ encode q) :=
  injective_fderiv_of_eventual_left_inverse encode_contDiff.contDiffAt
    (decode_contDiffAt (encode_pos q)) (Eventually.of_forall decode_encode)

theorem carrier_chart_read (i : CarrierLabel Q) (q : ThreeStageSmoothAtlas.blockSrc i) :
    ((rootCarrierChart i) (stageBlockMap Q 3 0 (Nat.zero_le 3) (rootVertex Q) i q)).val = encode q.val := by
  rw [rootCarrierChart,canonChart_apply,ThreeStageSmoothAtlas.modelChart_val]
  rfl

theorem carrier_chart_source (i : CarrierLabel Q) (q : ThreeStageSmoothAtlas.blockSrc i) :
    stageBlockMap Q 3 0 (Nat.zero_le 3) (rootVertex Q) i q ∈ (rootCarrierChart i).source := by
  rw [rootCarrierChart,canonChart_source]
  exact ⟨q,rfl⟩

theorem rim_pos_of_carrier {i : CarrierLabel Q} {k : RootPort Q} {τ θ : ℝ}
    {x : Stage Q 3} (hx : x ∈ (rootCarrierChart i).source)
    (hr : x ∈ (rimChart (collar Q k) τ θ).source) :
    0 < ((rimChart (collar Q k) τ θ) x).val 0 := by
  have h := ((rimChart (collar Q k) τ θ) x).property
  refine lt_of_le_of_ne h (fun hz => ?_)
  have hb := (SSRimRounding.rim_reads (collar Q k) τ θ x hr).mpr hz.symm
  exact interiorImage_not_physicalBoundary Q 3 0 (Nat.zero_le 3) (rootVertex Q)
    (canonChart_source_subset Q 3 0 (Nat.zero_le 3) (rootVertex Q) i hx) hb

/-- Both atlases admit the same literal canonical interior parametrization.
This is a comparison on the named positive-height carrier. -/
def HasCarrierParam (A : PlacementContractR3.SmoothStage Q 3) (i : CarrierLabel Q) : Prop :=
  letI := A.charts
  ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage Q 3) ∞,
    φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ q (hq : q ∈ ThreeStageSmoothAtlas.blockSrc i),
        φ q = stageBlockMap Q 3 0 (Nat.zero_le 3) (rootVertex Q) i ⟨q,hq⟩

theorem same_carrier_parametrization (G : GeometricTower Q 3) (i : CarrierLabel Q) :
    HasCarrierParam G.smoothStage i ∧ HasCarrierParam (overlapAtlas Q) i :=
  ⟨G.smoothStage.block_charts 0 (Nat.zero_le 3) (rootVertex Q) i,
    (overlapAtlas Q).block_charts 0 (Nat.zero_le 3) (rootVertex Q) i⟩

end Poincare4D.B7CylinderRim
