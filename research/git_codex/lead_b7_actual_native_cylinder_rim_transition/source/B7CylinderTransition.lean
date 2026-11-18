import B7CylinderCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (blockSrc expMap logMap)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open SSRimCharts (rimChart polar_reconstruct)

variable {Q : LevelTree}

def toRim (i : CarrierLabel Q) (k : RootPort Q) (τ θ : ℝ)
    (flow : CylinderCoords → Ambient) : CylinderCoords → E4 :=
  chartChange (rootCarrierChart i) (rimChart (collar Q k) τ θ) ∘ encode ∘ flow

def fromRim (i : CarrierLabel Q) (k : RootPort Q) (τ θ : ℝ)
    (read : Ambient → CylinderCoords) : E4 → CylinderCoords :=
  read ∘ decode ∘ chartChange (rimChart (collar Q k) τ θ) (rootCarrierChart i)

def carrierPoint (i : CarrierLabel Q) (q : blockSrc i) : Stage Q 3 :=
  stageBlockMap Q 3 0 (Nat.zero_le 3) (rootVertex Q) i q

theorem toRim_read (i : CarrierLabel Q) (k : RootPort Q) (τ θ : ℝ)
    (f : CylinderCoords → Ambient) (v : CylinderCoords) (hv : f v ∈ blockSrc i) :
    toRim i k τ θ f v = ((rimChart (collar Q k) τ θ) (carrierPoint i ⟨f v,hv⟩)).val := by
  unfold toRim carrierPoint
  simp only [comp_apply]
  rw [← carrier_chart_read i ⟨f v,hv⟩]
  exact chartChange_read (carrier_chart_source i ⟨f v,hv⟩)

theorem encode_decode {y : E4} (hy : 0 < y 0) : encode (decode y) = y := by
  rw [encode,decode,ContinuousLinearEquiv.apply_symm_apply]
  let e := InteriorHalfSpace.euclideanProduct
  change e.symm (Real.exp (Real.log (y 0)),
    (e (e.symm (Real.log (y 0),(e y).2))).2) = y
  rw [e.apply_symm_apply,Real.exp_log hy]
  exact e.symm_apply_apply y

/-- Two directions and full rank in their actual real coordinate domains. -/
structure LocalRead (f : CylinderCoords → E4) (g : E4 → CylinderCoords) (v : CylinderCoords) : Prop where
  forward : ContDiffAt ℝ ∞ f v
  inverse : ContDiffAt ℝ ∞ g (f v)
  left : g ∘ f =ᶠ[𝓝 v] id
  right : f ∘ g =ᶠ[𝓝 (f v)] id

theorem LocalRead.return_point {f : CylinderCoords → E4} {g : E4 → CylinderCoords}
    {v : CylinderCoords} (h : LocalRead f g v) : g (f v) = v := h.left.self_of_nhds

theorem LocalRead.forward_rank {f : CylinderCoords → E4} {g : E4 → CylinderCoords}
    {v : CylinderCoords} (h : LocalRead f g v) : Injective (fderiv ℝ f v) :=
  injective_fderiv_of_eventual_left_inverse h.forward h.inverse h.left

theorem LocalRead.inverse_rank {f : CylinderCoords → E4} {g : E4 → CylinderCoords}
    {v : CylinderCoords} (h : LocalRead f g v) : Injective (fderiv ℝ g (f v)) :=
  injective_fderiv_of_eventual_left_inverse h.inverse (h.return_point.symm ▸ h.forward) h.right

theorem transition_on_carrier (i : CarrierLabel Q) (k : RootPort Q) (τ θ : ℝ)
    (f : CylinderCoords → Ambient) (g : Ambient → CylinderCoords) (v : CylinderCoords)
    (hv : f v ∈ blockSrc i) (hr : carrierPoint i ⟨f v,hv⟩ ∈ (rimChart (collar Q k) τ θ).source)
    (hs : ContDiffAt ℝ ∞ f v) (ht : ContDiffAt ℝ ∞ g (f v))
    (hl : g ∘ f =ᶠ[𝓝 v] id) (hh : f ∘ g =ᶠ[𝓝 (f v)] id) :
    LocalRead (toRim i k τ θ f) (fromRim i k τ θ g) v := by
  let e := rootCarrierChart i
  let a := rimChart (collar Q k) τ θ
  let x := carrierPoint i ⟨f v,hv⟩
  have he : x ∈ e.source := carrier_chart_source i ⟨f v,hv⟩
  have her : (e x).val = encode (f v) := carrier_chart_read i ⟨f v,hv⟩
  have hp : 0 < (e x).val 0 := her.symm ▸ encode_pos (f v)
  have hq : 0 < (a x).val 0 := rim_pos_of_carrier he hr
  have hfa : toRim i k τ θ f v = (a x).val := toRim_read i k τ θ f v hv
  have hcompat : Compat e a := carrier_rim_compat i k τ θ
  have hf : ContDiffAt ℝ ∞ (encode ∘ f) v := encode_contDiff.contDiffAt.comp v hs
  have h1 : ContDiffAt ℝ ∞ (chartChange e a) (encode (f v)) :=
    her ▸ chartChange_smoothAt hcompat he hr hp
  have h2 := chartChange_smoothAt hcompat.symm hr he hq
  have h2read : chartChange a e (a x).val = encode (f v) := (chartChange_read hr).trans her
  have h3 : ContDiffAt ℝ ∞ (decode ∘ chartChange a e) (a x).val :=
    (decode_contDiffAt (h2read.symm ▸ encode_pos (f v))).comp _ h2
  have h3read : (decode ∘ chartChange a e) (a x).val = f v := by
    rw [comp_apply,h2read,decode_encode]
  refine ⟨h1.comp v hf,?_,?_,?_⟩
  · rw [hfa]
    exact (h3read.symm ▸ ht).comp _ h3
  · have hi : chartChange a e ∘ chartChange e a =ᶠ[𝓝 (encode (f v))] id :=
      her ▸ chartChange_eventual_inverse he hr hp
    filter_upwards [hi.comp_tendsto hf.continuousAt,hl] with u hu hu'
    change chartChange a e (chartChange e a (encode (f u))) = encode (f u) at hu
    change g (decode (chartChange a e (chartChange e a (encode (f u))))) = u
    rw [hu,decode_encode]
    exact hu'
  · have hi := chartChange_eventual_inverse hr he hq
    have hb : ∀ᶠ y in 𝓝 (a x).val, 0 < (chartChange a e y) 0 :=
      (continuousAt_const.eventually_lt
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).continuousAt).comp h2.continuousAt)
        (h2read.symm ▸ encode_pos (f v)))
    have j : Tendsto (decode ∘ chartChange a e) (𝓝 (a x).val) (𝓝 (f v)) :=
      h3read ▸ h3.continuousAt
    rw [hfa]
    filter_upwards [hi,hb,hh.comp_tendsto j] with y hy hy' hy''
    change f (g (decode (chartChange a e y))) = decode (chartChange a e y) at hy''
    change chartChange e a (encode (f (g (decode (chartChange a e y))))) = y
    rw [hy'',encode_decode hy']
    exact hy

theorem outsideForward_inverse (θ : ℝ) (q : Ambient) :
    outsideForward (outsideInverse θ q) = q := by
  refine Prod.ext rfl ?_
  change SSRimCharts.polar (‖q.2‖ / N * N) (argNear θ q.2) = q.2
  rw [div_mul_cancel₀ _ N_pos.ne',polar_reconstruct]

theorem outside_transition (k : RootPort Q) (τ θ α₀ : ℝ) (v : CylinderCoords)
    (ha : v ∈ angleRoom α₀) (hv : outsideForward v ∈ blockSrc (none : CarrierLabel Q))
    (hr : carrierPoint (none : CarrierLabel Q) ⟨outsideForward v,hv⟩ ∈
      (rimChart (collar Q k) τ θ).source) :
    LocalRead (toRim none k τ θ outsideForward) (fromRim none k τ θ (outsideInverse α₀)) v := by
  apply transition_on_carrier none k τ θ outsideForward (outsideInverse α₀) v hv hr
    outsideForward_smooth.contDiffAt
    (outsideInverse_smoothAt (positive_polar_slit (mul_pos ha.2 N_pos) ha.1))
  · filter_upwards [(angleRoom_open α₀).mem_nhds ha] with u hu
    exact outsideInverse_forward hu
  · exact Eventually.of_forall (outsideForward_inverse α₀)

end Poincare4D.B7CylinderRim
