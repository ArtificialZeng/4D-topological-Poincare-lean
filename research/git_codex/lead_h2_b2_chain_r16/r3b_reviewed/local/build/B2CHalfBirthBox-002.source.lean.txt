import B2CExteriorPi1R3b

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev Base := Euclidean4
abbrev cap : Opens Base := ⊤
abbrev HW := W cap
abbrev HX := Base × unitInterval

private local instance : IsManifold fiveModel ∞ HW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ HW
  infer_instance

def lift (x : HX) : HW := ⟨x,Or.inr (by simp [cap])⟩

theorem lift_val (x : HW) : lift x.val = x := Subtype.ext rfl

theorem lift_continuous : Continuous lift := continuous_id.subtype_mk _

theorem lift_smooth : ContMDiff nativeModel nativeModel ∞ lift := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen cap) _).mp
  exact contMDiff_id

theorem val_smooth : ContMDiff nativeModel nativeModel ∞ (Subtype.val : HW → HX) :=
  contMDiff_subtype_val (U := CappedBoundary.cappedOpen cap)

def baseHeight (x : HW) : ℝ := x.val.1 0

theorem baseHeight_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ baseHeight :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0).contDiff.contMDiff.comp contMDiff_fst).comp val_smooth

def read (x : HW) (i : Fin 3) : ℝ := x.val.1 i.succ

theorem read_continuous (i : Fin 3) : Continuous (fun x : HW => read x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ).comp
    (continuous_fst.comp continuous_subtype_val)

def writeBase (s : ℝ) (x : Base) : Base := WithLp.toLp 2 (Fin.cons s (fun i => x i.succ))

@[simp] theorem writeBase_zero (s : ℝ) (x : Base) : writeBase s x 0 = s := rfl

@[simp] theorem writeBase_succ (s : ℝ) (x : Base) (i : Fin 3) :
    writeBase s x i.succ = x i.succ := rfl

theorem writeBase_height (x : Base) : writeBase (x 0) x = x := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem writeBase_continuous : Continuous (fun v : ℝ × Base => writeBase v.1 v.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  exact Fin.cases continuous_fst (fun j =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j.succ).comp continuous_snd) i

def carrier : Set HW := {x | baseHeight x ∈ Icc 0 1 ∧ ∀ i : Fin 3, read x i ∈ Icc (-1) 1}

def lowerFace : Set HW := carrier ∩ baseHeight ⁻¹' {0}

def upperFace : Set HW := carrier ∩ baseHeight ⁻¹' {1}

theorem carrier_closed : IsClosed carrier := by
  have hR : IsClosed (⋂ i : Fin 3, (fun x => read x i) ⁻¹' Icc (-1) 1) :=
    isClosed_iInter (fun i => isClosed_Icc.preimage (read_continuous i))
  convert ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage baseHeight_smooth.continuous).inter hR using 1
  ext x
  simp only [carrier,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]

theorem carrier_compact : IsCompact carrier := by
  let Q := (Set.pi univ (fun _ : Fin 4 => Icc (-1 : ℝ) 1)) ×ˢ (univ : Set unitInterval)
  have hQ : IsCompact Q := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  let j (z : (Fin 4 → ℝ) × unitInterval) := lift (WithLp.toLp 2 z.1,z.2)
  have hj : Continuous j :=
    lift_continuous.comp (((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp continuous_fst).prodMk continuous_snd)
  apply (hQ.image hj).of_isClosed_subset carrier_closed
  intro x hx
  refine ⟨((fun i => x.val.1 i),x.val.2), ⟨?_,mem_univ _⟩,Subtype.ext rfl⟩
  intro i _
  refine Fin.cases ?_ (fun j => hx.2 j) i
  exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1.1,hx.1.2⟩

def triad : RelTriad cap where
  carrier := carrier
  lower := lowerFace
  upper := upperFace
  side := ∅
  edge := ∅
  boundary := lowerFace ∪ upperFace
  compact := carrier_compact
  lower_compact := carrier_compact.inter_right (isClosed_singleton.preimage baseHeight_smooth.continuous)
  upper_compact := carrier_compact.inter_right (isClosed_singleton.preimage baseHeight_smooth.continuous)
  side_compact := isCompact_empty
  lower_in := inter_subset_left
  upper_in := inter_subset_left
  side_in := empty_subset _
  boundary_eq := by simp
  edge_eq := by simp
  side_chart := {
    toFun := fun x => False.elim x.property
    invFun := fun x => False.elim x.1.property
    left_inv := fun x => False.elim x.property
    right_inv := fun x => False.elim x.1.property
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  side_lower := fun x => False.elim x.property
  side_upper := fun x => False.elim x.property

def ride (s : ℝ) (x : HW) : HW := lift (writeBase s x.val.1,x.val.2)

@[simp] theorem ride_height (s : ℝ) (x : HW) : baseHeight (ride s x) = s := rfl

@[simp] theorem ride_read (s : ℝ) (x : HW) (i : Fin 3) : read (ride s x) i = read x i := rfl

theorem ride_baseHeight (x : HW) : ride (baseHeight x) x = x := by
  unfold ride baseHeight
  rw [writeBase_height]
  exact lift_val x

theorem ride_continuous : Continuous (fun v : ℝ × HW => ride v.1 v.2) :=
  lift_continuous.comp ((writeBase_continuous.comp (continuous_fst.prodMk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

theorem ride_carrier {x : HW} (hx : x ∈ carrier) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ride s x ∈ carrier := ⟨hs,hx.2⟩

end Poincare4D.B2S.HalfBirth
