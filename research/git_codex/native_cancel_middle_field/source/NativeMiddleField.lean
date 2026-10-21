import NativeCancelModel
import NativeTransverseField
import NativeCancelMiddleTube

/-! Actual middle perturbation on the original native capped cylinder.
The coefficients are the reference cut/plateau formulas. All geometric data
below are raw levels, widths and the actual regular-flow domain; no smooth
extension or successful support certificate is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelModel
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Raw numerical and actual regular-domain data. No output field property. -/
structure Parameters {q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D) (hq : q∈crit) where
  ν : ℝ
  η : ℝ
  δ : ℝ
  δ' : ℝ
  c₁ : ℝ
  c₂ : ℝ
  σ : ℝ
  lam : ℝ
  hν : 0<ν
  hη : 0<η
  hδ : 0<δ
  hδδ' : 2*δ<δ'
  hc : c₁<c₂
  hc₂ : c₂=g q-ν
  hc₂ab : c₂∈Ioo a b
  hreg : g ⁻¹' Ioo (c₁-η) (c₂+η) ⊆ F.regularFlowDomain c₂
  hkq : (D.chart q hq).k=1
  hσ : σ=1 ∨ σ=-1
  hwidth : 2*δ'^2+2*ν<D.rm q hq^2

variable {q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D} {hq : q∈crit}

namespace Parameters
variable (c : Parameters D F hq)

def lo₁ : ℝ := c.c₁-c.η/4
def lo₂ : ℝ := c.c₁+c.η/4
def hi₁ : ℝ := c.c₂-c.η/4
def hi₂ : ℝ := c.c₂+c.η/4
def ζ (x : CappedCylinder (U:Set P)) := nativeTransverseZeta F hq c.c₂ x
def β (x : CappedCylinder (U:Set P)) : ℝ := cut (c.δ^2) ((2*c.δ)^2) (‖c.ζ x‖^2)
def β' (x : CappedCylinder (U:Set P)) : ℝ := cut ((2*c.δ)^2) (c.δ'^2) (‖c.ζ x‖^2)
def ψ (x : CappedCylinder (U:Set P)) : ℝ := plateau c.lo₁ c.lo₂ c.hi₁ c.hi₂ (g x)
def ψ' (x : CappedCylinder (U:Set P)) : ℝ :=
  plateau (c.c₁-c.η/2) c.lo₁ c.hi₂ (c.c₂+c.η/2) (g x)
def tube : Set (CappedCylinder (U:Set P)) :=
  nativeTransverseTube F hq (c.c₁-c.η) (c.c₂+c.η) c.c₂
def orientedTube : Set (CappedCylinder (U:Set P)) :=
  c.tube ∩ {x | 0<c.σ*CancelModel.uq (D.chart q hq).hk c.hkq
    (nativeTransverseCoordinates F hq c.c₂ x)}
def middle (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x :=
  (2*(c.β x*c.ψ x)) • (-D.V x) +
    (2*(c.lam*(c.β' x*c.ψ' x))) • nativeTransverseField F hq c.c₂ c.ν x
def localizedMiddle (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x :=
  (Set.indicator c.orientedTube (fun x => (c.middle x : Fin 5→ℝ)) x : Fin 5→ℝ)

theorem δ'_pos : 0<c.δ' := by linarith [c.hδ,c.hδδ']
theorem δ_sq_lt_two : c.δ^2<(2*c.δ)^2 := by nlinarith [c.hδ]
theorem two_sq_lt_δ' : (2*c.δ)^2<c.δ'^2 := by nlinarith [c.hδ,c.hδδ']
theorem lo₁_lt_lo₂ : c.lo₁<c.lo₂ := by unfold lo₁ lo₂; linarith [c.hη]
theorem hi₁_lt_hi₂ : c.hi₁<c.hi₂ := by unfold hi₁ hi₂; linarith [c.hη]
theorem outer_lo_lt : c.c₁-c.η/2<c.lo₁ := by unfold lo₁; linarith [c.hη]
theorem outer_hi_lt : c.hi₂<c.c₂+c.η/2 := by unfold hi₂; linarith [c.hη]

theorem β_nonneg (x : CappedCylinder (U:Set P)) : 0≤c.β x := cut_nonneg _ _ _
theorem β_le_one (x : CappedCylinder (U:Set P)) : c.β x≤1 := cut_le_one _ _ _
theorem β'_nonneg (x : CappedCylinder (U:Set P)) : 0≤c.β' x := cut_nonneg _ _ _
theorem β'_le_one (x : CappedCylinder (U:Set P)) : c.β' x≤1 := cut_le_one _ _ _
theorem ψ_nonneg (x : CappedCylinder (U:Set P)) : 0≤c.ψ x := plateau_nonneg _ _ _ _ _
theorem ψ_le_one (x : CappedCylinder (U:Set P)) : c.ψ x≤1 := plateau_le_one _ _ _ _ _
theorem ψ'_nonneg (x : CappedCylinder (U:Set P)) : 0≤c.ψ' x := plateau_nonneg _ _ _ _ _
theorem ψ'_le_one (x : CappedCylinder (U:Set P)) : c.ψ' x≤1 := plateau_le_one _ _ _ _ _

theorem norm_ζ_lt_of_β_ne_zero {x : CappedCylinder (U:Set P)} (h : c.β x≠0) :
    ‖c.ζ x‖<2*c.δ := by
  have hsq := lt_of_cut_ne_zero c.δ_sq_lt_two h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith [c.hδ]) two_ne_zero).1 hsq

theorem norm_ζ_lt_of_β'_ne_zero {x : CappedCylinder (U:Set P)} (h : c.β' x≠0) :
    ‖c.ζ x‖<c.δ' := by
  have hsq := lt_of_cut_ne_zero c.two_sq_lt_δ' h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) c.δ'_pos.le two_ne_zero).1 hsq

theorem β'_eq_one_of_β_ne_zero {x : CappedCylinder (U:Set P)} (h : c.β x≠0) : c.β' x=1 :=
  cut_eq_one c.two_sq_lt_δ'
    (pow_le_pow_left₀ (norm_nonneg _) (c.norm_ζ_lt_of_β_ne_zero h).le 2)

theorem g_mem_of_ψ_ne_zero {x : CappedCylinder (U:Set P)} (h : c.ψ x≠0) :
    c.lo₁<g x ∧ g x<c.hi₂ := plateau_lt_of_ne_zero c.lo₁_lt_lo₂ c.hi₁_lt_hi₂ h

theorem g_mem_of_ψ'_ne_zero {x : CappedCylinder (U:Set P)} (h : c.ψ' x≠0) :
    c.c₁-c.η/2<g x ∧ g x<c.c₂+c.η/2 :=
  plateau_lt_of_ne_zero c.outer_lo_lt c.outer_hi_lt h

theorem ψ'_eq_one_of_ψ_ne_zero {x : CappedCylinder (U:Set P)} (h : c.ψ x≠0) : c.ψ' x=1 := by
  obtain ⟨h1,h2⟩ := c.g_mem_of_ψ_ne_zero h
  exact plateau_eq_one c.outer_lo_lt c.outer_hi_lt h1.le h2.le

theorem middle_eq_zero_of {x : CappedCylinder (U:Set P)} (h : c.β' x*c.ψ' x=0) :
    c.middle x=0 := by
  have hsmall : c.β x*c.ψ x=0 := by
    by_contra hn
    rcases mul_ne_zero_iff.1 hn with ⟨h1,h2⟩
    rw [c.β'_eq_one_of_β_ne_zero h1,c.ψ'_eq_one_of_ψ_ne_zero h2,one_mul] at h
    exact one_ne_zero h
  simp [middle,hsmall,h]

theorem localizedMiddle_of_mem {x : CappedCylinder (U:Set P)} (h : x∈c.orientedTube) :
    c.localizedMiddle x=c.middle x := Set.indicator_of_mem h _
theorem localizedMiddle_of_notMem {x : CappedCylinder (U:Set P)} (h : x∉c.orientedTube) :
    c.localizedMiddle x=0 := Set.indicator_of_notMem h _

theorem isOpen_tube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : IsOpen c.tube :=
  TransverseField.isOpen_tube F hq hg _ _ _

theorem isOpen_orientedTube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : IsOpen c.orientedTube := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hw := (TransverseField.contMDiffOn_w F hq hg (c.c₁-c.η) (c.c₂+c.η) c.c₂).contMDiffAt
    (c.isOpen_tube hg |>.mem_nhds hx.1)
  have hs : ContinuousAt (fun z => c.σ*CancelModel.uq (D.chart q hq).hk c.hkq
      (nativeTransverseCoordinates F hq c.c₂ z)) x :=
    (contMDiffAt_const.mul ((CancelModel.contDiff_uq _ _).comp_contMDiffAt hw)).continuousAt
  have hpos := hs.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2)
  exact Filter.inter_mem (c.isOpen_tube hg |>.mem_nhds hx.1) hpos

theorem contMDiff_ψ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ c.ψ :=
  (contDiff_plateau _ _ _ _).comp_contMDiff hg

theorem contMDiff_ψ' (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ c.ψ' :=
  (contDiff_plateau _ _ _ _).comp_contMDiff hg

theorem contMDiffAt_β (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : x∈c.tube) :
    ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ c.β x := by
  have hz := (TransverseField.contMDiffOn_ζ F hq hg (c.c₁-c.η) (c.c₂+c.η) c.c₂).contMDiffAt
    (c.isOpen_tube hg |>.mem_nhds hx)
  exact (contDiff_cut _ _).comp_contMDiffAt ((contDiff_norm_sq ℝ).comp_contMDiffAt hz)

theorem contMDiffAt_β' (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : x∈c.tube) :
    ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ c.β' x := by
  have hz := (TransverseField.contMDiffOn_ζ F hq hg (c.c₁-c.η) (c.c₂+c.η) c.c₂).contMDiffAt
    (c.isOpen_tube hg |>.mem_nhds hx)
  exact (contDiff_cut _ _).comp_contMDiffAt ((contDiff_norm_sq ℝ).comp_contMDiffAt hz)

theorem contMDiffAt_middle (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : x∈c.tube) :
    ContMDiffAt fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun z => (⟨z,c.middle z⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) x := by
  have hV := (D.smooth x).neg_section
  have hZ := (TransverseField.contMDiffOn_Z F hq hg c.hν).contMDiffAt
    (c.isOpen_tube hg |>.mem_nhds hx)
  have h1 : ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ (fun z => 2*(c.β z*c.ψ z)) x :=
    contMDiffAt_const.mul ((c.contMDiffAt_β hg hx).mul (c.contMDiff_ψ hg x))
  have h2 : ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ (fun z => 2*(c.lam*(c.β' z*c.ψ' z))) x :=
    contMDiffAt_const.mul (contMDiffAt_const.mul
      ((c.contMDiffAt_β' hg hx).mul (c.contMDiff_ψ' hg x)))
  exact (h1.smul_section hV).add_section (h2.smul_section hZ)

/-- The actual closed flow carrier; compactness will follow from a compact
height slab of the original height function, rather than being assumed. -/
def carrier : Set (CappedCylinder (U:Set P)) :=
  CancelMiddleTube.closedFlowTube F hq c.hkq (c.c₁-c.η/2) (c.c₂+c.η/2) c.c₂ c.δ' c.ν c.σ

theorem carrier_subset_orientedTube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    c.carrier⊆c.orientedTube :=
  CancelMiddleTube.closedFlowTube_subset_orientedTube F hq hg c.hkq c.hν c.hc₂ c.hσ
    (by linarith [c.hη]) (by linarith [c.hη]) c.hwidth c.hreg

theorem localizedMiddle_eq_zero_of_notMem_carrier
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {x : CappedCylinder (U:Set P)} (hx : x∉c.carrier) :
    c.localizedMiddle x=0 := by
  by_cases hxT : x∈c.orientedTube
  · rw [c.localizedMiddle_of_mem hxT]
    apply c.middle_eq_zero_of
    by_contra hn
    rcases mul_ne_zero_iff.1 hn with ⟨h1,h2⟩
    apply hx
    have hf := c.g_mem_of_ψ'_ne_zero h2
    have hz := c.norm_ζ_lt_of_β'_ne_zero h1
    refine ⟨⟨hf.1.le,hf.2.le⟩,nativeTransverseCoordinates F hq c.c₂ x,⟨?_,hxT.2.le⟩,?_⟩
    · have hs := TransverseField.normSq_negPart_w F hq hg c.hc₂ c.hreg c.hc₂ab hxT.1
      change morseNorm 5 (nativeTransverseCoordinates F hq c.c₂ x)^2≤2*c.δ'^2+2*c.ν
      rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk,hs]
      change ‖c.ζ x‖^2+2*c.ν+‖c.ζ x‖^2≤2*c.δ'^2+2*c.ν
      nlinarith [pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero]
    · exact (TransverseField.tube_w_spec F hq hxT.1).2
  · exact c.localizedMiddle_of_notMem hxT

theorem support_localizedMiddle_subset (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    Function.support c.localizedMiddle⊆c.carrier := by
  intro x hx
  by_contra hn
  exact hx (c.localizedMiddle_eq_zero_of_notMem_carrier hg hn)

section Pasting
variable [T2Space P]

theorem isClosed_carrier (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : IsClosed c.carrier :=
  CancelMiddleTube.isClosed_closedFlowTube F hq hg c.hkq c.hwidth

/-- Actual globally smooth extension by zero across the tube frontier. -/
theorem contMDiff_localizedMiddle (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,c.localizedMiddle x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) := by
  intro x
  by_cases hx : x∈c.orientedTube
  · refine (c.contMDiffAt_middle hg hx.1).congr_of_eventuallyEq ?_
    filter_upwards [c.isOpen_orientedTube hg |>.mem_nhds hx] with z hz
    show (⟨z,c.localizedMiddle z⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))=⟨z,c.middle z⟩
    rw [c.localizedMiddle_of_mem hz]
  · have hn : x∉c.carrier := fun hc => hx (c.carrier_subset_orientedTube hg hc)
    refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace fiveModel : CappedCylinder (U:Set P) → Type _)
      (IB:=fiveModel) (n:=∞)).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(c.isClosed_carrier hg).isOpen_compl.mem_nhds hn] with z hz
    change (⟨z,c.localizedMiddle z⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))=⟨z,0⟩
    rw [c.localizedMiddle_eq_zero_of_notMem_carrier hg hz]

theorem isCompact_carrier (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hslab : IsCompact (g ⁻¹' Icc (c.c₁-c.η/2) (c.c₂+c.η/2))) : IsCompact c.carrier :=
  CancelMiddleTube.isCompact_closedFlowTube F hq hg c.hkq hslab le_rfl le_rfl c.hwidth

theorem tsupport_localizedMiddle_subset (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    tsupport c.localizedMiddle⊆c.carrier :=
  closure_minimal (c.support_localizedMiddle_subset hg) (c.isClosed_carrier hg)

/-- Compact support comes from the original compact height slab. -/
theorem isCompact_tsupport_localizedMiddle (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hslab : IsCompact (g ⁻¹' Icc (c.c₁-c.η/2) (c.c₂+c.η/2))) :
    IsCompact (tsupport c.localizedMiddle) :=
  (c.isCompact_carrier hg hslab).of_isClosed_subset (isClosed_tsupport _) (c.tsupport_localizedMiddle_subset hg)

end Pasting

theorem carrier_interior {x : CappedCylinder (U:Set P)} (hx : x∈c.carrier) :
    nativeModel.IsInteriorPoint x :=
  CancelMiddleTube.closedFlowTube_interior F hq c.hkq
    (lo:=c.c₁-c.η) (hi:=c.c₂+c.η)
    (by linarith [c.hη]) (by linarith [c.hη]) c.hwidth hx

theorem localizedMiddle_eq_zero_on_ends (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) : c.localizedMiddle x=0 := by
  apply c.localizedMiddle_eq_zero_of_notMem_carrier hg
  exact (CancelMiddleTube.closedFlowTube_disjoint_ends F hq c.hkq
    (lo:=c.c₁-c.η) (hi:=c.c₂+c.η)
    (by linarith [c.hη]) (by linarith [c.hη]) c.hwidth).notMem_of_mem_right hx

end Parameters
end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleField
