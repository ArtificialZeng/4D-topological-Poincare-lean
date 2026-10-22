import SameBetaNormalTransport

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualCollarImmersionBridge
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Genuine native bundle continuity of linear combinations over a shared
base. The proof uses the ACTUAL tangent-bundle charts and their fibrewise
linearity, never continuity of the unbundled E4 values. -/
theorem native_linear_combination_continuous {Y : Type*} [TopologicalSpace Y]
    (b : Y → X) (v w : ∀ y, TangentSpace JFour (b y)) (a c : Y → ℝ)
    (hv : Continuous (fun y => (⟨b y,v y⟩ : TangentBundle JFour X)))
    (hw : Continuous (fun y => (⟨b y,w y⟩ : TangentBundle JFour X)))
    (ha : Continuous a) (hc : Continuous c) :
    Continuous (fun y => (⟨b y,a y • v y + c y • w y⟩ : TangentBundle JFour X)) := by
  have hb : Continuous b := (FiberBundle.continuous_proj
    (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour)).comp hv
  apply continuous_iff_continuousAt.mpr
  intro y
  let e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (b y)
  have he : b y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hvc := (e.continuousAt (e.mem_source.mpr he)).comp hv.continuousAt
  have hwc := (e.continuousAt (e.mem_source.mpr he)).comp hw.continuousAt
  apply (FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 4)) _).mpr
  refine ⟨hb.continuousAt,?_⟩
  have hh := (ha.continuousAt.smul hvc.snd).add (hc.continuousAt.smul hwc.snd)
  apply hh.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with z hz
  exact ((e.linear ℝ hz).map_add _ _).trans
    (congrArg₂ (· + ·) ((e.linear ℝ hz).map_smul (a z) (v z))
      ((e.linear ℝ hz).map_smul (c z) (w z)))

/-- An actual continuous native lift gives a continuous section in the
canonical coinduced quotient topology on the ORIGINAL complex lens. -/
theorem native_frontier_quotient_continuous (d : ℂ → X)
    (v : ∀ p : Frontier, TangentSpace JFour (d (frontierBase p)))
    (hv : Continuous (fun p : Frontier =>
      (⟨d (frontierBase p),v p⟩ : TangentBundle JFour X))) :
    Continuous (fun p : Frontier =>
      (⟨frontierBase p,Submodule.Quotient.mk (v p)⟩ : NormalTotal d complexLens)) := by
  have hb : Continuous frontierBase := by
    apply Continuous.subtype_mk
    exact planeCoordinates.symm.continuous.comp continuous_subtype_val
  have hp : Continuous (fun p : Frontier =>
      (⟨frontierBase p,v p⟩ : NativePullback d complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun z : complexLens => d z)).continuous_iff.mpr
    exact hb.prodMk hv
  exact (nativeQuotient_continuous d complexLens).comp hp

open WholeWhitneyCollar

theorem frontier_mem_lens (p : Frontier) : p.val ∈ lens :=
  (congrArg (fun U : Set WholeWhitneyCollar.Plane => p.val ∈ U)
    CollarFillingInsertion.isClosed_lens.closure_eq).mp p.property.1

def frontierTime (p : Frontier) : unitInterval := ⟨p.val.1,(frontier_mem_lens p).1⟩

theorem frontierTime_continuous : Continuous frontierTime :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- Genuine pasting on the LITERAL two-corner lens frontier, including BOTH
endpoints and all rim points. Two continuous curves agreeing at their two
actual common vertices paste continuously. This is a topological gluing
lemma, not an assumption or construction of a successful normal field. -/
def pasteFrontierCurves {Y : Type*} (lower upper : unitInterval → Y)
    (p : Frontier) : Y :=
  if p.val.2 = 0 then lower (frontierTime p) else upper (frontierTime p)

theorem pasteFrontierCurves_continuous {Y : Type*} [TopologicalSpace Y]
    (lower upper : C(unitInterval,Y)) (h0 : lower 0=upper 0) (h1 : lower 1=upper 1) :
    Continuous (pasteFrontierCurves lower upper) := by
  let L : Set Frontier := {p | p.val.2=0}
  let U : Set Frontier := {p | p.val.2=p.val.1*(1-p.val.1)}
  have hL : IsClosed L := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hU : IsClosed U := by
    apply isClosed_eq (continuous_snd.comp continuous_subtype_val)
    exact (continuous_fst.comp continuous_subtype_val).mul
      (continuous_const.sub (continuous_fst.comp continuous_subtype_val))
  have hsub : Lᶜ ⊆ U := by
    intro p hp
    have hf := (CollarFillingInsertion.lens_frontier_iff ⟨p.val,frontier_mem_lens p⟩).mp p.property
    exact hf.resolve_left hp
  have hcl : closure Lᶜ ⊆ U := closure_minimal hsub hU
  apply Continuous.if _ (lower.continuous.comp frontierTime_continuous)
    (upper.continuous.comp frontierTime_continuous)
  intro p hp
  have hl : p ∈ L := hL.closure_eq ▸ frontier_subset_closure hp
  have hpcomp : p ∈ frontier Lᶜ := by simpa only [frontier_compl] using hp
  have hu : p ∈ U := hcl (frontier_subset_closure hpcomp)
  have hz : p.val.1*(1-p.val.1)=0 := hu.symm.trans hl
  change lower (frontierTime p) = upper (frontierTime p)
  rcases mul_eq_zero.mp hz with he | he
  · have ht : frontierTime p=0 := Subtype.ext he
    rw [ht]
    exact h0
  · have ht : frontierTime p=1 := Subtype.ext (show p.val.1 = (1:ℝ) from (sub_eq_zero.mp he).symm)
    rw [ht]
    exact h1

theorem pasteFrontierCurves_lower {Y : Type*} (lower upper : unitInterval → Y)
    (t : unitInterval) : pasteFrontierCurves lower upper (lowerFrontier t) = lower t := by
  simp only [pasteFrontierCurves,lowerFrontier,lensDiam,WholeWhitneyCollar.diam,ite_true]
  rfl

theorem pasteFrontierCurves_upper {Y : Type*} (lower upper : unitInterval → Y)
    (h0 : lower 0=upper 0) (h1 : lower 1=upper 1) (t : unitInterval) :
    pasteFrontierCurves lower upper (upperFrontier t) = upper t := by
  have ht : frontierTime (upperFrontier t)=t := rfl
  unfold pasteFrontierCurves
  rw [ht]
  split_ifs with h
  · change (t:ℝ)*(1-(t:ℝ))=0 at h
    rcases mul_eq_zero.mp h with hz | ho
    · have he : t=0 := Subtype.ext hz
      rw [he]; exact h0
    · have he : t=1 := Subtype.ext (show (t:ℝ) = (1:ℝ) from (sub_eq_zero.mp ho).symm)
      rw [he]; exact h1
  · rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.native_linear_combination_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.native_frontier_quotient_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.pasteFrontierCurves_continuous
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.pasteFrontierCurves_lower
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.pasteFrontierCurves_upper
