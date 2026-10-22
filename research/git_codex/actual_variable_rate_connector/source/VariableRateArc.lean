import VariableRateTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateArc
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets VariableRateTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

variable {O : Set (CappedCylinder (U:Set P))} {a b delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}

theorem central_in_open (h : PositiveArc g O a b delta gamma) :
    Icc a b⊆Ioo (a-delta) (b+delta) := by
  intro t ht
  constructor <;> linarith [h.margin,ht.1,ht.2]

theorem arc_smoothAt (h : PositiveArc g O a b delta gamma) {t : ℝ}
    (ht : t∈Ioo (a-delta) (b+delta)) : ContMDiffAt 𝓘(ℝ,ℝ) nativeModel ∞ gamma t :=
  (h.smooth t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)

theorem compact_trace (h : PositiveArc g O a b delta gamma) :
    IsCompact (gamma '' Icc a b) := isCompact_Icc.image_of_continuousOn
  (fun t ht=>(arc_smoothAt h (central_in_open h ht)).continuousAt.continuousWithinAt)

theorem height_smooth (D₀ : OriginalMorseData U g f₀ f₁)
    (h : PositiveArc g O a b delta gamma) :
    ContDiffOn ℝ ∞ (g ∘ gamma) (Ioo (a-delta) (b+delta)) :=
  (D₀.smooth.comp_contMDiffOn h.smooth).contDiffOn

theorem height_deriv (D₀ : OriginalMorseData U g f₀ f₁)
    (h : PositiveArc g O a b delta gamma) {t : ℝ} (ht : t∈Ioo (a-delta) (b+delta)) :
    Eq (α:=ℝ) (deriv (g ∘ gamma) t)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ))) := by
  have hc := (arc_smoothAt h ht).mdifferentiableAt (by simp)
  have hg := D₀.smooth.mdifferentiable (by simp) (gamma t)
  have hh := congrArg (fun L=>L (1:ℝ)) (mfderiv_comp t hg hc)
  have hd : deriv (g ∘ gamma) t=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (g ∘ gamma) t (1:ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact hd.trans hh

theorem height_strictMono (D₀ : OriginalMorseData U g f₀ f₁)
    (h : PositiveArc g O a b delta gamma) :
    StrictMonoOn (g ∘ gamma) (Ioo (a-delta) (b+delta)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (height_smooth D₀ h).continuousOn
  intro t ht
  have ht' : t∈Ioo (a-delta) (b+delta) := by simpa only [isOpen_Ioo.interior_eq] using ht
  rw [height_deriv D₀ h ht']
  exact h.positive t ht'

/-- Real inverse supplied by the actual inverse function theorem and then
restricted to the original smooth interval. Monotonicity identifies every
other central arc point in the room, not just a local parameter germ. -/
theorem local_parameter (D₀ : OriginalMorseData U g f₀ f₁)
    (h : PositiveArc g O a b delta gamma) {t : ℝ} (ht : t∈Ioo (a-delta) (b+delta)) :
    ∃ (T : Set ℝ) (sigma : ℝ→ℝ),IsOpen T ∧ g (gamma t)∈T ∧
      ContDiffOn ℝ ∞ sigma T ∧
      (∀u∈T,sigma u∈Ioo (a-delta) (b+delta) ∧ g (gamma (sigma u))=u) ∧
      ∀s∈Ioo (a-delta) (b+delta),g (gamma s)∈T→sigma (g (gamma s))=s := by
  let H := g ∘ gamma
  let J := Ioo (a-delta) (b+delta)
  have hs : ContDiffOn ℝ ∞ H J := height_smooth D₀ h
  have hpos : ∀s∈J,0<deriv H s := by
    intro s hsj
    rw [height_deriv D₀ h hsj]
    exact h.positive s hsj
  have hst : ContDiffAt ℝ ∞ H t := (hs t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hdt : HasDerivAt H (deriv H t) t := (hst.differentiableAt (by simp)).hasDerivAt
  let f := hst.toOpenPartialHomeomorph H (hdt.hasFDerivAt_equiv (hpos t ht).ne') (by simp)
  let e := f.restrOpen J isOpen_Ioo
  have htS : t∈e.source := ⟨hst.mem_toOpenPartialHomeomorph_source _ _,ht⟩
  have hcoef : (e : ℝ→ℝ)=H := rfl
  have hT : H t∈e.target := by rw [←hcoef];exact e.map_source htS
  have hin : ∀u∈e.target,e.symm u∈J := fun u hu=>(e.map_target hu).2
  have heSmooth : ContDiffOn ℝ ∞ e.symm e.target := by
    intro u hu
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm_deriv (hpos _ (hin u hu)).ne' hu
    · rw [hcoef]
      exact ((hs _ (hin u hu)).contDiffAt (isOpen_Ioo.mem_nhds (hin u hu))).differentiableAt
        (by simp) |>.hasDerivAt
    · rw [hcoef]
      exact (hs _ (hin u hu)).contDiffAt (isOpen_Ioo.mem_nhds (hin u hu))
  refine ⟨e.target,e.symm,e.open_target,hT,heSmooth,?_,?_⟩
  · intro u hu
    refine ⟨hin u hu,?_⟩
    change H (e.symm u)=u
    rw [←hcoef]
    exact e.right_inv hu
  · intro s hsj hsT
    apply (height_strictMono D₀ h).injOn (hin _ hsT) hsj
    change H (e.symm (H s))=H s
    rw [←hcoef]
    exact e.right_inv hsT

#print axioms local_parameter
end Poincare4D.VariableRateArc
