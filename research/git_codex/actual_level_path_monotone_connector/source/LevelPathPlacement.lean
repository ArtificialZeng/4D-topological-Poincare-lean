import LevelPathConnector

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathPlacement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets LevelPathArc LevelPathConnector
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

open DifferentialGeometry.Analysis.ODE
variable {l h a b c : ℝ} {alpha : ℝ→CappedCylinder (U:Set P)}
  {x0 x1 : CappedCylinder (U:Set P)}

/-- The ORIGINAL band field has rate -1 on the OPEN original band, derived
from its actual interval value law rather than imposed as a new hypothesis. -/
theorem band_field_rate (D₀ : OriginalMorseData U g f₀ f₁)
    (B : SmoothRegularFlow U g l h) {x : CappedCylinder (U:Set P)} (hx : g x∈Ioo l h) :
    Eq (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (B.field x)) (-1) := by
  have he : (fun s=>g (B.flow x s))=ᶠ[𝓝 (0:ℝ)] (fun s=>g x-s) := by
    have hn : ∀ᶠ s in 𝓝 (0:ℝ),g x-s∈Ioo l h :=
      (continuous_const.sub continuous_id).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by simpa using hx))
    filter_upwards [hn] with s hs
    exact B.value x s ⟨hx.1.le,hx.2.le⟩ ⟨hs.1.le,hs.2.le⟩
  have hd := hasDerivAt_df_comp_integralCurve g D₀.smooth B.field (B.integral x) (0:ℝ)
  have ha : HasDerivAt (fun s : ℝ=>g x-s) (-1:ℝ) (0:ℝ) := by
    convert (hasDerivAt_const (0:ℝ) (g x)).sub (hasDerivAt_id (0:ℝ)) using 1 <;>
      first | rfl | norm_num
  have hh := (hd.congr_of_eventuallyEq he.symm).unique ha
  rw [B.zero] at hh
  exact hh

/-- Choose ONE positive short width by continuity into both actual OPEN
placements, with an explicit upper bound. No short-trajectory premise. -/
theorem choose_endpoint_width {W : Type} [TopologicalSpace W]
    {gamma : ℝ→W} (hs : Continuous gamma) {a b R : ℝ} (hR : 0<R)
    {U0 U1 : Set W} (ho0 : IsOpen U0) (ho1 : IsOpen U1)
    (ha : gamma a∈U0) (hb : gamma b∈U1) :
    ∃ eta : ℝ,0<eta ∧ eta<R ∧
      gamma '' Icc a (a+eta)⊆U0 ∧ gamma '' Icc (b-eta) b⊆U1 := by
  obtain ⟨e0,he0,hball0⟩ := Metric.mem_nhds_iff.mp (hs.continuousAt.eventually (ho0.mem_nhds ha))
  obtain ⟨e1,he1,hball1⟩ := Metric.mem_nhds_iff.mp (hs.continuousAt.eventually (ho1.mem_nhds hb))
  let eta := min (min e0 e1) R/2
  have hp : 0<min (min e0 e1) R := lt_min (lt_min he0 he1) hR
  have h0 : eta<e0 := lt_of_lt_of_le (half_lt_self hp) ((min_le_left _ _).trans (min_le_left _ _))
  have h1 : eta<e1 := lt_of_lt_of_le (half_lt_self hp) ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨eta,half_pos hp,(half_lt_self hp).trans_le (min_le_right _ _),?_,?_⟩
  · rintro x ⟨t,ht,rfl⟩
    apply hball0
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  · rintro x ⟨t,ht,rfl⟩
    apply hball1
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]

/-- Restrict the actual open placements by OLD height so that every
intersection with the connector lies on the correct constant-alpha plateau. -/
theorem derive_endpoint_germs (D₀ : OriginalMorseData U g f₀ f₁)
    (B : SmoothRegularFlow U g l h) {delta : ℝ}
    (hd : DerivedConnector B a b c delta alpha x0 x1)
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    {H0 H1 : Set (CappedCylinder (U:Set P))}
    (hp : EndpointPlacement B a b c x0 x1 X0 X1 H0 H1) :
    ∃ (eta : ℝ) (U0 U1 : Set (CappedCylinder (U:Set P))),U0⊆H0 ∧ U1⊆H1 ∧
      OriginalEndpointGerms g (bandRoom g l h) a b eta
        (connectorCurve B a b c alpha) X0 X1 U0 U1 := by
  let O := bandRoom g l h
  let gamma := connectorCurve B a b c alpha
  let U0 := H0∩O∩g ⁻¹' Iio (a+plateauWidth a b)
  let U1 := H1∩O∩g ⁻¹' Ioi (b-plateauWidth a b)
  have ho0 : IsOpen U0 := (hp.open0.inter (room_open D₀)).inter
    (isOpen_Iio.preimage D₀.smooth.continuous)
  have ho1 : IsOpen U1 := (hp.open1.inter (room_open D₀)).inter
    (isOpen_Ioi.preimage D₀.smooth.continuous)
  have ha : gamma a∈U0 := by
    have ht : a∈Icc a b := ⟨le_rfl,hd.arc.ordered.le⟩
    refine ⟨⟨?_,hd.arc.inside a (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)⟩,?_⟩
    · rw [show gamma a=B.flow x0 (c-a) from hd.endpoint0 a (by linarith [hd.width])]
      exact hp.contains0
    · change g (gamma a)<a+plateauWidth a b
      rw [hd.arc.height a (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)]
      linarith [hd.width]
  have hb : gamma b∈U1 := by
    have ht : b∈Icc a b := ⟨hd.arc.ordered.le,le_rfl⟩
    refine ⟨⟨?_,hd.arc.inside b (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)⟩,?_⟩
    · rw [show gamma b=B.flow x1 (c-b) from hd.endpoint1 b (by linarith [hd.width])]
      exact hp.contains1
    · change b-plateauWidth a b<g (gamma b)
      rw [hd.arc.height b (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)]
      linarith [hd.width]
  obtain ⟨eta,heta,hsmall,hK0,hK1⟩ := choose_endpoint_width hd.smooth.continuous hd.width ho0 ho1 ha hb
  refine ⟨eta,U0,U1,(fun x hx=>hx.1.1),(fun x hx=>hx.1.1),{
    smooth0 := hp.smooth0
    smooth1 := hp.smooth1
    open0 := ho0
    open1 := ho1
    subset0 := fun x hx=>hx.1.2
    subset1 := fun x hx=>hx.1.2
    disjoint := hp.disjoint.mono (fun x hx=>hx.1.1) (fun x hx=>hx.1.1)
    positive := heta
    short := by linarith [hd.short]
    contains0 := hK0
    contains1 := hK1
    negative0 := ?_
    negative1 := ?_
    agrees0 := ?_
    agrees1 := ?_ }⟩
  · intro x hx
    rw [hp.agrees0 x hx.1.1]
    have hr := band_field_rate D₀ B hx.1.2.1
    exact hr.symm ▸ (by norm_num : (-1:ℝ)<0)
  · intro x hx
    rw [hp.agrees1 x hx.1.1]
    have hr := band_field_rate D₀ B hx.1.2.1
    exact hr.symm ▸ (by norm_num : (-1:ℝ)<0)
  · intro t ht hx
    have hh := hd.arc.height t (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)
    have hplateau : t<a+plateauWidth a b := by
      have hhx : g (gamma t)<a+plateauWidth a b := hx.2
      rwa [hh] at hhx
    rw [hp.agrees0 _ hx.1.1,hd.velocity0 t hplateau,neg_neg]
  · intro t ht hx
    have hh := hd.arc.height t (MonotoneConnectorArc.central_subset_enlarged hd.arc ht)
    have hplateau : b-plateauWidth a b<t := by
      have hhx : b-plateauWidth a b<g (gamma t) := hx.2
      rwa [hh] at hhx
    rw [hp.agrees1 _ hx.1.1,hd.velocity1 t hplateau,neg_neg]

#print axioms derive_endpoint_germs
end Poincare4D.LevelPathPlacement
