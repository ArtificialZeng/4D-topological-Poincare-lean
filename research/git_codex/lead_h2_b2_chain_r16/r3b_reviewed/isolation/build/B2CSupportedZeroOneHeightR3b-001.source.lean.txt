import B2CIsolatedZeroOneWindowR3b
import B2CRebuildState

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology Classical

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- A supported isolation at the height level. The exact full Morse field,
ordered state and compact cancellation tube are built by the adapters. -/
structure B2CSupportedZeroOneHeightR3b (S : AdmissibleState A) where
  move : B2CPhysicalHeightUpdate S.val
  index_eq : ∀ x ∈ Crit S.val, morseIndex nativeModel move.f x = Index S.val x
  order : ∀ x ∈ Crit S.val, ∀ y ∈ Crit S.val,
    Index S.val x < Index S.val y → move.f x < move.f y
  middle : ∀ x ∈ Crit S.val, move.f x ∈ Ioo A.δ (1-A.δ)
  p : W U
  q : W U
  pcrit : p ∈ Crit S.val
  qcrit : q ∈ Crit S.val
  p_index : Index S.val p = 0
  q_index : Index S.val q = 1
  a : ℝ
  b : ℝ
  window : a < move.f p ∧ move.f p < move.f q ∧ move.f q < b
  strip : GradientLikeStrip fiveModel move.f a b {p,q}
  flow : RelativeGradientFlow strip
  a_in : A.δ < a
  b_in : b < 1-A.δ
  fixed : ∀ x ∈ closure D.N ∩ Z.carrier, move.f x ∈ Icc a b → strip.V x = D.Vref x
  defect : closure {x | move.f x ∈ Icc a b ∧ dfV fiveModel move.f strip.V x ≠ -1} ⊆
    originalCancellationRoom D
  critical_exact : ∀ x, move.f x ∈ Ioo a b →
    (IsCriticalPointAt nativeModel move.f x ↔ x = p ∨ x = q)
  ε : ℝ
  positive : 0 < ε
  radius : 2*ε < strip.rm q (by simp)^2
  good : flow.nativeGoodPairAt ε p q (by simp) (by simp)

private def isolatedWindowOfHeightEq (T : AdmissibleState A) (p q : W U)
    (hp : p ∈ Crit T.val) (hq : q ∈ Crit T.val)
    (h0 : Index T.val p = 0) (h1 : Index T.val q = 1)
    (g : W U → ℝ) (h : T.val.f = g) (a b ε : ℝ)
    (window : a < g p ∧ g p < g q ∧ g q < b)
    (strip : GradientLikeStrip fiveModel g a b {p,q}) (flow : RelativeGradientFlow strip)
    (ha : A.δ < a) (hb : b < 1-A.δ)
    (fixed : ∀ x ∈ closure D.N ∩ Z.carrier, g x ∈ Icc a b → strip.V x = D.Vref x)
    (defect : closure {x | g x ∈ Icc a b ∧ dfV fiveModel g strip.V x ≠ -1} ⊆
      originalCancellationRoom D)
    (critical : ∀ x, g x ∈ Ioo a b → (IsCriticalPointAt nativeModel g x ↔ x = p ∨ x = q))
    (positive : 0 < ε) (radius : 2*ε < strip.rm q (by simp)^2)
    (good : flow.nativeGoodPairAt ε p q (by simp) (by simp)) : B2CIsolatedZeroOneWindowR3b T := by
  subst g
  have hActive : B2CActiveStripBand A T.val strip := by
    refine ⟨ha,hb,?_,defect⟩
    intro x hx hf
    exact (fixed x hx hf).trans
      (b2c_field_eq_on_closed D.N T.val.V_smooth D.Vref_smooth T.val.V_fixed x hx.1).symm
  exact ⟨p,q,hp,hq,h0,h1,a,b,window,strip,flow,hActive,critical,ε,positive,radius,good⟩

variable {S : AdmissibleState A}

/-- The strip is already normalized locally. Rebuild the global field on
the moved height, retaining reference equality on the protected collar. -/
theorem isolated_window_of_supported_heightR3b [SigmaCompactSpace (W U)]
    (H : B2CSupportedZeroOneHeightR3b S) :
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Ordered T.val ∧
      (∀ k, countIndex T.val k = countIndex S.val k) ∧
      Nonempty (B2CIsolatedZeroOneWindowR3b T) := by
  obtain ⟨T,hChange,hf⟩ := rebuild_physical_height_state A.toAdmissibleInput H.move
    (fun _ hx => state_critical_native_interior S.val hx)
  have hc : Crit T = Crit S.val := by
    ext x
    change x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x ↔
      x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.val.f x
    rw [hf,H.move.crit]
  have hi : ∀ x ∈ Crit T, Index T x = Index S.val x := by
    intro x hx
    change morseIndex nativeModel T.f x = Index S.val x
    rw [hf]
    exact H.index_eq x (hc ▸ hx)
  have hm : ∀ x ∈ Crit T, T.f x ∈ Ioo A.δ (1-A.δ) := by
    intro x hx
    rw [hf]
    exact H.middle x (hc ▸ hx)
  have ho : Ordered T := by
    intro x hx y hy h
    rw [hi x hx,hi y hy] at h
    rw [hf]
    exact H.order x (hc ▸ hx) y (hc ▸ hy) h
  let T' : AdmissibleState A := ⟨T,hm⟩
  refine ⟨T',hChange,ho,b2c_countIndex_reordered hc hi,⟨?_⟩⟩
  have hp : H.p ∈ Crit T := hc.symm ▸ H.pcrit
  have hq : H.q ∈ Crit T := hc.symm ▸ H.qcrit
  exact isolatedWindowOfHeightEq T' H.p H.q hp hq ((hi _ hp).trans H.p_index)
    ((hi _ hq).trans H.q_index) H.move.f hf H.a H.b H.ε H.window H.strip H.flow
    H.a_in H.b_in H.fixed H.defect H.critical_exact H.positive H.radius H.good

end Poincare4D.B2S.StandaloneR3b
