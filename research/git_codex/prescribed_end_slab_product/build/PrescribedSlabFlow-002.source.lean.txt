import PrescribedFieldPatch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets PrescribedEndSlabTargets PrescribedEndNeighborhood
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Uniqueness on an OPEN interval is anchored at its midpoint. Continuity
then includes both endpoints. No extra OLD trajectory confinement is needed. -/
theorem curve_eq_old_on_closed_interval {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {r s : ℝ} (hrs : r<s) (γ : ℝ→CappedCylinder (U:Set P)) (hc : Continuous γ)
    (hγ : IsMIntegralCurveOn γ (toNativeField data.D.V) (Ioo r s)) :
    ∀ t∈Icc r s, γ t=data.F.flow (t-s) (γ s) := by
  let m := (r+s)/2
  have hm : m∈Ioo r s := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  let δ := fun t : ℝ=>data.F.flow (t-m) (γ m)
  have hδ : IsMIntegralCurve δ (toNativeField data.D.V) := by
    simpa only [δ,Function.comp_def,sub_eq_add_neg] using
      (data.F.native_integral (γ m)).comp_add (-m)
  have hδc : Continuous δ := data.F.native_smooth.continuous.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)
  have he : EqOn γ δ (Ioo r s) := integralCurveOn_Ioo_eqOn hm
    ((toNativeField_smooth data.D.V data.D.smooth).of_le (by simp : (1:ℕ∞ω)≤∞))
    hγ (hδ.isMIntegralCurveOn _) (by dsimp [δ]; rw [sub_self,data.F.initial])
  have hcl : Icc r s⊆{t | γ t=δ t} := by
    rw [←closure_Ioo hrs.ne]
    exact (isClosed_eq hc hδc).closure_subset_iff.mpr he
  intro t ht
  rw [hcl ⟨hrs.le,le_rfl⟩]
  change γ t=data.F.flow (t-s) (data.F.flow (s-m) (γ m))
  rw [data.F.add,show (s-m)+(t-s)=t-m by ring]
  exact hcl ht

/-- The exact SAME product-realization flow equals original F on the
physical-end segments of the CLOSED band, including the time a-b endpoint. -/
theorem realization_flow_eq_old {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h)
    (S : PrescribedField data h)
    (Φ : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P))
    (hzero : ∀ x,Φ x 0=x) (hcurve : ∀ x,IsMIntegralCurve (Φ x) S.V)
    (hends : ∀ x t,
      (Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
      (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))))
    {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hxa : h x=a) {t : ℝ} (ht : t∈Icc a b) :
    Φ x (a-t)=data.F.flow (a-t) x := by
  have hab := hd.2.1.lt
  have hband (u : ℝ) (hu : u∈Icc (a-b) 0) : h (Φ x u)∈Icc a b := by
    have hu' : h (Φ x 0)-u∈Icc a b := by rw [hzero,hxa]; constructor <;> linarith [hu.1,hu.2]
    have h0 : h (Φ x 0)∈Icc a b := by rw [hzero,hxa]; exact ⟨le_rfl,hab.le⟩
    obtain ⟨he,_⟩ := native_integralCurve_slab_rate h hd.2.2.2.1 S.V S.rate S.bounds
      (hcurve x) u h0 hu'
    rwa [he]
  have hγ : IsMIntegralCurveOn (Φ x) (toNativeField data.D.V) (Ioo (a-b) 0) := by
    intro u hu
    have he : Φ x u∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
      rcases hx with hx | hx
      · exact Or.inl ((hends x u).1.mpr hx)
      · exact Or.inr ((hends x u).2.mpr hx)
    have hv := S.prescribed (Φ x u) he (hband u ⟨hu.1.le,hu.2.le⟩)
    have hcu := hcurve x u
    rw [hv] at hcu
    exact hcu.hasMFDerivWithinAt
  have hc : Continuous (Φ x) := continuous_iff_continuousAt.mpr
    (fun u=>(hcurve x u).continuousAt)
  have he := curve_eq_old_on_closed_interval data (by linarith : a-b<0) (Φ x) hc hγ
    (a-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simpa only [sub_zero,hzero] using he

/-- Existing native unit-flow/slab construction on the newly patched field,
with its actual old-F pointwise formula retained in the SAME H witness. -/
theorem native_product_with_prescribed_ends {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h)
    (S : PrescribedField data h) :
    ∃ H : ({x : CappedCylinder (U:Set P)//h x=a} × {t : ℝ//t∈Icc a b}) ≃ₜ
        {x : CappedCylinder (U:Set P)//h x∈Icc a b},
      (∀ q, h (H q).val=q.2.val) ∧
      (∀ z, (H.symm z).2.val=h z.val) ∧
      (∀ q, q.2.val=a → (H q).val=q.1.val) ∧
      (∀ q, (H q).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))) ∧
      (∀ q, (H q).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P))) ∧
      (∀ q, q.1.val∈range (bottom (U:Set P))∪range (top (U:Set P)) →
        (H q).val=data.F.flow (a-q.2.val) q.1.val) := by
  obtain ⟨Φ,hzero,hcurve,_,_,hends,_,H,hfor,_,hinv,hheight,hB,hT⟩ :=
    native_slab_product_of_complete_family U h hd.2.2.2.1 S.V hd.2.1.lt
      S.compact S.rate S.bounds S.complete
  refine ⟨H,hheight,hinv,?_,hB,hT,?_⟩
  · intro q hqa
    rw [hfor,hqa,sub_self,hzero]
  · intro q hx
    rw [hfor]
    exact realization_flow_eq_old data hd S Φ hzero hcurve
      (fun x t=>⟨(hends x t).1,(hends x t).2.1⟩) hx q.1.property q.2.property

end Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFlow
