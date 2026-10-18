import ActualNativeFiniteAttachments

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.OrderedInteriorSlabs
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeFlow NativeBoundaryFlow NativeRegularSlabProduct

section Scalar
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H}
  (g : X→ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
  (V : (x:X)→TangentSpace I x) (Φ : X→ℝ→X)
  (hzero : ∀x,Φ x 0=x) (hcurve : ∀x,IsMIntegralCurve (Φ x) V)
  (hadd : ∀x s t,Φ x (t+s)=Φ (Φ x s) t)
  {a b : ℝ} (hab : a≤b)
  (hrate : ∀x,g x∈Icc a b→NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x (V x))=-1)
  (hbounds : ∀x,-1≤NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x (V x)) ∧
    NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ,ℝ) g x (V x))≤0)

include hg hcurve hzero hbounds hab in
theorem flow_lower_to_upper (x : X) (hx : g x≤a) : g (Φ x (a-b))≤b := by
  have h := (f_rate_bounds_of_integralCurve_back g hg V hbounds (hcurve x) (sub_nonneg.mpr hab)).2
  rw [hzero,neg_sub] at h
  linarith

include hg hcurve hzero hadd hrate hbounds hab in
theorem flow_upper_to_lower (x : X) (hx : g x≤b) : g (Φ x (b-a))≤a := by
  by_cases ha : g x≤a
  · have h := (f_rate_bounds_of_integralCurve g hg V hbounds (hcurve x) (sub_nonneg.mpr hab)).2
    rw [hzero] at h
    exact h.trans ha
  · have hxband : g x∈Icc a b := ⟨(lt_of_not_ge ha).le,hx⟩
    have hlevel := (native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x) (g x-a)
      (by simpa only [hzero] using hxband)
      (by rw [hzero,sub_sub_cancel]; exact ⟨le_rfl,hab⟩)).1
    rw [hzero,sub_sub_cancel] at hlevel
    have h := (f_rate_bounds_of_integralCurve g hg V hbounds (hcurve (Φ x (g x-a)))
      (show 0≤b-g x by linarith)).2
    rw [hzero,hlevel,←hadd,show (b-g x)+(g x-a)=b-a by ring] at h
    exact h

end Scalar

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)

/-- A proved output of the SAME actual regular product's complete flow.
The whole original sublevel map is the restriction of actual constant time. -/
structure RegularTransport where
  field : (x:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x
  flow : CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P)
  solves : ∀x,IsMIntegralCurve (flow x) field
  ambient : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)
  ambient_point : ∀x,ambient x=flow x (a-b)
  ambient_inverse_point : ∀x,ambient.symm x=flow x (b-a)
  map : SublevelSpace g a ≃ₜ SublevelSpace g b
  point : ∀x,(map x).val=ambient x.val
  inverse_point : ∀x,(map.symm x).val=ambient.symm x.val
  ends : ∀x,(ambient x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (ambient x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))
  depth : ℝ
  depth_lt : depth<a
  fixed_below : ∀x,g x≤depth→ambient x=x

omit [T2Space P] in
/-- Construct whole-sublevel transport from the accepted product's actual
complete native family. No flow, confinement, or sublevel homeomorphism is added. -/
theorem exists_regular_transport
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hab : a<b) (hproduct : HasNativeRegularSlabProduct U g a b) :
    Nonempty (RegularTransport U g a b) := by
  obtain ⟨V,_hV,hcompact,hrate,hbounds,_htan,_hnonzero,_hlocal,_hcomplete,
    Φ,hzero,hcurve,hadd,hcont,hends,hstationary,_H,_⟩ := hproduct
  let A : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P) := {
    toFun := fun x=>Φ x (a-b)
    invFun := fun x=>Φ x (b-a)
    left_inv := fun x=>by
      change Φ (Φ x (a-b)) (b-a)=x
      rw [←hadd,show (b-a)+(a-b)=0 by ring,hzero]
    right_inv := fun x=>by
      change Φ (Φ x (b-a)) (a-b)=x
      rw [←hadd,show (a-b)+(b-a)=0 by ring,hzero]
    continuous_toFun := hcont.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hcont.comp (continuous_const.prodMk continuous_id) }
  have hiff (x : CappedCylinder (U:Set P)) : g x≤a ↔ g (A x)≤b := by
    constructor
    · exact flow_lower_to_upper g hg V Φ hzero hcurve hab.le hbounds x
    · intro hx
      have h := flow_upper_to_lower g hg V Φ hzero hcurve hadd hab.le hrate hbounds (A x) hx
      change g (A.symm (A x))≤a at h
      simpa only [Homeomorph.symm_apply_apply] using h
  obtain ⟨d,hd⟩ := hcompact.bddBelow_image hg.continuous.continuousOn
  let depth := min (a-1) (d-1)
  have hfix (x : CappedCylinder (U:Set P)) (hx : g x≤depth) : A x=x := by
    apply hstationary x
    intro hs
    have hdg : d≤g x := hd (mem_image_of_mem g hs)
    have hdep : depth≤d-1 := min_le_right _ _
    linarith
  exact ⟨{
    field := V
    flow := Φ
    solves := hcurve
    ambient := A
    ambient_point := fun _=>rfl
    ambient_inverse_point := fun _=>rfl
    map := A.subtype hiff
    point := fun _=>rfl
    inverse_point := fun _=>rfl
    ends := fun x=>⟨(hends x (a-b)).1,(hends x (a-b)).2.1⟩
    depth := depth
    depth_lt := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    fixed_below := hfix }⟩

namespace RegularTransport
variable {U g a b} (R : RegularTransport U g a b)

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
theorem map_ends (x : SublevelSpace g a) :
    ((R.map x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((R.map x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P))) := by
  rw [R.point]
  exact R.ends x.val

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
theorem map_deep (x : SublevelSpace g a) (hx : g x.val≤R.depth) : (R.map x).val=x.val := by
  rw [R.point,R.fixed_below x.val hx]

end RegularTransport
end Poincare4D.OrderedInteriorSlabs
