import ProtectedSlabField

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ProtectedRegularTransport
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- The prescribed original lower sublevel is fixed by the SAME actual complete
flow, hence by the forward and backward constant-time ambient maps. -/
structure ProtectedTransport (g : CappedCylinder (U : Set P) → ℝ) (d a b : ℝ) where
  transport : RegularTransport U g a b
  depth_eq : transport.depth=d
  support : tsupport transport.field ⊆ {x | d<g x}
  stationary : ∀ x, g x≤d → ∀ t, transport.flow x t=x
  inverse_fixed : ∀ x, g x≤d → transport.ambient.symm x=x

/-- Complete dynamics and the actual constant-time sublevel map are built from
one and the same protected field. This helper consumes an already proved field;
the original-data theorem below constructs that field internally. -/
theorem protected_transport_of_field
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (d a b : ℝ) (hda : d<a) (hab : a<b) (V : ProtectedField U g d a b) :
    Nonempty (ProtectedTransport U g d a b) := by
  have hfamily := exists_capped_complete_solution_family U V.V V.smooth V.tangent V.compact
  obtain ⟨Φ,hzero,hcurve,hadd,hcont,hends,hstationary,_H,_⟩ :=
    native_slab_product_of_complete_family U g hg V.V hab V.compact V.rate V.bounds hfamily
  let A : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P) := {
    toFun := fun x => Φ x (a-b)
    invFun := fun x => Φ x (b-a)
    left_inv := fun x => by
      change Φ (Φ x (a-b)) (b-a)=x
      rw [←hadd,show (b-a)+(a-b)=0 by ring,hzero]
    right_inv := fun x => by
      change Φ (Φ x (b-a)) (a-b)=x
      rw [←hadd,show (a-b)+(b-a)=0 by ring,hzero]
    continuous_toFun := hcont.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hcont.comp (continuous_const.prodMk continuous_id) }
  have hiff (x : CappedCylinder (U:Set P)) : g x≤a ↔ g (A x)≤b := by
    constructor
    · exact flow_lower_to_upper g hg V.V Φ hzero hcurve hab.le V.bounds x
    · intro hx
      have h := flow_upper_to_lower g hg V.V Φ hzero hcurve hadd hab.le V.rate V.bounds (A x) hx
      change g (A.symm (A x))≤a at h
      simpa only [Homeomorph.symm_apply_apply] using h
  have hfix (x : CappedCylinder (U:Set P)) (hx : g x≤d) : ∀ t, Φ x t=x := by
    apply hstationary x
    intro hs
    exact (not_lt_of_ge hx) (V.support hs)
  let R : RegularTransport U g a b := {
    field := V.V
    flow := Φ
    solves := hcurve
    ambient := A
    ambient_point := fun _ => rfl
    ambient_inverse_point := fun _ => rfl
    map := A.subtype hiff
    point := fun _ => rfl
    inverse_point := fun _ => rfl
    ends := fun x => ⟨(hends x (a-b)).1,(hends x (a-b)).2.1⟩
    depth := d
    depth_lt := hda
    fixed_below := fun x hx => hfix x hx (a-b) }
  exact ⟨⟨R,rfl,V.support,hfix,fun x hx => hfix x hx (b-a)⟩⟩

/-- Arbitrary protected-cut regular transport, produced from ORIGINAL smooth
proper-sublevel data and actual regularity on all three original strata.
No field, flow, support condition, collar formula, slab product or desired map
is supplied as a premise. The entire original capped W keeps its boundary. -/
theorem exists_actual_protected_regular_transport
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (d a b : ℝ) (hda : d<a) (hab : a<b)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (ProtectedTransport U g d a b) := by
  obtain ⟨V⟩ := exists_protected_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
    d a b hda hreg hBreg hTreg
  exact protected_transport_of_field U g hg d a b hda hab V

namespace ProtectedTransport
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ} {d a b : ℝ}
    (R : ProtectedTransport U g d a b)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem forward_fixed (x : CappedCylinder (U : Set P)) (hx : g x≤d) :
    R.transport.ambient x=x := by
  apply R.transport.fixed_below
  rwa [R.depth_eq]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem lower_point_fixed (x : SublevelSpace g a) (hx : g x.val≤d) :
    (R.transport.map x).val=x.val := by
  rw [R.transport.point,R.forward_fixed x.val hx]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem upper_point_fixed (x : SublevelSpace g b) (hx : g x.val≤d) :
    (R.transport.map.symm x).val=x.val := by
  rw [R.transport.inverse_point,R.inverse_fixed x.val hx]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Both ORIGINAL ends are preserved by the inverse, not just by the forward map. -/
theorem inverse_ends (x : CappedCylinder (U : Set P)) :
    (R.transport.ambient.symm x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (R.transport.ambient.symm x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) := by
  have h := R.transport.ends (R.transport.ambient.symm x)
  constructor
  · simpa only [Homeomorph.apply_symm_apply] using h.1.symm
  · simpa only [Homeomorph.apply_symm_apply] using h.2.symm

end ProtectedTransport
end Poincare4D.ProtectedRegularTransport
