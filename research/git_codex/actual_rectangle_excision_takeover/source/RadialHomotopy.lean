import RadialHomeomorph
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

def interpolatedRadius (τ r : ℝ) (t : I) (z : Circle) : ℝ :=
  (1-(t:ℝ))*r+(t:ℝ)*radius τ z

def radialTrack (τ r : ℝ) (p : I×Circle) : ℂ :=
  center τ+(interpolatedRadius τ r p.1 p.2:ℂ)*(p.2:ℂ)

theorem interpolated_bounds {τ r : ℝ} (S : ScalarInput τ)
    (hr : 0 < r) (hτ : r < τ) (h1 : r < 1-τ) (hq : r < (1/4 : ℝ))
    (t : I) (z : Circle) :
    0 < interpolatedRadius τ r t z ∧ interpolatedRadius τ r t z  ≤  radius τ z := by
  have hle : r  ≤  radius τ z :=
    (ray_mem_iff S z r hr.le).mp (small_circle_mem hr hτ h1 hq z)
  have ht0 := t.property.1
  have ht1 := t.property.2
  dsimp [interpolatedRadius]
  constructor
  · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hle)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hle)]

theorem radialTrack_mem {τ r : ℝ} (S : ScalarInput τ)
    (hr : 0 < r) (hτ : r < τ) (h1 : r < 1-τ) (hq : r < (1/4 : ℝ)) (p : I×Circle) :
    radialTrack τ r p ∈ rectangle := by
  have hb := interpolated_bounds S hr hτ h1 hq p.1 p.2
  exact (ray_mem_iff S _ _ hb.1.le).mpr hb.2

theorem radialTrack_ne_center {τ r : ℝ} (S : ScalarInput τ)
    (hr : 0 < r) (hτ : r < τ) (h1 : r < 1-τ) (hq : r < (1/4 : ℝ)) (p : I×Circle) :
    radialTrack τ r p≠center τ :=
  ray_ne_center (interpolated_bounds S hr hτ h1 hq p.1 p.2).1 p.2

theorem radialTrack_continuous {τ : ℝ} (S : ScalarInput τ) (r : ℝ) :
    Continuous (radialTrack τ r) := by
  have ht : Continuous (fun p : I×Circle => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : I×Circle => (p.2:ℂ)) := continuous_subtype_val.comp continuous_snd
  exact continuous_const.add ((Complex.continuous_ofReal.comp
    (((continuous_const.sub ht).mul continuous_const).add
      (ht.mul (S.2.1.comp continuous_snd)))).mul hz)

theorem scalarToFullTarget_holds : scalarToFullTarget := by
  intro hscalar τ h0 h1
  let S := hscalar τ h0 h1
  let b := rectangleBoundaryHomeomorph h0 h1 S
  refine ⟨S.1,b,(fun _ => rfl),?_⟩
  intro f r hf hzero hr hτ hR hq
  have hn (p : I×Circle) : f (radialTrack τ r p)≠0 := by
    intro he
    exact radialTrack_ne_center S hr hτ hR hq p
      ((hzero _ (radialTrack_mem S hr hτ hR hq p)).mp he)
  let E : C(I×Circle,Punctured) := ⟨fun p => ⟨f (radialTrack τ r p),hn p⟩,
    (hf.comp_continuous (radialTrack_continuous S r)
      (fun p => radialTrack_mem S hr hτ hR hq p)).subtype_mk _⟩
  let c : C(Circle,Punctured) := E.comp ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩
  let d : C(Circle,Punctured) := E.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩
  let H : c.Homotopy d := {
    toContinuousMap := E
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  refine ⟨c,d,?_,?_,⟨H,fun _ _ => rfl⟩,(integerWinding_homotopy ⟨H⟩).symm⟩
  · intro z
    change f (radialTrack τ r (0,z))=f (center τ+(r:ℂ)*(z:ℂ))
    simp [radialTrack,interpolatedRadius]
  · intro z
    change f (radialTrack τ r (1,z))=f (boundaryPoint τ z)
    simp [radialTrack,interpolatedRadius,boundaryPoint]

#print axioms scalarToFullTarget_holds
end Poincare4D.RectangleExcisionTakeover
