import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Poincare4D.CircleGeneratorIndex
import Poincare4D.FiniteOuterTorusTwist
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy

/-! The geometric-dual step in Freedman's Lemma 3.1: a sphere meeting the
surface at precisely one source point kills every meridian represented on
that punctured sphere.  The sphere and its intersection condition are
geometric inputs; no nullhomotopy or fundamental-group conclusion is assumed.
Construction of the geometric dual from an algebraic dual is still separate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.GeometricDualMeridian

open Set Metric Topology ContinuousMap

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := sphere (0 : E3) 1
abbrev Puncture (p : Sphere) := ({p}ᶜ : Set Sphere)

/-- Actual stereographic projection of the punctured sphere. -/
def punctureHomeomorph (p : Sphere) :
    Puncture p ≃ₜ (ℝ ∙ (p : E3))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere p)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

theorem puncture_contractible (p : Sphere) : ContractibleSpace (Puncture p) :=
  (punctureHomeomorph p).contractibleSpace

variable {M : Type*} [TopologicalSpace M]

/-- Restrict the supplied geometric dual to the actual surface complement. -/
def complementMap (S : Set M) (f : C(Sphere, M)) (p : Sphere)
    (h : ∀ x, f x ∈ S ↔ x = p) : C(Puncture p, (Sᶜ : Set M)) where
  toFun x := ⟨f x, fun hx => x.property ((h x).mp hx)⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- A based contraction in the complement, not merely a free nullhomotopy. -/
theorem loop_nullhomotopic (S : Set M) (f : C(Sphere, M)) (p : Sphere)
    (h : ∀ x, f x ∈ S ↔ x = p) (x : Puncture p) (γ : Path x x) :
    (γ.map (complementMap S f p h).continuous).Homotopic
      (Path.refl (complementMap S f p h x)) := by
  let := puncture_contractible p
  have he : (Path.refl x).map (complementMap S f p h).continuous =
      Path.refl (complementMap S f p h x) := by ext; rfl
  rw [← he]
  exact (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)).map (complementMap S f p h)

open DifferentialGeometry.Topology FiniteOuterTorusTwist

abbrev Disk (r : ℝ) := closedBall (0 : ℂ) r

def diskCenter {r : ℝ} (hr : 0 < r) : Disk r := ⟨0, by simpa using hr.le⟩

/-- The literal full normal circle, with its original angular parameter. -/
def boundaryPoint {r : ℝ} (hr : 0 < r) : C(loopCircle, Disk r) where
  toFun z := ⟨(r : ℂ) * (phaseCoordinate z : ℂ), by
    simp [abs_of_pos hr]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val.comp phaseCoordinate.continuous)

theorem boundaryPoint_ne_center {r : ℝ} (hr : 0 < r) (z : loopCircle) :
    boundaryPoint hr z ≠ diskCenter hr := by
  intro he
  have hv := congrArg (fun w : Disk r => (w : ℂ)) he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (phaseCoordinate z).coe_ne_zero) hv

/-- The boundary of an embedded patch on the dual sphere lies on its puncture. -/
def puncturedPatchBoundary {r : ℝ} (hr : 0 < r) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) : C(loopCircle, Puncture (σ (diskCenter hr))) where
  toFun z := ⟨σ (boundaryPoint hr z), fun he => boundaryPoint_ne_center hr z (hσ he)⟩
  continuous_toFun := (σ.continuous.comp (boundaryPoint hr).continuous).subtype_mk _

/-- A full normal disk in an ambient chart agrees with an embedded patch on
the geometric dual sphere.  Its actual once-around normal loop is killed in
the complement.  The chart and patch are geometric data, not a filling. -/
def normalMeridian {r : ℝ} (hr : 0 < r) (S : Set M) (f : C(Sphere, M))
    (σ : C(Disk r, Sphere)) (hσ : Function.Injective σ)
    (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr)) : C(loopCircle, (Sᶜ : Set M)) :=
  (complementMap S f (σ (diskCenter hr)) h).comp (puncturedPatchBoundary hr σ hσ)

theorem normalMeridian_formula {r : ℝ} (hr : 0 < r) (S : Set M) (f : C(Sphere, M))
    (σ : C(Disk r, Sphere)) (hσ : Function.Injective σ)
    (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hpatch : ∀ w : Disk r, f (σ w) = c (0, w)) (z : loopCircle) :
    (normalMeridian hr S f σ hσ h z : M) =
      c (0, (r : ℂ) * (phaseCoordinate z : ℂ)) :=
  hpatch (boundaryPoint hr z)

/-- This curve is defined directly in the ambient normal chart. -/
def chartNormalCircle {r : ℝ} (hr : 0 < r) (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hc : ∀ w : Disk r, (0, (w : ℂ)) ∈ c.source) : C(loopCircle, M) where
  toFun z := c (0, (r : ℂ) * (phaseCoordinate z : ℂ))
  continuous_toFun := c.continuousOn.comp_continuous
    (continuous_const.prodMk
      (continuous_const.mul (continuous_subtype_val.comp phaseCoordinate.continuous)))
    (fun z => hc (boundaryPoint hr z))

theorem chartNormalCircle_avoids {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M) (hc : ∀ w : Disk r, (0, (w : ℂ)) ∈ c.source)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (hpatch : ∀ w : Disk r, f (σ w) = c (0, w)) (z : loopCircle) :
    chartNormalCircle hr c hc z ∉ S := by
  rw [show chartNormalCircle hr c hc z = f (σ (boundaryPoint hr z)) from
    (hpatch (boundaryPoint hr z)).symm]
  exact fun hx => boundaryPoint_ne_center hr z (hσ ((h _).mp hx))

def chartMeridian {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M) (hc : ∀ w : Disk r, (0, (w : ℂ)) ∈ c.source)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (hpatch : ∀ w : Disk r, f (σ w) = c (0, w)) : C(loopCircle, (Sᶜ : Set M)) where
  toFun z := ⟨chartNormalCircle hr c hc z,
    chartNormalCircle_avoids hr c hc S f σ hσ h hpatch z⟩
  continuous_toFun := (chartNormalCircle hr c hc).continuous.subtype_mk _

theorem chartMeridian_eq {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M) (hc : ∀ w : Disk r, (0, (w : ℂ)) ∈ c.source)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (hpatch : ∀ w : Disk r, f (σ w) = c (0, w)) :
    chartMeridian hr c hc S f σ hσ h hpatch = normalMeridian hr S f σ hσ h := by
  ext z
  exact (hpatch (boundaryPoint hr z)).symm

theorem normalMeridian_nullhomotopic {r : ℝ} (hr : 0 < r)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr)) :
    (TwoKinkFundamentalGroup.standardCircleLoop.map
      (normalMeridian hr S f σ hσ h).continuous).Homotopic
      (Path.refl (normalMeridian hr S f σ hσ h 0)) := by
  simpa only [Path.map_map, normalMeridian, ContinuousMap.comp_apply] using
    loop_nullhomotopic S f (σ (diskCenter hr)) h
      (puncturedPatchBoundary hr σ hσ 0)
      (TwoKinkFundamentalGroup.standardCircleLoop.map
        (puncturedPatchBoundary hr σ hσ).continuous)

theorem normalMeridian_free_nullhomotopic {r : ℝ} (hr : 0 < r)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr)) :
    (normalMeridian hr S f σ hσ h).Nullhomotopic := by
  let := puncture_contractible (σ (diskCenter hr))
  have hn := (id_nullhomotopic (Puncture (σ (diskCenter hr)))).comp_right
    (complementMap S f (σ (diskCenter hr)) h)
  exact hn.comp_left (puncturedPatchBoundary hr σ hσ)

/-- The literal ambient normal-circle generator is the identity in the
fundamental group of the actual complement. -/
theorem chartMeridian_class_eq_one {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M) (hc : ∀ w : Disk r, (0, (w : ℂ)) ∈ c.source)
    (S : Set M) (f : C(Sphere, M)) (σ : C(Disk r, Sphere))
    (hσ : Function.Injective σ) (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (hpatch : ∀ w : Disk r, f (σ w) = c (0, w)) :
    FundamentalGroup.map (chartMeridian hr c hc S f σ hσ h hpatch) 0
      (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧) = 1 := by
  rw [chartMeridian_eq]
  apply CategoryTheory.End.ext
  exact Quotient.sound (normalMeridian_nullhomotopic hr S f σ hσ h)

/-- The literal meridian at any parameter of a continuous full normal tube. -/
def tubeMeridian {r : ℝ} (hr : 0 < r) (S : Set M)
    (F : C(unitInterval × Disk r, M))
    (havoid : ∀ (t : unitInterval) (w : Disk r), (w : ℂ) ≠ 0 → F (t, w) ∉ S)
    (t : unitInterval) : C(loopCircle, (Sᶜ : Set M)) where
  toFun z := ⟨F (t, boundaryPoint hr z), havoid t (boundaryPoint hr z)
    (fun he => boundaryPoint_ne_center hr z (Subtype.ext he))⟩
  continuous_toFun :=
    (F.continuous.comp (continuous_const.prodMk (boundaryPoint hr).continuous)).subtype_mk _

/-- Full normal-disk coordinates supply the meridian homotopy, including
the moving basepoint. No homotopy of circles is an input. -/
def tubeMeridianHomotopy {r : ℝ} (hr : 0 < r) (S : Set M)
    (F : C(unitInterval × Disk r, M))
    (havoid : ∀ (t : unitInterval) (w : Disk r), (w : ℂ) ≠ 0 → F (t, w) ∉ S) :
    (tubeMeridian hr S F havoid 0).Homotopy (tubeMeridian hr S F havoid 1) where
  toFun p := tubeMeridian hr S F havoid p.1 p.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact F.continuous.comp
      (continuous_fst.prodMk ((boundaryPoint hr).continuous.comp continuous_snd))
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- A geometric dual at the first end kills the actual meridian at the
other end of a supplied normal tube. This is the geometric propagation
step along a regular surface arc, with no nullhomotopy supplied. -/
theorem tubeMeridian_last_kills {r : ℝ} (hr : 0 < r) (S : Set M)
    (F : C(unitInterval × Disk r, M))
    (havoid : ∀ (t : unitInterval) (w : Disk r), (w : ℂ) ≠ 0 → F (t, w) ∉ S)
    (f : C(Sphere, M)) (σ : C(Disk r, Sphere)) (hσ : Function.Injective σ)
    (h : ∀ x, f x ∈ S ↔ x = σ (diskCenter hr))
    (hstart : ∀ w : Disk r, F (0, w) = f (σ w))
    (g : FundamentalGroup loopCircle 0) :
    FundamentalGroup.map (tubeMeridian hr S F havoid 1) 0 g = 1 := by
  have he : tubeMeridian hr S F havoid 0 = normalMeridian hr S f σ hσ h := by
    ext z
    exact hstart (boundaryPoint hr z)
  have hn : (tubeMeridian hr S F havoid 0).Nullhomotopic := by
    rw [he]
    exact normalMeridian_free_nullhomotopic hr S f σ hσ h
  obtain ⟨p, hp⟩ := hn
  exact fundamentalGroup_map_eq_one_of_nullhomotopic _
    ⟨p, (ContinuousMap.Homotopic.symm ⟨tubeMeridianHomotopy hr S F havoid⟩).trans hp⟩ 0 g

end Poincare4D.CoreReembedding.GeometricDualMeridian
