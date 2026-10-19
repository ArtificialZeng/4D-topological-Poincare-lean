import ActualProtectedRegularTransport
import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ProtectedRegularEndTransport
open Poincare4D.ProtectedRegularTransport
open Poincare4D.ActualAllStrataPairPasting
open Poincare4D.ProperCobordism
open Poincare4D.OrderedInteriorSlabs
open Poincare4D.NativeComparisonTransport
open Poincare4D.ProperJointHandles
open Poincare4D.NativeFlow
open Poincare4D.NativeBoundaryFlow
open Poincare4D.NativeRegularSlabProduct
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f0 : P → ℝ} {f1 : U → ℝ} {d a b : ℝ}

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Literal value of the inverse of the DS081 original bottom end
homeomorphism, obtained from the actual forward equation rather than from the
construction of the embedding homeomorphism. -/
theorem originalBottomEndHomeomorph_symm_apply
    (y : Set.range (bottom (U : Set P))) :
    bottom (U : Set P) ((originalBottomEndHomeomorph (U:=U)).symm y) = y.val := by
  have h := originalBottomEndHomeomorph_apply (U:=U)
    ((originalBottomEndHomeomorph (U:=U)).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Literal value of the inverse of the DS081 original top end homeomorphism. -/
theorem originalTopEndHomeomorph_symm_apply
    (y : Set.range (top (U : Set P))) :
    top (U : Set P) ((originalTopEndHomeomorph (U:=U)).symm y) = y.val := by
  have h := originalTopEndHomeomorph_apply (U:=U)
    ((originalTopEndHomeomorph (U:=U)).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- CP1 bottom: the literal end restriction of the SAME actual ambient
transport, conjugated by the actual DS081 original bottom end homeomorphism. -/
noncomputable def bottomEndHomeomorph (R : ProtectedTransport U g d a b) : P ≃ₜ P :=
  (originalBottomEndHomeomorph (U:=U)).trans
    ((R.transport.ambient.subtype
        (fun z => (R.transport.ends z).1.symm)).trans
      (originalBottomEndHomeomorph (U:=U)).symm)

/-- CP1 top: the literal end restriction of the SAME actual ambient transport,
conjugated by the actual DS081 original top end homeomorphism. -/
noncomputable def topEndHomeomorph (R : ProtectedTransport U g d a b) : U ≃ₜ U :=
  (originalTopEndHomeomorph (U:=U)).trans
    ((R.transport.ambient.subtype
        (fun z => (R.transport.ends z).2.symm)).trans
      (originalTopEndHomeomorph (U:=U)).symm)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Physical forward formula for the bottom end: the literal original bottom
value of `B x` is the SAME actual ambient transport applied to the literal
original bottom value of `x`. -/
theorem bottomEndHomeomorph_apply (R : ProtectedTransport U g d a b) (x : P) :
    bottom (U : Set P) (bottomEndHomeomorph R x) =
      R.transport.ambient (bottom (U : Set P) x) := by
  let S := R.transport.ambient.subtype
    (fun z => (R.transport.ends z).1.symm)
  change bottom (U : Set P)
      ((originalBottomEndHomeomorph (U:=U)).symm
        (S ((originalBottomEndHomeomorph (U:=U)) x))) = _
  rw [originalBottomEndHomeomorph_symm_apply]
  have hS : (S ((originalBottomEndHomeomorph (U:=U)) x)).val =
      R.transport.ambient ((originalBottomEndHomeomorph (U:=U) x).val) := rfl
  rw [hS, originalBottomEndHomeomorph_apply]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Physical forward formula for the top end. -/
theorem topEndHomeomorph_apply (R : ProtectedTransport U g d a b) (x : U) :
    top (U : Set P) (topEndHomeomorph R x) =
      R.transport.ambient (top (U : Set P) x) := by
  let S := R.transport.ambient.subtype
    (fun z => (R.transport.ends z).2.symm)
  change top (U : Set P)
      ((originalTopEndHomeomorph (U:=U)).symm
        (S ((originalTopEndHomeomorph (U:=U)) x))) = _
  rw [originalTopEndHomeomorph_symm_apply]
  have hS : (S ((originalTopEndHomeomorph (U:=U)) x)).val =
      R.transport.ambient ((originalTopEndHomeomorph (U:=U) x).val) := rfl
  rw [hS, originalTopEndHomeomorph_apply]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Physical inverse formula for the bottom end, derived from the actual
forward formula and the ambient inverse law. -/
theorem bottomEndHomeomorph_symm_apply (R : ProtectedTransport U g d a b) (y : P) :
    bottom (U : Set P) ((bottomEndHomeomorph R).symm y) =
      R.transport.ambient.symm (bottom (U : Set P) y) := by
  have h := bottomEndHomeomorph_apply R ((bottomEndHomeomorph R).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Physical inverse formula for the top end. -/
theorem topEndHomeomorph_symm_apply (R : ProtectedTransport U g d a b) (y : U) :
    top (U : Set P) ((topEndHomeomorph R).symm y) =
      R.transport.ambient.symm (top (U : Set P) y) := by
  have h := topEndHomeomorph_apply R ((topEndHomeomorph R).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The bottom end map fixes every point of the fixed original lower cut,
using the actual end inclusion injectivity and the actual ambient fixed lemma. -/
theorem bottomEndHomeomorph_fixed (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    {x : P} (hx : f0 x ≤ d) : bottomEndHomeomorph R x = x := by
  apply (isEmbedding_originalBottom (U:=U)).injective
  rw [bottomEndHomeomorph_apply,
    R.forward_fixed (bottom (U : Set P) x) (by rw [hbottom]; exact hx)]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The inverse bottom end map fixes every point of the fixed original lower
cut as well. -/
theorem bottomEndHomeomorph_symm_fixed (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    {x : P} (hx : f0 x ≤ d) : (bottomEndHomeomorph R).symm x = x := by
  apply (isEmbedding_originalBottom (U:=U)).injective
  rw [bottomEndHomeomorph_symm_apply,
    R.inverse_fixed (bottom (U : Set P) x) (by rw [hbottom]; exact hx)]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The top end map fixes every point of the fixed original upper cut. -/
theorem topEndHomeomorph_fixed (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    {x : U} (hx : f1 x ≤ d) : topEndHomeomorph R x = x := by
  apply (isEmbedding_originalTop (U:=U)).injective
  rw [topEndHomeomorph_apply,
    R.forward_fixed (top (U : Set P) x) (by rw [htop]; exact hx)]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The inverse top end map fixes every point of the fixed original upper cut. -/
theorem topEndHomeomorph_symm_fixed (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    {x : U} (hx : f1 x ≤ d) : (topEndHomeomorph R).symm x = x := by
  apply (isEmbedding_originalTop (U:=U)).injective
  rw [topEndHomeomorph_symm_apply,
    R.inverse_fixed (top (U : Set P) x) (by rw [htop]; exact hx)]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- CP2 sublevel equivalence for the literal original lower level function,
read off the actual sublevel homeomorphism of the SAME protected transport.
The forward direction uses `R.transport.map`; the reverse direction uses
`R.transport.map.symm` and the actual ambient inverse law. -/
theorem originalBottomSublevel_iff (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x) (x : P) :
    f0 x ≤ a ↔ f0 (bottomEndHomeomorph R x) ≤ b := by
  constructor
  · intro hx
    have hx' : g (bottom (U : Set P) x) ≤ a := by rwa [hbottom]
    have hmap : g (R.transport.ambient (bottom (U : Set P) x)) ≤ b := by
      have h := (R.transport.map
        (⟨bottom (U : Set P) x, hx'⟩ : SublevelSpace g a)).property
      rwa [R.transport.point] at h
    rw [← hbottom, bottomEndHomeomorph_apply]
    exact hmap
  · intro hx
    have hx' : g (bottom (U : Set P) (bottomEndHomeomorph R x)) ≤ b := by
      rwa [hbottom]
    have hmap : g (R.transport.ambient.symm
        (bottom (U : Set P) (bottomEndHomeomorph R x))) ≤ a := by
      have h := (R.transport.map.symm
        (⟨bottom (U : Set P) (bottomEndHomeomorph R x), hx'⟩ :
          SublevelSpace g b)).property
      rwa [R.transport.inverse_point] at h
    rw [bottomEndHomeomorph_apply, Homeomorph.symm_apply_apply] at hmap
    rwa [hbottom] at hmap

/-- CP2 lower sublevel map: the genuine restriction of the CP1 bottom end map
to the literal original `f0` sublevels. -/
noncomputable def originalBottomSublevelHomeomorph
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x) :
    {x : P // f0 x ≤ a} ≃ₜ {x : P // f0 x ≤ b} :=
  (bottomEndHomeomorph R).subtype
    (fun x => originalBottomSublevel_iff R hbottom x)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Underlying forward value of the lower original sublevel restriction. -/
theorem originalBottomSublevelHomeomorph_apply
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (x : {x : P // f0 x ≤ a}) :
    (originalBottomSublevelHomeomorph R hbottom x).val =
      bottomEndHomeomorph R x.val := rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Underlying inverse value of the lower original sublevel restriction. -/
theorem originalBottomSublevelHomeomorph_symm_apply
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (y : {y : P // f0 y ≤ b}) :
    ((originalBottomSublevelHomeomorph R hbottom).symm y).val =
      (bottomEndHomeomorph R).symm y.val := rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- All-point physical commutation of the lower sublevel restriction with the
actual `R.transport.map`. -/
theorem originalBottomSublevelHomeomorph_point
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (x : {x : P // f0 x ≤ a}) :
    bottom (U : Set P) (originalBottomSublevelHomeomorph R hbottom x).val =
      (R.transport.map
        (⟨bottom (U : Set P) x.val, by
            change g (bottom (U : Set P) x.val) ≤ a
            rw [hbottom]
            exact x.property⟩ :
          SublevelSpace g a)).val := by
  rw [originalBottomSublevelHomeomorph_apply, bottomEndHomeomorph_apply,
    R.transport.point]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- All-point physical commutation of the inverse lower sublevel restriction
with the actual `R.transport.map.symm`. -/
theorem originalBottomSublevelHomeomorph_symm_point
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (y : {y : P // f0 y ≤ b}) :
    bottom (U : Set P) ((originalBottomSublevelHomeomorph R hbottom).symm y).val =
      (R.transport.map.symm
        (⟨bottom (U : Set P) y.val, by
            change g (bottom (U : Set P) y.val) ≤ b
            rw [hbottom]
            exact y.property⟩ :
          SublevelSpace g b)).val := by
  rw [originalBottomSublevelHomeomorph_symm_apply,
    bottomEndHomeomorph_symm_apply, R.transport.inverse_point]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The lower sublevel restriction fixes every point of the fixed original
lower cut. -/
theorem originalBottomSublevelHomeomorph_fixed
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (x : {x : P // f0 x ≤ a}) (hx : f0 x.val ≤ d) :
    (originalBottomSublevelHomeomorph R hbottom x).val = x.val := by
  rw [originalBottomSublevelHomeomorph_apply,
    bottomEndHomeomorph_fixed R hbottom hx]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The inverse lower sublevel restriction fixes every point of the fixed
original lower cut. -/
theorem originalBottomSublevelHomeomorph_symm_fixed
    (R : ProtectedTransport U g d a b)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (y : {y : P // f0 y ≤ b}) (hy : f0 y.val ≤ d) :
    ((originalBottomSublevelHomeomorph R hbottom).symm y).val = y.val := by
  rw [originalBottomSublevelHomeomorph_symm_apply,
    bottomEndHomeomorph_symm_fixed R hbottom hy]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- CP2 sublevel equivalence for the literal original upper level function. -/
theorem originalTopSublevel_iff (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x) (x : U) :
    f1 x ≤ a ↔ f1 (topEndHomeomorph R x) ≤ b := by
  constructor
  · intro hx
    have hx' : g (top (U : Set P) x) ≤ a := by rwa [htop]
    have hmap : g (R.transport.ambient (top (U : Set P) x)) ≤ b := by
      have h := (R.transport.map
        (⟨top (U : Set P) x, hx'⟩ : SublevelSpace g a)).property
      rwa [R.transport.point] at h
    rw [← htop, topEndHomeomorph_apply]
    exact hmap
  · intro hx
    have hx' : g (top (U : Set P) (topEndHomeomorph R x)) ≤ b := by
      rwa [htop]
    have hmap : g (R.transport.ambient.symm
        (top (U : Set P) (topEndHomeomorph R x))) ≤ a := by
      have h := (R.transport.map.symm
        (⟨top (U : Set P) (topEndHomeomorph R x), hx'⟩ :
          SublevelSpace g b)).property
      rwa [R.transport.inverse_point] at h
    rw [topEndHomeomorph_apply, Homeomorph.symm_apply_apply] at hmap
    rwa [htop] at hmap

/-- CP2 upper sublevel map: the genuine restriction of the CP1 top end map to
the literal original `f1` sublevels.  `U = ∅` is covered without a nonempty
assumption. -/
noncomputable def originalTopSublevelHomeomorph
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x) :
    {x : U // f1 x ≤ a} ≃ₜ {x : U // f1 x ≤ b} :=
  (topEndHomeomorph R).subtype
    (fun x => originalTopSublevel_iff R htop x)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Underlying forward value of the upper original sublevel restriction. -/
theorem originalTopSublevelHomeomorph_apply
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (x : {x : U // f1 x ≤ a}) :
    (originalTopSublevelHomeomorph R htop x).val =
      topEndHomeomorph R x.val := rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Underlying inverse value of the upper original sublevel restriction. -/
theorem originalTopSublevelHomeomorph_symm_apply
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (y : {y : U // f1 y ≤ b}) :
    ((originalTopSublevelHomeomorph R htop).symm y).val =
      (topEndHomeomorph R).symm y.val := rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- All-point physical commutation of the upper sublevel restriction with the
actual `R.transport.map`. -/
theorem originalTopSublevelHomeomorph_point
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (x : {x : U // f1 x ≤ a}) :
    top (U : Set P) (originalTopSublevelHomeomorph R htop x).val =
      (R.transport.map
        (⟨top (U : Set P) x.val, by
            change g (top (U : Set P) x.val) ≤ a
            rw [htop]
            exact x.property⟩ :
          SublevelSpace g a)).val := by
  rw [originalTopSublevelHomeomorph_apply, topEndHomeomorph_apply,
    R.transport.point]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- All-point physical commutation of the inverse upper sublevel restriction
with the actual `R.transport.map.symm`. -/
theorem originalTopSublevelHomeomorph_symm_point
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (y : {y : U // f1 y ≤ b}) :
    top (U : Set P) ((originalTopSublevelHomeomorph R htop).symm y).val =
      (R.transport.map.symm
        (⟨top (U : Set P) y.val, by
            change g (top (U : Set P) y.val) ≤ b
            rw [htop]
            exact y.property⟩ :
          SublevelSpace g b)).val := by
  rw [originalTopSublevelHomeomorph_symm_apply,
    topEndHomeomorph_symm_apply, R.transport.inverse_point]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The upper sublevel restriction fixes every point of the fixed original
upper cut. -/
theorem originalTopSublevelHomeomorph_fixed
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (x : {x : U // f1 x ≤ a}) (hx : f1 x.val ≤ d) :
    (originalTopSublevelHomeomorph R htop x).val = x.val := by
  rw [originalTopSublevelHomeomorph_apply,
    topEndHomeomorph_fixed R htop hx]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The inverse upper sublevel restriction fixes every point of the fixed
original upper cut. -/
theorem originalTopSublevelHomeomorph_symm_fixed
    (R : ProtectedTransport U g d a b)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (y : {y : U // f1 y ≤ b}) (hy : f1 y.val ≤ d) :
    ((originalTopSublevelHomeomorph R htop).symm y).val = y.val := by
  rw [originalTopSublevelHomeomorph_symm_apply,
    topEndHomeomorph_symm_fixed R htop hy]

/-- CP3 output: one actual protected regular transport selected from the
original data, together with the two original end maps and the two literal
original sublevel maps derived from that SAME transport.  Every physical
forward/inverse formula and every fixed-cut formula is retained. -/
structure ProtectedRegularEndTransportData (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ) (f0 : P → ℝ) (f1 : U → ℝ)
    (d a b : ℝ) where
  transport : ProtectedTransport U g d a b
  hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x
  htop : ∀ x : U, g (top (U : Set P) x) = f1 x
  bottomEnd : P ≃ₜ P
  topEnd : U ≃ₜ U
  bottomSublevel : {x : P // f0 x ≤ a} ≃ₜ {x : P // f0 x ≤ b}
  topSublevel : {x : U // f1 x ≤ a} ≃ₜ {x : U // f1 x ≤ b}
  bottomEnd_point : ∀ x : P,
    bottom (U : Set P) (bottomEnd x) =
      transport.transport.ambient (bottom (U : Set P) x)
  topEnd_point : ∀ x : U,
    top (U : Set P) (topEnd x) =
      transport.transport.ambient (top (U : Set P) x)
  bottomEnd_inverse_point : ∀ x : P,
    bottom (U : Set P) (bottomEnd.symm x) =
      transport.transport.ambient.symm (bottom (U : Set P) x)
  topEnd_inverse_point : ∀ x : U,
    top (U : Set P) (topEnd.symm x) =
      transport.transport.ambient.symm (top (U : Set P) x)
  bottomSublevel_point : ∀ x : {x : P // f0 x ≤ a},
    bottom (U : Set P) (bottomSublevel x).val =
      (transport.transport.map
        (⟨bottom (U : Set P) x.val, by
            change g (bottom (U : Set P) x.val) ≤ a
            rw [hbottom]
            exact x.property⟩ :
          SublevelSpace g a)).val
  topSublevel_point : ∀ x : {x : U // f1 x ≤ a},
    top (U : Set P) (topSublevel x).val =
      (transport.transport.map
        (⟨top (U : Set P) x.val, by
            change g (top (U : Set P) x.val) ≤ a
            rw [htop]
            exact x.property⟩ :
          SublevelSpace g a)).val
  bottomSublevel_inverse_point : ∀ y : {y : P // f0 y ≤ b},
    bottom (U : Set P) (bottomSublevel.symm y).val =
      (transport.transport.map.symm
        (⟨bottom (U : Set P) y.val, by
            change g (bottom (U : Set P) y.val) ≤ b
            rw [hbottom]
            exact y.property⟩ :
          SublevelSpace g b)).val
  topSublevel_inverse_point : ∀ y : {y : U // f1 y ≤ b},
    top (U : Set P) (topSublevel.symm y).val =
      (transport.transport.map.symm
        (⟨top (U : Set P) y.val, by
            change g (top (U : Set P) y.val) ≤ b
            rw [htop]
            exact y.property⟩ :
          SublevelSpace g b)).val
  bottomEnd_fixed : ∀ x : P, f0 x ≤ d → bottomEnd x = x
  topEnd_fixed : ∀ x : U, f1 x ≤ d → topEnd x = x
  bottomEnd_inverse_fixed : ∀ x : P, f0 x ≤ d → bottomEnd.symm x = x
  topEnd_inverse_fixed : ∀ x : U, f1 x ≤ d → topEnd.symm x = x
  bottomSublevel_fixed : ∀ x : {x : P // f0 x ≤ a},
    f0 x.val ≤ d → (bottomSublevel x).val = x.val
  topSublevel_fixed : ∀ x : {x : U // f1 x ≤ a},
    f1 x.val ≤ d → (topSublevel x).val = x.val
  bottomSublevel_inverse_fixed : ∀ y : {y : P // f0 y ≤ b},
    f0 y.val ≤ d → (bottomSublevel.symm y).val = y.val
  topSublevel_inverse_fixed : ∀ y : {y : U // f1 y ≤ b},
    f1 y.val ≤ d → (topSublevel.symm y).val = y.val

/-- CP3: the original-data supplier is invoked ONCE to select the actual
protected regular transport `R`.  The SAME `R` then supplies both original end
maps and both literal original sublevel maps, with all forward, inverse and
fixed formulas.  No desired map, field, flow, trace, regular-product or
preservation certificate is an extra premise. -/
theorem exists_protected_regular_end_transport
    (g : CappedCylinder (U : Set P) → ℝ) (f0 : P → ℝ) (f1 : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f0 x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f1 x)
    (d a b : ℝ) (hda : d < a) (hab : a < b)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f0 x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f0 x)
    (hTreg : ∀ x, f1 x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f1 x) :
    Nonempty (ProtectedRegularEndTransportData U g f0 f1 d a b) := by
  obtain ⟨R⟩ := exists_actual_protected_regular_transport (U := U)
    g f0 f1 hg hsub hbottom htop d a b hda hab hreg hBreg hTreg
  exact ⟨{
    transport := R
    hbottom := hbottom
    htop := htop
    bottomEnd := bottomEndHomeomorph R
    topEnd := topEndHomeomorph R
    bottomSublevel := originalBottomSublevelHomeomorph R hbottom
    topSublevel := originalTopSublevelHomeomorph R htop
    bottomEnd_point := bottomEndHomeomorph_apply R
    topEnd_point := topEndHomeomorph_apply R
    bottomEnd_inverse_point := bottomEndHomeomorph_symm_apply R
    topEnd_inverse_point := topEndHomeomorph_symm_apply R
    bottomSublevel_point := originalBottomSublevelHomeomorph_point R hbottom
    topSublevel_point := originalTopSublevelHomeomorph_point R htop
    bottomSublevel_inverse_point :=
      originalBottomSublevelHomeomorph_symm_point R hbottom
    topSublevel_inverse_point :=
      originalTopSublevelHomeomorph_symm_point R htop
    bottomEnd_fixed := fun x hx => bottomEndHomeomorph_fixed R hbottom hx
    topEnd_fixed := fun x hx => topEndHomeomorph_fixed R htop hx
    bottomEnd_inverse_fixed :=
      fun x hx => bottomEndHomeomorph_symm_fixed R hbottom hx
    topEnd_inverse_fixed :=
      fun x hx => topEndHomeomorph_symm_fixed R htop hx
    bottomSublevel_fixed :=
      fun x hx => originalBottomSublevelHomeomorph_fixed R hbottom x hx
    topSublevel_fixed :=
      fun x hx => originalTopSublevelHomeomorph_fixed R htop x hx
    bottomSublevel_inverse_fixed :=
      fun y hy => originalBottomSublevelHomeomorph_symm_fixed R hbottom y hy
    topSublevel_inverse_fixed :=
      fun y hy => originalTopSublevelHomeomorph_symm_fixed R htop y hy }⟩

end Poincare4D.ProtectedRegularEndTransport
