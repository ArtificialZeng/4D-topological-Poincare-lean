import FilledCapCoordinates

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)

/-- The same positive-cone map extends over the whole filled cap by its
normalized negative disk coordinates. -/
def capTransport (j : PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k)) :
    (filledCap hk ε) ≃ₜ (filledCap hk ε) :=
  (filledCapHomeomorph hk ε hε).trans
    (((Homeomorph.refl (NegativeDisk k)).prodCongr j).trans (filledCapHomeomorph hk ε hε).symm)

def capPositive (z : filledCap hk ε) : PositiveCoordinates (n-k) :=
  (posPart hk z.1.1,⟨z.1.2,z.2.1⟩)

theorem capTransport_positive (j : PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k))
    (z : filledCap hk ε) : capPositive hk ε (capTransport hk ε hε j z)=j (capPositive hk ε z) := by
  apply Prod.ext
  · exact posPart_recombine hk _ _
  · rfl

theorem filled_mem_rectangular_iff (R h : ℝ) (z : filledCap hk ε) :
    z.1∈rectangularCap hk ε R h ↔
      ‖(capPositive hk ε z).1‖≤R ∧ ((capPositive hk ε z).2:ℝ)≤h := by
  constructor
  · intro hz
    exact ⟨hz.2.2.1,hz.2.1⟩
  · intro hz
    exact ⟨z.2.1,hz.2,hz.1,z.2.2⟩

theorem filled_mem_ellipsoid_iff (r : ℝ) (z : filledCap hk ε) :
    z.1∈halfEllipsoid hk ε r ↔
      ‖(capPositive hk ε z).1‖^2+2*((capPositive hk ε z).2:ℝ)≤r^2 := by
  constructor
  · intro hz
    exact hz.2.1
  · intro hz
    exact ⟨z.2.1,hz,z.2.2⟩

/-- The generic subtype nesting equivalence keeps the literal ambient point
unchanged. -/
def withinClosedSet {X : Type*} [TopologicalSpace X] (A B : Set X) (hAB : A⊆B) :
    A ≃ₜ {z : B // z.1∈A} where
  toFun z := ⟨⟨z.1,hAB z.2⟩,z.2⟩
  invFun z := ⟨z.1.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Genuine relative cap comparison, consuming only the independent explicit
positive-cone rectangle/ellipsoid homeomorphism. -/
def rectangularCapHomeomorph (R h r : ℝ)
    (j : PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k))
    (hj : ∀w, (‖(j w).1‖^2+2*((j w).2:ℝ)≤r^2) ↔
      (‖w.1‖≤R ∧ (w.2:ℝ)≤h)) :
    (rectangularCap hk ε R h) ≃ₜ (halfEllipsoid hk ε r) :=
  (withinClosedSet (rectangularCap hk ε R h) (filledCap hk ε)
    (fun _ hz => ⟨hz.1,hz.2.2.2⟩)).trans
    (((capTransport hk ε hε j).subtype (fun z => by
      rw [filled_mem_rectangular_iff hk ε R h z,
        filled_mem_ellipsoid_iff hk ε r (capTransport hk ε hε j z),capTransport_positive]
      exact (hj (capPositive hk ε z)).symm)).trans
      (withinClosedSet (halfEllipsoid hk ε r) (filledCap hk ε)
        (fun _ hz => ⟨hz.1,hz.2.2⟩)).symm)

/-- The literal original lower attaching level, parameterized by its
negative unit direction and physical positive cone. -/
def boundaryLower (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) : lowerCone hk c ε :=
  lowerFromCoordinates hk c ε hε (u,(w,0))

def boundaryCap (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) : filledCap hk ε :=
  capFromCoordinates hk ε hε (⟨u.1,u.2.le⟩,w)

theorem boundary_lower_cap (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    (boundaryLower hk c ε hε u w).1=(boundaryCap hk ε hε u w).1 := by
  apply Prod.ext
  · change recombine hk (Real.sqrt (2*ε+‖w.1‖^2+2*(w.2:ℝ)+(0:ℝ)) • u.1) w.1 =
      recombine hk (Real.sqrt (2*ε+‖w.1‖^2+2*(w.2:ℝ)) • u.1) w.1
    rw [add_zero]
  · rfl

theorem capTransport_boundary (j : PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k))
    (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    capTransport hk ε hε j (boundaryCap hk ε hε u w)=boundaryCap hk ε hε u (j w) := by
  change capFromCoordinates hk ε hε
    (((Homeomorph.refl (NegativeDisk k)).prodCongr j)
      (capToCoordinates hk ε hε (capFromCoordinates hk ε hε (⟨u.1,u.2.le⟩,w))))=_
  rw [capTo_from]
  rfl

variable (J : unitInterval → PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k))
variable (hJ : Continuous (fun z : unitInterval × PositiveCoordinates (n-k) => J z.1 z.2))
variable (hJi : Continuous (fun z : unitInterval × PositiveCoordinates (n-k) => (J z.1).symm z.2))
variable (D : ℝ)

theorem lowerDepthHomeomorph_boundary (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    lowerDepthHomeomorph J hJ hJi D hk c ε hε (boundaryLower hk c ε hε u w)=
      boundaryLower hk c ε hε u (J 1 w) := by
  change lowerFromCoordinates hk c ε hε
    (depthCoordinateHomeomorph J hJ hJi D
      (lowerToCoordinates hk c ε hε (lowerFromCoordinates hk c ε hε (u,(w,0)))))=_
  rw [lowerTo_from]
  change lowerFromCoordinates hk c ε hε (u,(J (depthParameter D 0) w,0))=_
  rw [depthParameter_zero]
  rfl

/-- Exact compatibility of the two independently explicit maps on every
point of the actual attaching level. This is the gluing equation, not a
setwise identification assumed from the desired global comparison. -/
theorem lower_cap_gluing (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    (lowerDepthHomeomorph J hJ hJi D hk c ε hε (boundaryLower hk c ε hε u w)).1 =
      (capTransport hk ε hε (J 1) (boundaryCap hk ε hε u w)).1 := by
  rw [lowerDepthHomeomorph_boundary hk c ε hε J hJ hJi D,
    capTransport_boundary hk ε hε]
  exact boundary_lower_cap hk c ε hε u (J 1 w)

end Poincare4D.EndRoundingSameCut
