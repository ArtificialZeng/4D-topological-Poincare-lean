import SurgeryInput

/-!
# CL-ACTUAL-TORUS-COMPRESSION-SPHERE: frozen targets

Source: Freedman 1982 Lemma 4.2, p. 388 (`research/sources/freedman1982.txt` lines 1313–1320). The proof
reads "use a null homotopy of one generator of τ to surgery τ into an immersed sphere". This scope
produces the CONTINUOUS first step: the compression of the actual interior torus into a map of `S²`.
- the torus is cut along the circle `u ↦ τ(u, β)`, at a chosen constant angular marking `β : Circle`;
- the cut cylinder, swept by the second angle, is retained pointwise;
- TWO copies of ONE cap `F` of the cut circle are glued on.

No immersion, orientation, smoothness or algebraic dual is claimed.

**The sphere.** `S² = CellBoundary 3`, the existing standard unit sphere of `EuclideanSpace ℝ (Fin 3)`,
with coordinates `(x, y, h)`.
- **Cylinder `|h| ≤ 1/2`.** Here `x + iy ≠ 0`. The point goes to `τ(u, β · phase(h + 1/2))` with
  `u = (x + iy)/|x + iy|`. Since `phase(0) = phase(1) = 1`, both seams lie on the cut circle `τ(·, β)`.
- **Caps `h ≤ −1/2` and `h ≥ 1/2`.** The point goes to `F((2/√3)(x + iy))`, with the same `F` on both.
  The cap coordinate lies in the closed unit disk, and on the unit circle at the seams.

**Frozen statements.**
- `IsCompressionSphere tor β F S`: the boundary law of `F` together with the exact pointwise cylinder,
  bottom-cap and top-cap equations, seams and poles included. It also requires the cylinder to cover
  every torus point `(u, w)`, strictly inside the open cylinder when `w ≠ β`. So a later surface meeting
  the torus once can keep that point by choosing `β` away from it.
- `genericCompressionTarget`: for every `tor : C(Circle × Circle, X)` and every cap `F` of the cut circle,
  such an `S` exists.
- `genericFromNullTarget`: if the cut generator `lineLoop tor 1 β 1 0` is null, a cap `F` and such an `S`
  exist.
- `actualCompressionTarget`: for the ORIGINAL `T`, `NoTerminalVertices T`, `v`, `j` and every `β`, the cap is
  derived INTERNALLY from the proved all-loop π₁-zero of the SAME actual `innerTorPoint`. `F` and `S`
  are continuous into the actual `ThreeStageLowSpineComplement T`, and the open cylinder is mapped
  injectively. So `S` is not a constant sphere.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CompressionSphere

open Set Metric Topology
open DifferentialGeometry.Topology (loopCircle CellBoundary)
open FiniteOuterTorusTwist (phaseCoordinate)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian (lineLoop ThreeStageLowSpineComplement)
open TorusNeighborhood (innerTorPoint unitDir)

/-- The coordinates `(x, y, h)` of a point of the standard sphere. -/
def sx (p : CellBoundary 3) : ℝ := p.1 0
def sy (p : CellBoundary 3) : ℝ := p.1 1
def sh (p : CellBoundary 3) : ℝ := p.1 2

/-- The horizontal complex coordinate `x + iy`. -/
def sxy (p : CellBoundary 3) : ℂ := ⟨sx p, sy p⟩

theorem sphere_eq (p : CellBoundary 3) : sx p ^ 2 + sy p ^ 2 + sh p ^ 2 = 1 := by
  have h := p.2
  have h2 : ‖p.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact h2

theorem norm_sxy_sq (p : CellBoundary 3) : ‖sxy p‖ ^ 2 = 1 - sh p ^ 2 := by
  rw [Complex.sq_norm, sxy, Complex.normSq_mk]
  have := sphere_eq p
  nlinarith

/-- The cap coordinate `(2/√3)(x + iy)`. -/
def capCoord (p : CellBoundary 3) : ℂ := (2 / Real.sqrt 3 : ℝ) • sxy p

theorem norm_capCoord_sq (p : CellBoundary 3) : ‖capCoord p‖ ^ 2 = 4 / 3 * (1 - sh p ^ 2) := by
  rw [capCoord, norm_smul, mul_pow, norm_sxy_sq, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem capCoord_mem (p : CellBoundary 3) (hp : 1 / 2 ≤ |sh p|) : capCoord p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  have h2 : ‖capCoord p‖ ^ 2 ≤ 1 := by
    rw [norm_capCoord_sq]
    have : 1 / 4 ≤ sh p ^ 2 := by
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ |sh p| ^ 2 := pow_le_pow_left₀ h0 hp 2
        _ = sh p ^ 2 := sq_abs _
    linarith
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem capCoord_mem_low (p : CellBoundary 3) (hp : sh p ≤ -1 / 2) : capCoord p ∈ closedBall (0 : ℂ) 1 :=
  capCoord_mem p (by rw [abs_of_neg (by linarith)]; linarith)

theorem capCoord_mem_high (p : CellBoundary 3) (hp : 1 / 2 ≤ sh p) : capCoord p ∈ closedBall (0 : ℂ) 1 :=
  capCoord_mem p (by rw [abs_of_pos (by linarith)]; exact hp)

/-- The cylinder direction `u = (x + iy)/|x + iy|` (and `1` at the poles, where it is never used). -/
def cylDir (p : CellBoundary 3) : Circle := if h : sxy p ≠ 0 then unitDir (sxy p) h else 1

/-- The cylinder angle `β · phase(h + 1/2)`. -/
def cylPhase (β : Circle) (p : CellBoundary 3) : Circle := β * phaseCoordinate ((sh p + 1 / 2 : ℝ) : loopCircle)

/-- A point of the unit circle as a point of the closed unit disk. -/
def circleInBall (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩

/-- **The exact compression-sphere equations.** -/
def IsCompressionSphere {X : Type*} (tor : Circle × Circle → X) (β : Circle) (F : closedBall (0 : ℂ) 1 → X)
    (S : CellBoundary 3 → X) : Prop :=
  (∀ u : Circle, F (circleInBall u) = tor (u, β)) ∧
  (∀ p, |sh p| ≤ 1 / 2 → S p = tor (cylDir p, cylPhase β p)) ∧
  (∀ p (hp : sh p ≤ -1 / 2), S p = F ⟨capCoord p, capCoord_mem_low p hp⟩) ∧
  (∀ p (hp : 1 / 2 ≤ sh p), S p = F ⟨capCoord p, capCoord_mem_high p hp⟩) ∧
  (∀ u w : Circle, ∃ p, |sh p| ≤ 1 / 2 ∧ (w ≠ β → |sh p| < 1 / 2) ∧ cylDir p = u ∧ cylPhase β p = w)

/-- **CP1, generic compression (frozen).** -/
def genericCompressionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (tor : C(Circle × Circle, X)) (β : Circle) (F : C(closedBall (0 : ℂ) 1, X)),
    (∀ u : Circle, F (circleInBall u) = tor (u, β)) → ∃ S : C(CellBoundary 3, X), IsCompressionSphere tor β F S

/-- **CP1, generic compression from a null cut generator (frozen).** -/
def genericFromNullTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (tor : C(Circle × Circle, X)) (β : Circle),
    (lineLoop tor 1 β 1 0).Nullhomotopic →
      ∃ F : C(closedBall (0 : ℂ) 1, X), ∃ S : C(CellBoundary 3, X), IsCompressionSphere tor β F S

/-- **CP2, the actual compression sphere (frozen).** -/
def actualCompressionTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ F : C(closedBall (0 : ℂ) 1, ThreeStageLowSpineComplement T),
        ∃ S : C(CellBoundary 3, ThreeStageLowSpineComplement T),
          IsCompressionSphere (innerTorPoint T v j) β (fun z => (F z).val) (fun p => (S p).val) ∧
          ∀ p q, |sh p| < 1 / 2 → |sh q| < 1 / 2 → S p = S q → p = q

end Poincare4D.CompressionSphere

#print Poincare4D.CompressionSphere.IsCompressionSphere
#print Poincare4D.CompressionSphere.genericCompressionTarget
#print Poincare4D.CompressionSphere.genericFromNullTarget
#print Poincare4D.CompressionSphere.actualCompressionTarget
