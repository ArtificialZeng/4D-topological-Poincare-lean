import CompressionSphereTarget
import DifferentialGeometry.Topology.LoopSpace.CircleLiftOrientation

/-!
# CL-ACTUAL-TORUS-COMPRESSION-SPHERE, CP1: the generic compression sphere

For any `tor : C(Circle × Circle, X)`, any cut angle `β` and any cap `F` of the cut circle
(`F(u) = tor(u, β)` on the unit circle), `compressionSphere` is an actual continuous map of the existing
standard sphere `CellBoundary 3`. It is glued from three closed pieces by `liftClosedCover`:
- **bottom cap** `{h ≤ −1/2}`: `F((2/√3)(x + iy))`;
- **cylinder** `{|h| ≤ 1/2}`: `tor((x + iy)/|x + iy|, β · phase(h + 1/2))`;
- **top cap** `{h ≥ 1/2}`: the same `F((2/√3)(x + iy))`.

At the seams `|h| = 1/2`, the cap coordinate IS the unit direction (`capCoord_seam`) and the cylinder angle
is `β` (`cylPhase_seam`). Hence the pieces agree there by the cap law (`seam_value`). The poles `h = ±1` are
interior points of the caps, where the coordinate is `0`.

- `genericCompression_holds`: the exact pointwise equations, including the seams. `cylinder_cover` adds
  that the cylinder covers every torus point, strictly inside the open cylinder off the cut circle.
- `genericFromNull_holds`: a null cut generator `lineLoop tor 1 β 1 0` gives the cap by
  `exists_continuous_closedBall_of_nullhomotopic`, and then the sphere.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CompressionSphere

open Set Metric Topology Function
open DifferentialGeometry.Topology (loopCircle CellBoundary)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open ThreeStageMeridian (lineLoop)
open TorusNeighborhood (unitDir unitDir_smul unitDir_eq)

/-! ### Coordinates -/

theorem continuous_sx : Continuous sx := by unfold sx; fun_prop
theorem continuous_sy : Continuous sy := by unfold sy; fun_prop
theorem continuous_sh : Continuous sh := by unfold sh; fun_prop

theorem sxy_eq (p : CellBoundary 3) : sxy p = (sx p : ℂ) + (sy p : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [sxy]

theorem continuous_sxy : Continuous sxy := by
  have : sxy = fun p => (sx p : ℂ) + (sy p : ℂ) * Complex.I := funext sxy_eq
  rw [this]
  exact (Complex.continuous_ofReal.comp continuous_sx).add
    ((Complex.continuous_ofReal.comp continuous_sy).mul continuous_const)

theorem continuous_capCoord : Continuous capCoord := by
  unfold capCoord
  exact continuous_sxy.const_smul (2 / Real.sqrt 3 : ℝ)

theorem continuous_cylPhase (β : Circle) : Continuous (cylPhase β) :=
  continuous_const.mul (phaseCoordinate.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_sh.add continuous_const)))

theorem sxy_ne_zero {p : CellBoundary 3} (hp : |sh p| ≤ 1 / 2) : sxy p ≠ 0 := by
  intro h
  have h1 := norm_sxy_sq p
  rw [h, norm_zero] at h1
  have : sh p ^ 2 ≤ 1 / 4 := by
    have h0 := abs_nonneg (sh p)
    calc sh p ^ 2 = |sh p| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 hp 2
      _ = 1 / 4 := by norm_num
  nlinarith

theorem cylDir_eq {p : CellBoundary 3} (hp : |sh p| ≤ 1 / 2) : cylDir p = unitDir (sxy p) (sxy_ne_zero hp) := by
  unfold cylDir
  rw [dite_eq_left_of_eq_true (eq_true (sxy_ne_zero hp))]

/-- The pieces of the closed cover. -/
def piece : Fin 3 → Set (CellBoundary 3)
  | 0 => {p | sh p ≤ -1 / 2}
  | 1 => {p | |sh p| ≤ 1 / 2}
  | 2 => {p | 1 / 2 ≤ sh p}

theorem isClosed_piece (i : Fin 3) : IsClosed (piece i) := by
  fin_cases i
  · exact isClosed_le continuous_sh continuous_const
  · exact isClosed_le (continuous_abs.comp continuous_sh) continuous_const
  · exact isClosed_le continuous_const continuous_sh

theorem piece_cover : ⋃ i, piece i = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases h1 : sh p ≤ -1 / 2
  · exact mem_iUnion.mpr ⟨0, h1⟩
  by_cases h2 : 1 / 2 ≤ sh p
  · exact mem_iUnion.mpr ⟨2, h2⟩
  · exact mem_iUnion.mpr ⟨1, show |sh p| ≤ 1 / 2 by rw [abs_le]; constructor <;> linarith⟩

/-- At a seam the cap coordinate is the unit direction. -/
theorem capCoord_seam {p : CellBoundary 3} (hp : |sh p| = 1 / 2) :
    capCoord p = ((unitDir (sxy p) (sxy_ne_zero hp.le) : Circle) : ℂ) := by
  have hs : 0 < 2 / Real.sqrt 3 := div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))
  have hn : ‖capCoord p‖ = 1 := by
    have h2 := norm_capCoord_sq p
    have : sh p ^ 2 = 1 / 4 := by rw [← sq_abs, hp]; norm_num
    rw [this] at h2
    have h3 : ‖capCoord p‖ ^ 2 = 1 := by rw [h2]; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  have hk : 2 / Real.sqrt 3 * ‖sxy p‖ = 1 := by
    rw [← hn, capCoord, norm_smul, Real.norm_of_nonneg hs.le]
  have hne : ‖sxy p‖ ≠ 0 := norm_ne_zero_iff.mpr (sxy_ne_zero hp.le)
  change (2 / Real.sqrt 3 : ℝ) • sxy p = sxy p / (‖sxy p‖ : ℂ)
  rw [Complex.real_smul, eq_div_iff (Complex.ofReal_ne_zero.mpr hne), mul_right_comm, ← Complex.ofReal_mul, hk,
    Complex.ofReal_one, one_mul]

theorem continuous_unitDir_on (A : Set (CellBoundary 3)) (hA : ∀ p ∈ A, |sh p| ≤ 1 / 2) :
    Continuous fun p : A => unitDir (sxy p.1) (sxy_ne_zero (hA p.1 p.2)) := by
  have hz : Continuous fun p : A => sxy p.1 := continuous_sxy.comp continuous_subtype_val
  exact (hz.div (Complex.continuous_ofReal.comp (continuous_norm.comp hz))
    (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sxy_ne_zero (hA p.1 p.2))))).subtype_mk _

theorem cylPhase_seam (β : Circle) {p : CellBoundary 3} (hp : |sh p| = 1 / 2) : cylPhase β p = β := by
  unfold cylPhase
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hp with h | h
  · rw [h, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, phaseCoordinate_real, mul_one, Circle.exp_two_pi, mul_one]
  · rw [h, show (-(1 / 2) + 1 / 2 : ℝ) = 0 by norm_num, phaseCoordinate_real, mul_zero, Circle.exp_zero, mul_one]

section Generic

variable {X : Type} [TopologicalSpace X] (tor : C(Circle × Circle, X)) (β : Circle) (F : C(closedBall (0 : ℂ) 1, X))

/-- The three pieces of the compression sphere. -/
def spherePiece : (i : Fin 3) → C(piece i, X)
  | 0 => ⟨fun p => F ⟨capCoord p.1, capCoord_mem_low p.1 p.2⟩,
      F.continuous.comp ((continuous_capCoord.comp continuous_subtype_val).subtype_mk _)⟩
  | 1 => ⟨fun p => tor (unitDir (sxy p.1) (sxy_ne_zero p.2), cylPhase β p.1),
      tor.continuous.comp ((continuous_unitDir_on _ (fun p hp => hp)).prodMk
        ((continuous_cylPhase β).comp continuous_subtype_val))⟩
  | 2 => ⟨fun p => F ⟨capCoord p.1, capCoord_mem_high p.1 p.2⟩,
      F.continuous.comp ((continuous_capCoord.comp continuous_subtype_val).subtype_mk _)⟩

variable {tor β F}

theorem seam_value (hF : ∀ u : Circle, F (circleInBall u) = tor (u, β)) (x : CellBoundary 3)
    (hx : |sh x| = 1 / 2) (h1 : capCoord x ∈ closedBall (0 : ℂ) 1) :
    F ⟨capCoord x, h1⟩ = tor (unitDir (sxy x) (sxy_ne_zero hx.le), cylPhase β x) := by
  rw [cylPhase_seam β hx, ← hF]
  congr 1
  exact Subtype.ext (capCoord_seam hx)

theorem spherePiece_compatible (hF : ∀ u : Circle, F (circleInBall u) = tor (u, β)) (i j : Fin 3)
    (x : CellBoundary 3) (hi : x ∈ piece i) (hj : x ∈ piece j) :
    spherePiece tor β F i ⟨x, hi⟩ = spherePiece tor β F j ⟨x, hj⟩ := by
  have low : sh x ≤ -1 / 2 → |sh x| ≤ 1 / 2 → |sh x| = 1 / 2 := fun a b => by
    rw [abs_le] at b; rw [abs_of_neg (by linarith)]; linarith
  have high : 1 / 2 ≤ sh x → |sh x| ≤ 1 / 2 → |sh x| = 1 / 2 := fun a b => by
    rw [abs_le] at b; rw [abs_of_pos (by linarith)]; linarith
  fin_cases i <;> fin_cases j
  · rfl
  · exact seam_value hF x (low hi hj) _
  · exfalso; change sh x ≤ -1 / 2 at hi; change 1 / 2 ≤ sh x at hj; linarith
  · exact (seam_value hF x (low hj hi) _).symm
  · rfl
  · exact (seam_value hF x (high hj hi) _).symm
  · exfalso; change 1 / 2 ≤ sh x at hi; change sh x ≤ -1 / 2 at hj; linarith
  · exact seam_value hF x (high hi hj) _
  · rfl

/-- **The compression sphere.** -/
def compressionSphere (hF : ∀ u : Circle, F (circleInBall u) = tor (u, β)) : C(CellBoundary 3, X) :=
  ContinuousMap.liftClosedCover piece (spherePiece tor β F) (spherePiece_compatible hF) piece_cover
    isClosed_piece (locallyFinite_of_finite _)

theorem compressionSphere_piece (hF : ∀ u : Circle, F (circleInBall u) = tor (u, β)) (i : Fin 3) (x : piece i) :
    compressionSphere hF x.1 = spherePiece tor β F i x :=
  ContinuousMap.liftClosedCover_coe (S := piece) (φ := spherePiece tor β F) (hφ := spherePiece_compatible hF)
    (hcov := piece_cover) (hclosed := isClosed_piece) (hfinite := locallyFinite_of_finite _) (i := i) x

end Generic

/-! ### The cylinder covers the torus -/

theorem cylinder_cover (β u w : Circle) :
    ∃ p, |sh p| ≤ 1 / 2 ∧ (w ≠ β → |sh p| < 1 / 2) ∧ cylDir p = u ∧ cylPhase β p = w := by
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := DifferentialGeometry.Topology.exists_lift_mem_Ico (phaseCoordinate.symm (β⁻¹ * w))
  set h := t - 1 / 2 with hh
  have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
  set r := Real.sqrt (1 - h ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    nlinarith
  let q : EuclideanSpace ℝ (Fin 3) := !₂[r * (u : ℂ).re, r * (u : ℂ).im, h]
  have hq : ‖q‖ = 1 := by
    have h2 : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [q, Real.norm_eq_abs, sq_abs]
      simp
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  let p : CellBoundary 3 := ⟨q, hq⟩
  have hsh : sh p = h := by simp [sh, p, q]
  have hsxy : sxy p = r • (u : ℂ) := by
    apply Complex.ext <;> simp [sxy, sx, sy, p, q]
  have habs : |sh p| ≤ 1 / 2 := by rw [hsh, abs_le]; constructor <;> linarith
  refine ⟨p, habs, fun hw => ?_, ?_, ?_⟩
  · rw [hsh, abs_lt]
    have ht0' : t ≠ 0 := by
      intro h0
      apply hw
      have : phaseCoordinate.symm (β⁻¹ * w) = 0 := by rw [← ht, h0]; rfl
      have h3 := congrArg phaseCoordinate this
      rw [Homeomorph.apply_symm_apply] at h3
      have h4 : phaseCoordinate (0 : loopCircle) = 1 := by
        have := phaseCoordinate_real 0
        simpa using this
      rw [h4] at h3
      calc w = β * (β⁻¹ * w) := by group
        _ = β := by rw [h3, mul_one]
    constructor <;> [linarith [lt_of_le_of_ne ht0 (Ne.symm ht0')]; linarith]
  · rw [cylDir_eq habs]
    exact unitDir_eq _ _ r hr0 u hsxy
  · unfold cylPhase
    rw [hsh, hh, sub_add_cancel, ht, Homeomorph.apply_symm_apply]
    group

/-! ### CP1: the generic compression -/

/-- **CP1, generic.** -/
theorem genericCompression_holds : genericCompressionTarget := by
  intro X _ tor β F hF
  refine ⟨compressionSphere hF, hF, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, cylinder_cover β⟩
  · rw [compressionSphere_piece hF 1 ⟨p, hp⟩, cylDir_eq hp]
    rfl
  · exact compressionSphere_piece hF 0 ⟨p, hp⟩
  · exact compressionSphere_piece hF 2 ⟨p, hp⟩

/-- **CP1, from a null cut generator.** The cap comes from `exists_continuous_closedBall_of_nullhomotopic`. -/
theorem genericFromNull_holds : genericFromNullTarget := by
  intro X _ tor β hnull
  let ψ : C(sphere (0 : ℂ) 1, loopCircle) :=
    ⟨fun z => phaseCoordinate.symm (ThreeStageMeridian.sphereCircle z),
      phaseCoordinate.symm.continuous.comp ThreeStageMeridian.continuous_sphereCircle⟩
  have hg : ((lineLoop tor 1 β 1 0).comp ψ).Nullhomotopic := hnull.comp_left ψ
  obtain ⟨F, hF⟩ := DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic hg
  have hbd : ∀ u : Circle, F (circleInBall u) = tor (u, β) := by
    intro u
    have h := congrArg (fun g => g ⟨(u : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u)⟩) hF
    change F (circleInBall u) = tor (1 * phaseCoordinate (phaseCoordinate.symm _) ^ (1 : ℤ),
      β * phaseCoordinate (phaseCoordinate.symm _) ^ (0 : ℤ)) at h
    rw [Homeomorph.apply_symm_apply, zpow_one, zpow_zero, one_mul, mul_one] at h
    exact h
  obtain ⟨S, hS⟩ := genericCompression_holds X tor β F hbd
  exact ⟨F, S, hS⟩

end Poincare4D.CompressionSphere
