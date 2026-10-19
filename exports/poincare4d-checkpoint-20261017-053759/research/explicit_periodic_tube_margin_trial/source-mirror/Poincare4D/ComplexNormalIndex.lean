import Poincare4D.ComplexNormalCoordinates
import DifferentialGeometry.Topology.LocalDegree.FiniteHomotopy
import DifferentialGeometry.Topology.LocalDegree.Determinant

/-! Generic relative index invariance for continuous complex normal fields
with finitely many regular zeros. Only the endpoint fields need regular finite
zero sets; no regularity or finiteness during a boundary homotopy is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ComplexNormalIndex
open Set Metric Topology
open scoped unitInterval

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

theorem euclidean_boundary_nonzero {r : ℝ} {f : ℂ → ℂ}
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    ∀ x ∈ sphere (0 : E) r, euclideanMap f x ≠ 0 := by
  intro x hx hz
  have hx' : coordinates.symm x ∈ sphere 0 r := by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hx
  exact hb _ hx' ((euclideanMap_eq_zero_iff f x).mp hz)

theorem euclidean_eqOn_sphere {r : ℝ} {f g : ℂ → ℂ}
    (hfg : EqOn f g (sphere 0 r)) :
    EqOn (euclideanMap f) (euclideanMap g) (sphere 0 r) := by
  intro x hx
  change coordinates (f (coordinates.symm x)) = coordinates (g (coordinates.symm x))
  apply congrArg coordinates
  apply hfg
  simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hx

theorem normalIndex_eq_euclidean_localDegrees {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 r)) (hfinite : (zeroSet r f).Finite)
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (hd : ∀ z ∈ zeroSet r f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    normalIndex r f = ∑ᶠ p : euclideanZeroSet r f,
      DifferentialGeometry.LocalDegree.euclideanLocalDegree (euclideanMap f) p.val
        (DifferentialGeometry.LocalDegree.isolatedZero_of_finite_closedBall_zeroSet
          (continuousOn_euclideanMap hf) (euclideanZeroSet_finite hfinite)
          (euclidean_boundary_nonzero hb) p.property.1 p.property.2) := by
  rw [normalIndex_eq_euclidean_sum]
  apply finsum_congr
  intro p
  have hp : coordinates.symm p.val ∈ zeroSet r f :=
    ((zeroSetEquiv r f).symm p).property
  have hde : DifferentiableAt ℝ (euclideanMap f) p.val := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      differentiableAt_euclideanMap (hd _ hp)
  have hdete : (fderiv ℝ (euclideanMap f) p.val).toLinearMap.det ≠ 0 := by
    have h := det_fderiv_euclideanMap f (coordinates.symm p.val)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]
    exact hdet _ hp
  exact (DifferentialGeometry.LocalDegree.euclideanLocalDegree_eq_sign_det_fderiv
    _ hde hdete).symm

theorem normalIndex_eq_of_eqOn_sphere {r : ℝ} {f g : ℂ → ℂ}
    (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hg : ContinuousOn g (closedBall 0 r))
    (hfinitef : (zeroSet r f).Finite) (hfiniteg : (zeroSet r g).Finite)
    (hbf : ∀ z ∈ sphere 0 r, f z ≠ 0) (hbg : ∀ z ∈ sphere 0 r, g z ≠ 0)
    (hdf : ∀ z ∈ zeroSet r f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet r g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet r g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (hfg : EqOn f g (sphere 0 r)) : normalIndex r f = normalIndex r g := by
  rw [normalIndex_eq_euclidean_localDegrees hf hfinitef hbf hdf hdetf,
    normalIndex_eq_euclidean_localDegrees hg hfiniteg hbg hdg hdetg]
  exact DifferentialGeometry.LocalDegree.finsum_localDegrees_eq_of_eqOn_sphere
    (d := 1) (a := 0) hr
    (continuousOn_euclideanMap hf) (continuousOn_euclideanMap hg)
    (euclideanZeroSet_finite hfinitef) (euclideanZeroSet_finite hfiniteg)
    (euclidean_boundary_nonzero hbf) (euclidean_boundary_nonzero hbg)
    (euclidean_eqOn_sphere hfg)

def boundaryCoordinates (r : ℝ) (x : sphere (0 : E) r) : sphere (0 : ℂ) r :=
  ⟨coordinates.symm x.val, by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using x.property⟩

theorem continuous_boundaryCoordinates (r : ℝ) : Continuous (boundaryCoordinates r) :=
  (coordinates.symm.continuous.comp continuous_subtype_val).subtype_mk _

def boundaryHomotopyCoordinates (r : ℝ) (H : C(I × sphere (0 : ℂ) r, ℂ)) :
    C(I × sphere (0 : E) r, E) :=
  ⟨fun q => coordinates (H (q.1, boundaryCoordinates r q.2)),
    coordinates.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk ((continuous_boundaryCoordinates r).comp continuous_snd)))⟩

theorem normalIndex_eq_of_boundaryHomotopy {r : ℝ} {f g : ℂ → ℂ}
    (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hg : ContinuousOn g (closedBall 0 r))
    (hfinitef : (zeroSet r f).Finite) (hfiniteg : (zeroSet r g).Finite)
    (hbf : ∀ z ∈ sphere 0 r, f z ≠ 0) (hbg : ∀ z ∈ sphere 0 r, g z ≠ 0)
    (hdf : ∀ z ∈ zeroSet r f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet r g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet r g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (H : C(I × sphere (0 : ℂ) r, ℂ)) (hH : ∀ q, H q ≠ 0)
    (h₀ : ∀ z : sphere (0 : ℂ) r, H (0, z) = f z.val)
    (h₁ : ∀ z : sphere (0 : ℂ) r, H (1, z) = g z.val) :
    normalIndex r f = normalIndex r g := by
  rw [normalIndex_eq_euclidean_localDegrees hf hfinitef hbf hdf hdetf,
    normalIndex_eq_euclidean_localDegrees hg hfiniteg hbg hdg hdetg]
  apply DifferentialGeometry.LocalDegree.finsum_localDegrees_eq_of_boundaryHomotopy
    (d := 1) (a := 0) hr
    (continuousOn_euclideanMap hf) (continuousOn_euclideanMap hg)
    (euclideanZeroSet_finite hfinitef) (euclideanZeroSet_finite hfiniteg)
    (euclidean_boundary_nonzero hbf) (euclidean_boundary_nonzero hbg)
    (boundaryHomotopyCoordinates r H)
  · intro q hz
    exact hH _ (coordinates.map_eq_zero_iff.mp hz)
  · intro x
    exact congrArg coordinates (h₀ (boundaryCoordinates r x))
  · intro x
    exact congrArg coordinates (h₁ (boundaryCoordinates r x))

end Poincare4D.ComplexNormalIndex
