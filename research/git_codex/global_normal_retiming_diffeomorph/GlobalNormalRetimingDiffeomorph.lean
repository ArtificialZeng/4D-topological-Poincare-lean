import GlobalNormalRetimingControl
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

/-!
The normed local-inverse conversion and joint-inverse gluing below adapt the
actual proofs in HeightNormalBlockInverse and WholeSplicedTubePartialDiffeomorph
to the scalar-normal plane. The derivative equivalence has the explicit
triangular inverse; no derivative-invertibility or inverse certificate is a
terminal input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.GlobalNormalRetimingDiffeomorph

/-- Expansion of a genuine linear scalar form in the two coordinate directions. -/
theorem plane_linear_expansion (L : Plane →L[ℝ] ℝ) (z : Plane) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    L z = L (z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ))) := congrArg L hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The triangular derivative (a*u+b*v,v), with actual inverse
((s-b*v)/a,v). Its nonzero diagonal entry is proved at each source point. -/
def normalBlockEquiv (L : Plane →L[ℝ] ℝ) (ha : L (1, 0) ≠ 0) : Plane ≃L[ℝ] Plane where
  toFun z := (L z, z.2)
  invFun w := ((w.1 - L (0, 1) * w.2) / L (1, 0), w.2)
  left_inv z := by
    apply Prod.ext
    · change (L z - L (0, 1) * z.2) / L (1, 0) = z.1
      rw [plane_linear_expansion]
      field_simp [ha]
      ring
    · rfl
  right_inv w := by
    apply Prod.ext
    · change L ((w.1 - L (0, 1) * w.2) / L (1, 0), w.2) = w.1
      rw [plane_linear_expansion]
      dsimp only
      field_simp [ha]
      ring
    · rfl
  map_add' z w := by
    exact Prod.ext (L.map_add z w) rfl
  map_smul' c z := by
    exact Prod.ext (L.map_smul c z) rfl
  continuous_toFun := L.continuous.prodMk continuous_snd
  continuous_invFun :=
    ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const _).prodMk continuous_snd

/-- Preserve the exact maps and domains of the actual normed local inverse. -/
def planePartialDiffeomorphOfNormed (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := he.contMDiffOn
  contMDiffOn_invFun := hi.contMDiffOn

/-- A genuine inverse-function-theorem chart at any point with positive time
partial derivative, restricted to the same given open source. -/
theorem exists_local_normal_retiming_coordinates
    (k : Plane → ℝ) (hk : ContDiff ℝ ∞ k)
    {S : Set Plane} (hS : IsOpen S) (x : Plane) (hx : x ∈ S)
    (hfirst : fderiv ℝ k x (1, 0) ≠ 0) :
    ∃ P : PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞,
      x ∈ P.source ∧ P.source ⊆ S ∧ ∀ z, P z = normalRetiming k z := by
  let L : Plane →L[ℝ] ℝ := fderiv ℝ k x
  let A : Plane ≃L[ℝ] Plane := normalBlockEquiv L hfirst
  have hG : ContDiff ℝ ∞ (normalRetiming k) := hk.prodMk contDiff_snd
  have hDG : HasFDerivAt (normalRetiming k) (A : Plane →L[ℝ] Plane) x :=
    (hk.differentiable (by simp) x).hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  obtain ⟨e, hxe, heS, he, hi, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hG.contDiffOn hS hx hDG
  exact ⟨planePartialDiffeomorphOfNormed e he hi, hxe, heS, heq⟩

/-- The same actual injective map has one smooth inverse on its entire image.
This is the scalar-plane adaptation of the established joint chart assembly. -/
theorem exists_joint_plane_partial_diffeomorph
    {G : Plane → Plane} (hG : ContDiff ℝ ∞ G)
    {S : Set Plane} (hS : IsOpen S) (hInj : InjOn G S)
    (hloc : ∀ x ∈ S,
      ∃ P : PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞,
        x ∈ P.source ∧ P.source ⊆ S ∧ ∀ z, P z = G z) :
    ∃ P : PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞,
      P.source = S ∧ P.target = G '' S ∧ ∀ z, P z = G z := by
  let e : PartialEquiv Plane Plane := hInj.toPartialEquiv G S
  have htarget : IsOpen (G '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨P, hxP, hPS, heq⟩ := hloc x hx
    have hyP : G x ∈ P.target := by
      rw [← heq x]
      exact P.toPartialEquiv.map_source hxP
    apply Filter.mem_of_superset (P.open_target.mem_nhds hyP)
    intro z hz
    refine ⟨P.symm z, hPS (P.toPartialEquiv.map_target hz), ?_⟩
    rw [← heq]
    exact P.toPartialEquiv.right_inv hz
  have hinv : ContMDiffOn PlaneModel PlaneModel ∞ e.symm e.target := by
    intro y hy
    change y ∈ G '' S at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨P, hxP, hPS, heq⟩ := hloc x hx
    have hyP : G x ∈ P.target := by
      rw [← heq x]
      exact P.toPartialEquiv.map_source hxP
    have hinveq : ∀ z ∈ P.target, e.symm z = P.symm z := by
      intro z hz
      have hmem : P.symm z ∈ e.source := hPS (P.toPartialEquiv.map_target hz)
      have hright : G (P.symm z) = z := by
        rw [← heq]
        exact P.toPartialEquiv.right_inv hz
      calc
        e.symm z = e.symm (G (P.symm z)) := congrArg e.symm hright.symm
        _ = P.symm z := e.left_inv hmem
    have hgerm : e.symm =ᶠ[𝓝 (G x)] P.symm :=
      Filter.eventually_of_mem (P.open_target.mem_nhds hyP) hinveq
    have hlocalSmooth := P.symm.contMDiffOn.contMDiffAt (P.open_target.mem_nhds hyP)
    exact (hlocalSmooth.congr_of_eventuallyEq hgerm).contMDiffWithinAt
  let P : PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞ :=
    { toPartialEquiv := e
      open_source := hS
      open_target := htarget
      contMDiffOn_toFun := hG.contMDiff.contMDiffOn
      contMDiffOn_invFun := hinv }
  exact ⟨P, rfl, rfl, fun _ => rfl⟩

/-- One actual smooth partial diffeomorphism on an entire expanded time-normal
rectangle is internally constructed from global smoothness and the exact
axis identity alone. Its total forward function is the original retiming. -/
theorem exists_global_normal_retiming_diffeomorph
    (k : Plane → ℝ) (hk : ContDiff ℝ ∞ k)
    (haxis : ∀ t, k (t, 0) = t) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ P : PartialDiffeomorph PlaneModel PlaneModel Plane Plane ∞,
        P.source = Ioo (-1 : ℝ) 2 ×ˢ Ioo (-δ) δ ∧
        P.target = (fun z : Plane => (k z, z.2)) '' (Ioo (-1 : ℝ) 2 ×ˢ Ioo (-δ) δ) ∧
        ∀ z, P z = (k z, z.2) := by
  obtain ⟨δ, hδ, hpositive, _, hInj⟩ := exists_positive_injective_open_rectangle k hk haxis
  have hG : ContDiff ℝ ∞ (normalRetiming k) := hk.prodMk contDiff_snd
  obtain ⟨P, hsource, htarget, hformula⟩ := exists_joint_plane_partial_diffeomorph hG
    (openRetimingRectangle_isOpen δ) hInj (fun x hx =>
      exists_local_normal_retiming_coordinates k hk (openRetimingRectangle_isOpen δ) x hx
        (ne_of_gt (hpositive x.1 ⟨hx.1.1.le, hx.1.2.le⟩ x.2 (abs_lt.mpr hx.2).le)))
  exact ⟨δ, hδ, P, hsource, htarget, hformula⟩

end Poincare4D.GlobalNormalRetimingDiffeomorph
