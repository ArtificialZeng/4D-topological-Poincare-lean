import OriginalReferenceRawTarget
import ReferenceCapConsumer
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# CL-ACTUAL-SIGNED-REFERENCE-CAPS: proofs

Proves the three frozen targets of `OriginalReferenceCapsTarget` / `OriginalReferenceRawTarget` (frozen spec
`3e1ceea7f`, freeze commit `2b8c59692`).

1. **Homogeneous sphere maps** (`hsm`). A positively homogeneous homeomorphism `F` of `E3` acts on `S²` by
   `p ↦ F p / ‖F p‖`, with inverse from `F⁻¹`. This covers linear maps and the TOPOLOGICAL cone map
   `coneHomeo (x, z) = (x, 3z/2 − ‖x‖)`, which is not smooth on the axis.
2. **The gnomonic chart** `gno v = (v, 1/2)/‖(v, 1/2)‖` of the open upper hemisphere, with inverse
   `gnoInv p = (p₀, p₁)/(2 p₂)`.
   - `diag(B, 1)` acts as `B` in this chart (`block_gno`).
   - The fixed reference caps are LITERALLY `cylinderCap w = gno w` (`cylinderCap_eq_gno`, from `cylBall` on its
     bottom face) and `coneCap N = hsm coneHomeo (gno N)` (`coneCap_eq`, from `coneBall` on its sloped face).
3. **Contraction** (`exists_chart_contraction`). The WHOLE closed `c`-disk of a chart target goes radially onto an
   arbitrarily small `ε`-disk. This is the SignedBelt family with `A = id`, through the DG compact isotopy with fixed
   `{0}`; the whole track lies in the original `c`-disk.
4. **Germ comparison** (`exists_germ_gno`). For an arbitrary smooth chart `χ : U → T` with inverse `ι`:
   - reflect `ι 0` to the pole and read the chart as `τ = gnoInv ∘ O ∘ ι`;
   - `τ` has the smooth two-sided local inverse `χ ∘ O⁻¹ ∘ gno`, so `Dτ(0)` is invertible with inverse `Lm`;
   - the nonlinear part `Lm ∘ τ − id` is cut off (`exists_small_cutoff_smul`, Lipschitz `1/2`) and integrated into
     a genuine diffeomorphism (`exists_correction_family`);
   - the result is glued through the gnomonic chart.
   The homeomorphism `O`, then `diag(Lm, 1)`, then the glued correction takes `ι v` to `gno v` for EVERY small `v`.
   No Schoenflies-type statement is assumed.
5. **Cap transfer** (`exists_cap_gno`): contraction in the ORIGINAL chart, the germ comparison, then the
   projective rescaling `diag(ε⁻¹, ε⁻¹, 1)`. It gives `K (ι (c • w)) = gno w` on the WHOLE closed unit disk.
   - It is instantiated for `ξ` (`exists_cap_xi`) and for `R` on the open domain `D` (`exists_cap_R`).
   - `K₃` is followed by the cone map.
6. **Source handles** (`exists_cone_handle`, `exists_swapped_cone_handle`): the reused cone extension over the
   WHOLE `StandardHandle 3 2`, and its factor-swapped form over `StandardHandle 2 3`.
7. **Adapter** (`actualSignedReferenceCapsTarget_holds`):
   - the ALREADY PROVED signed normalization (not redone);
   - the whole `R.target` disk from the SAME overlap/correction/germ laws (`overlap_R_target`, the
     HandleReparam zero-fibre derivation).
8. **Raw** (`signedReferencePairRawTarget_holds`): ONE replay of `signedBeltRawTarget_holds`. The caps are inserted
   in the SAME N5 branch for the SAME `ξ, R, ell, e₂`.

These are SOURCE homeomorphisms. They are not ambient isotopies of `W`, and they are not smooth at the cone centre
or on the cone axis. N5, remote-cell protection and the relative adjunction remain explicit and are not produced.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualSignedReferenceCapProof
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSmoothMorseNormalProducts (E2 E3)
open Poincare4D.Geometric23Cancellation
open Poincare4D.Geometric23Cancellation.ReferencePair (mk3 mk2 mk3_0 mk3_1 mk3_2 mk2_0 mk2_1 mk3_eta mk2_eta)
open Poincare4D.ActualMarkedAttachingHandleReparam (sphereOf)

theorem sphere_ne (p : CellBoundary 3) : (p : E3) ≠ 0 := by
  intro h
  have h1 : ‖(p : E3)‖ = 1 := p.2
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem sphereOf_coe (x : E3) (hx : x ≠ 0) : (sphereOf x hx : E3) = ‖x‖⁻¹ • x := rfl

theorem sphereOf_eq_of {x : E3} (hx : x ≠ 0) {p : CellBoundary 3} {c : ℝ} (hc : 0 < c)
    (h : x = c • (p : E3)) : sphereOf x hx = p := by
  apply Subtype.ext
  show ‖x‖⁻¹ • x = (p : E3)
  have h1 : ‖(p : E3)‖ = 1 := p.2
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hc, h1, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem sphereOf_eq_sphereOf {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) (h : x = c • y) :
    sphereOf x hx = sphereOf y hy := by
  apply Subtype.ext
  show ‖x‖⁻¹ • x = ‖y‖⁻¹ • y
  subst h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

theorem continuous_sphereOf_comp {α : Type*} [TopologicalSpace α] {f : α → E3} (hf : Continuous f)
    (hne : ∀ a, f a ≠ 0) : Continuous (fun a => sphereOf (f a) (hne a)) :=
  ((hf.norm.inv₀ (fun a => norm_ne_zero_iff.mpr (hne a))).smul hf).subtype_mk _

/-! ## Positively homogeneous homeomorphisms act on the sphere -/

section Homog
variable (F : E3 ≃ₜ E3) (hF : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c • F x)
include hF

theorem homog_zero : F 0 = 0 := by
  have h := hF 2 (by norm_num) 0
  rw [smul_zero, two_smul] at h
  -- `F 0 = F 0 + F 0`
  have h' : F 0 + F 0 - F 0 = F 0 - F 0 := by rw [← h]
  rwa [add_sub_cancel_right, sub_self] at h'

theorem homog_ne {x : E3} (hx : x ≠ 0) : F x ≠ 0 := by
  intro h
  apply hx
  apply F.injective
  rw [h, homog_zero F hF]

theorem homog_symm : ∀ c : ℝ, 0 < c → ∀ y, F.symm (c • y) = c • F.symm y := by
  intro c hc y
  apply F.injective
  rw [F.apply_symm_apply, hF c hc, F.apply_symm_apply]

/-- The sphere map `p ↦ F p / ‖F p‖` of a positively homogeneous homeomorphism. -/
def hsm : CellBoundary 3 ≃ₜ CellBoundary 3 where
  toFun p := sphereOf (F p) (homog_ne F hF (sphere_ne p))
  invFun q := sphereOf (F.symm q) (homog_ne F.symm (homog_symm F hF) (sphere_ne q))
  left_inv p := by
    apply sphereOf_eq_of _ (inv_pos.mpr (norm_pos_iff.mpr (homog_ne F hF (sphere_ne p))))
    show F.symm (‖F p‖⁻¹ • F p) = _
    rw [homog_symm F hF _ (inv_pos.mpr (norm_pos_iff.mpr (homog_ne F hF (sphere_ne p)))), F.symm_apply_apply]
  right_inv q := by
    apply sphereOf_eq_of _ (inv_pos.mpr (norm_pos_iff.mpr (homog_ne F.symm (homog_symm F hF) (sphere_ne q))))
    show F (‖F.symm q‖⁻¹ • F.symm q) = _
    rw [hF _ (inv_pos.mpr (norm_pos_iff.mpr (homog_ne F.symm (homog_symm F hF) (sphere_ne q)))),
      F.apply_symm_apply]
  continuous_toFun := continuous_sphereOf_comp (F.continuous.comp continuous_subtype_val) _
  continuous_invFun := continuous_sphereOf_comp (F.symm.continuous.comp continuous_subtype_val) _

theorem hsm_sphereOf {x : E3} (hx : x ≠ 0) :
    hsm F hF (sphereOf x hx) = sphereOf (F x) (homog_ne F hF hx) := by
  exact sphereOf_eq_sphereOf (homog_ne F hF (sphere_ne (sphereOf x hx))) (homog_ne F hF hx)
    (inv_pos.mpr (norm_pos_iff.mpr hx)) (hF _ (inv_pos.mpr (norm_pos_iff.mpr hx)) x)

theorem hsm_coe (p : CellBoundary 3) : (hsm F hF p : E3) = ‖F p‖⁻¹ • F p := rfl

end Homog

/-! ## The gnomonic chart of the upper hemisphere -/

def gnoVec (v : E2) : E3 := mk3 (v 0) (v 1) (1/2)

theorem gnoVec_ne (v : E2) : gnoVec v ≠ 0 := by
  intro h
  have := congrArg (fun y : E3 => y 2) h
  simp [gnoVec] at this

/-- The gnomonic chart inverse `v ↦ (v, 1/2)/‖(v, 1/2)‖`. -/
def gno (v : E2) : CellBoundary 3 := sphereOf (gnoVec v) (gnoVec_ne v)

/-- The gnomonic chart `p ↦ (p₀, p₁)/(2 p₂)`. -/
def gnoInv (p : E3) : E2 := (2 * p 2)⁻¹ • mk2 (p 0) (p 1)

def upper : Set (CellBoundary 3) := {p | 0 < (p : E3) 2}

theorem continuous_coord3 (i : Fin 3) : Continuous (fun x : E3 => x i) := by fun_prop

theorem isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const ((continuous_coord3 2).comp continuous_subtype_val)

theorem gno_coe (v : E2) : (gno v : E3) = ‖gnoVec v‖⁻¹ • gnoVec v := rfl

theorem gno_mem_upper (v : E2) : gno v ∈ upper := by
  show 0 < (‖gnoVec v‖⁻¹ • gnoVec v) 2
  rw [PiLp.smul_apply, smul_eq_mul, show (gnoVec v) 2 = 1/2 from mk3_2 _ _ _]
  have h : 0 < ‖gnoVec v‖ := norm_pos_iff.mpr (gnoVec_ne v)
  positivity

theorem gnoInv_gno (v : E2) : gnoInv (gno v) = v := by
  rw [gno_coe]
  set n := ‖gnoVec v‖ with hn
  have h : n ≠ 0 := norm_ne_zero_iff.mpr (gnoVec_ne v)
  ext i
  fin_cases i
  · simp [gnoInv, gnoVec]
    field_simp
  · simp [gnoInv, gnoVec]
    field_simp

theorem gno_gnoInv {p : CellBoundary 3} (hp : p ∈ upper) : gno (gnoInv p) = p := by
  have hp' : 0 < (p : E3) 2 := hp
  have hp0 : (p : E3) 2 ≠ 0 := hp'.ne'
  apply sphereOf_eq_of _ (inv_pos.mpr (by positivity : 0 < 2 * (p : E3) 2))
  ext i
  fin_cases i
  · simp [gnoInv, gnoVec]
  · simp [gnoInv, gnoVec]
  · simp [gnoInv, gnoVec]
    field_simp

theorem continuous_gno : Continuous gno := by
  apply continuous_sphereOf_comp
  unfold gnoVec mk3
  fun_prop


theorem sphereOf_congr {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) : sphereOf x hx = sphereOf y hy := by
  subst h; rfl

/-! ## The topological cone reparametrization `(x, z) ↦ (x, 3z/2 − ‖x‖)` -/

open Poincare4D.Geometric23Cancellation.ReferencePair (planar planar_smul planar_mk3 continuous_planar)

def coneLift (x : E3) : E3 := mk3 (x 0) (x 1) (3/2 * x 2 - planar x)

def coneDrop (y : E3) : E3 := mk3 (y 0) (y 1) (2/3 * (y 2 + planar y))

theorem planar_mk3' (a b c : ℝ) : planar (mk3 a b c) = planar (mk3 a b 0) := by
  simp [planar]

def coneHomeo : E3 ≃ₜ E3 where
  toFun := coneLift
  invFun := coneDrop
  left_inv x := by
    have hp : planar (coneLift x) = planar x := by simp [coneLift, planar]
    ext i
    fin_cases i
    · simp [coneDrop, coneLift]
    · simp [coneDrop, coneLift]
    · simp only [coneDrop, hp]
      simp only [coneLift, Fin.reduceFinMk, Fin.isValue, mk3_2]
      ring
  right_inv y := by
    have hp : planar (coneDrop y) = planar y := by simp [coneDrop, planar]
    ext i
    fin_cases i
    · simp [coneDrop, coneLift]
    · simp [coneDrop, coneLift]
    · simp only [coneLift, hp]
      simp only [coneDrop, Fin.reduceFinMk, Fin.isValue, mk3_2]
      ring
  continuous_toFun := by
    have := continuous_planar
    unfold coneLift mk3; fun_prop
  continuous_invFun := by
    have := continuous_planar
    unfold coneDrop mk3; fun_prop

theorem coneHomeo_homog : ∀ c : ℝ, 0 < c → ∀ x, coneHomeo (c • x) = c • coneHomeo x := by
  intro c hc x
  show coneLift (c • x) = c • coneLift x
  have hp := planar_smul hc.le x
  ext i
  fin_cases i
  · simp [coneLift]
  · simp [coneLift]
  · simp only [coneLift, hp]
    simp [mk3_2]
    ring

/-! ## Linear block maps `diag(B, 1)` -/

def blockFun (a b c d : ℝ) (x : E3) : E3 := mk3 (a * x 0 + b * x 1) (c * x 0 + d * x 1) (x 2)

theorem continuous_blockFun (a b c d : ℝ) : Continuous (blockFun a b c d) := by
  unfold blockFun mk3; fun_prop

theorem inv_aux0 (a b c d x y : ℝ) (hΔ : a * d - b * c ≠ 0) :
    d / (a*d - b*c) * (a * x + b * y) + -b / (a*d - b*c) * (c * x + d * y) = x := by
  rw [show d / (a*d - b*c) * (a * x + b * y) + -b / (a*d - b*c) * (c * x + d * y) =
    (a*d - b*c) * x / (a*d - b*c) by ring, mul_div_cancel_left₀ x hΔ]

theorem inv_aux1 (a b c d x y : ℝ) (hΔ : a * d - b * c ≠ 0) :
    -c / (a*d - b*c) * (a * x + b * y) + a / (a*d - b*c) * (c * x + d * y) = y := by
  rw [show -c / (a*d - b*c) * (a * x + b * y) + a / (a*d - b*c) * (c * x + d * y) =
    (a*d - b*c) * y / (a*d - b*c) by ring, mul_div_cancel_left₀ y hΔ]

theorem inv_aux0' (a b c d x y : ℝ) (hΔ : a * d - b * c ≠ 0) :
    a * (d / (a*d - b*c) * x + -b / (a*d - b*c) * y) + b * (-c / (a*d - b*c) * x + a / (a*d - b*c) * y) = x := by
  rw [show a * (d / (a*d - b*c) * x + -b / (a*d - b*c) * y) + b * (-c / (a*d - b*c) * x + a / (a*d - b*c) * y) =
    (a*d - b*c) * x / (a*d - b*c) by ring, mul_div_cancel_left₀ x hΔ]

theorem inv_aux1' (a b c d x y : ℝ) (hΔ : a * d - b * c ≠ 0) :
    c * (d / (a*d - b*c) * x + -b / (a*d - b*c) * y) + d * (-c / (a*d - b*c) * x + a / (a*d - b*c) * y) = y := by
  rw [show c * (d / (a*d - b*c) * x + -b / (a*d - b*c) * y) + d * (-c / (a*d - b*c) * x + a / (a*d - b*c) * y) =
    (a*d - b*c) * y / (a*d - b*c) by ring, mul_div_cancel_left₀ y hΔ]

theorem blockFun_inv (a b c d : ℝ) (hΔ : a * d - b * c ≠ 0) (x : E3) :
    blockFun (d / (a*d - b*c)) (-b / (a*d - b*c)) (-c / (a*d - b*c)) (a / (a*d - b*c)) (blockFun a b c d x) = x := by
  ext i
  fin_cases i
  · simp only [blockFun, Fin.reduceFinMk, Fin.isValue, mk3_0, mk3_1, mk3_2]
    exact inv_aux0 a b c d _ _ hΔ
  · simp only [blockFun, Fin.reduceFinMk, Fin.isValue, mk3_0, mk3_1, mk3_2]
    exact inv_aux1 a b c d _ _ hΔ
  · simp [blockFun]

theorem blockFun_inv' (a b c d : ℝ) (hΔ : a * d - b * c ≠ 0) (x : E3) :
    blockFun a b c d (blockFun (d / (a*d - b*c)) (-b / (a*d - b*c)) (-c / (a*d - b*c)) (a / (a*d - b*c)) x) = x := by
  ext i
  fin_cases i
  · simp only [blockFun, Fin.reduceFinMk, Fin.isValue, mk3_0, mk3_1, mk3_2]
    exact inv_aux0' a b c d _ _ hΔ
  · simp only [blockFun, Fin.reduceFinMk, Fin.isValue, mk3_0, mk3_1, mk3_2]
    exact inv_aux1' a b c d _ _ hΔ
  · simp [blockFun]

def blockHomeo (a b c d : ℝ) (hΔ : a * d - b * c ≠ 0) : E3 ≃ₜ E3 where
  toFun := blockFun a b c d
  invFun := blockFun (d / (a*d - b*c)) (-b / (a*d - b*c)) (-c / (a*d - b*c)) (a / (a*d - b*c))
  left_inv := blockFun_inv a b c d hΔ
  right_inv := blockFun_inv' a b c d hΔ
  continuous_toFun := continuous_blockFun a b c d
  continuous_invFun := continuous_blockFun _ _ _ _

theorem blockHomeo_homog (a b c d : ℝ) (hΔ : a * d - b * c ≠ 0) :
    ∀ k : ℝ, 0 < k → ∀ x, blockHomeo a b c d hΔ (k • x) = k • blockHomeo a b c d hΔ x := by
  intro k _ x
  show blockFun a b c d (k • x) = k • blockFun a b c d x
  ext i
  fin_cases i
  · simp [blockFun]
    ring
  · simp [blockFun]
    ring
  · simp [blockFun]

/-- **Projective intertwining.** In the gnomonic chart, `diag(B, 1)` acts as `B`. -/
theorem block_gno (a b c d : ℝ) (hΔ : a * d - b * c ≠ 0) (v : E2) :
    hsm (blockHomeo a b c d hΔ) (blockHomeo_homog a b c d hΔ) (gno v) =
      gno (mk2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)) := by
  rw [gno, hsm_sphereOf]
  apply sphereOf_congr
  show blockFun a b c d (gnoVec v) = gnoVec _
  simp [blockFun, gnoVec]

/-! ## The two literal fixed caps -/

theorem cylinderCap_eq_gno (w : ClosedCell 2) : ActualSignedReferencePairNextSpec.cylinderCap w = gno w := by
  symm
  have hy : ReferencePair.ιcyl ((0:ℝ), (w : E2)) = gnoVec w := by simp [ReferencePair.ιcyl, gnoVec]
  have hn : 0 < ‖gnoVec w‖ := norm_pos_iff.mpr (gnoVec_ne w)
  have hγ : 0 < ReferencePair.γcyl (gnoVec w) :=
    lt_of_lt_of_le (by positivity) (ReferencePair.γcyl_lower _)
  apply sphereOf_eq_of _ (div_pos hn hγ)
  show gnoVec w = (‖gnoVec w‖ / ReferencePair.γcyl (gnoVec w)) •
    ReferencePair.radialFwd ReferencePair.γcyl (ReferencePair.ιcyl ((0:ℝ), (w : E2)))
  rw [hy, ReferencePair.radialFwd, smul_smul, div_mul_div_comm, mul_comm ‖gnoVec w‖,
    div_self (by positivity), one_smul]

theorem coneCap_eq (N : ClosedCell 2) :
    ActualSignedReferencePairNextSpec.coneCap N = hsm coneHomeo coneHomeo_homog (gno N) := by
  rw [gno, hsm_sphereOf]
  symm
  have hne := homog_ne coneHomeo coneHomeo_homog (gnoVec_ne N)
  have hy : ReferencePair.ιcone ((N : E2), 1 - ‖(N : E2)‖) = coneHomeo (gnoVec N) := by
    show _ = coneLift (gnoVec N)
    have hp : planar (gnoVec N) = ‖(N : E2)‖ := planar_mk3 _ _
    rw [coneLift, hp]
    simp only [ReferencePair.ιcone, gnoVec, mk3_0, mk3_1, mk3_2]
    congr 1
    ring
  have hn : 0 < ‖coneHomeo (gnoVec N)‖ := norm_pos_iff.mpr hne
  have hγ : 0 < ReferencePair.γcone (coneHomeo (gnoVec N)) :=
    lt_of_lt_of_le (by positivity) (ReferencePair.γcone_lower _)
  apply sphereOf_eq_of _ (div_pos hn hγ)
  show coneHomeo (gnoVec N) = (‖coneHomeo (gnoVec N)‖ / ReferencePair.γcone (coneHomeo (gnoVec N))) •
    ReferencePair.radialFwd ReferencePair.γcone (ReferencePair.ιcone ((N : E2), 1 - ‖(N : E2)‖))
  rw [hy, ReferencePair.radialFwd, smul_smul, div_mul_div_comm, mul_comm ‖coneHomeo (gnoVec N)‖,
    div_self (by positivity), one_smul]


/-! ## Gluing a compactly supported planar homeomorphism through the gnomonic chart -/

open Poincare4D.ActualMarkedAttachingHandleReparam (exists_homeomorph_glue) in
theorem exists_gno_glue (g : E2 ≃ₜ E2) {K : Set E2} (hK : IsCompact K) (hg : ∀ y ∉ K, g y = y) :
    ∃ G : CellBoundary 3 ≃ₜ CellBoundary 3, ∀ v : E2, G (gno v) = gno (g v) := by
  have hχ : ContinuousOn (fun p : CellBoundary 3 => gnoInv (p : E3)) upper := by
    have h1 : ContinuousOn (fun p : CellBoundary 3 => (2 * (p : E3) 2)⁻¹) upper := by
      apply ContinuousOn.inv₀ ((continuous_const.mul ((continuous_coord3 2).comp continuous_subtype_val)).continuousOn)
      intro p hp
      have hp' : 0 < (p : E3) 2 := hp
      exact (mul_pos two_pos hp').ne'
    have h2 : Continuous (fun p : CellBoundary 3 => mk2 ((p : E3) 0) ((p : E3) 1)) := by
      unfold mk2; fun_prop
    exact h1.smul h2.continuousOn
  obtain ⟨G, hG, -, -, -, -⟩ := exists_homeomorph_glue isOpen_upper isOpen_univ (fun p : CellBoundary 3 => gnoInv p) gno
    hχ continuous_gno.continuousOn (fun _ _ => mem_univ _) (fun v _ => gno_mem_upper v)
    (fun p hp => gno_gnoInv hp) (fun v _ => gnoInv_gno v) g hK (subset_univ _) hg
  refine ⟨G, fun v => ?_⟩
  rw [hG _ (gno_mem_upper v)]
  exact congrArg (fun u => gno (g u)) (gnoInv_gno v)

/-! ## Radial contraction inside an arbitrary chart target -/

open Poincare4D.ActualSignedBeltDiskProof (famPD famFun famFun_early famFun_late famFun_time_zero famFun_time_one
  famFun_zero_vec famInv_famFun famInv_zero_vec famDet famDet_pos ctr ctr_bounds stime stime_mem pathMap
  continuous_pathMap) in
/-- **Contraction.** The WHOLE closed `c`-disk of a chart target is moved radially onto an arbitrarily small
`ε`-disk by a homeomorphism with compact support in the target. The track stays in the original `c`-disk. -/
theorem exists_chart_contraction {T : Set E2} (hT : IsOpen T) {c : ℝ} (hc : 0 < c)
    (hcT : closedBall (0 : E2) c ⊆ T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ρ ∧ ε ≤ c ∧ ∃ (g : E2 ≃ₜ E2) (S : Set E2), IsCompact S ∧ S ⊆ T ∧
      (∀ y ∉ S, g y = y) ∧ ∀ w : E2, ‖w‖ ≤ 1 → g (c • w) = ε • w := by
  let A : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
  have hAdet : 0 < LinearMap.det (A : E2 →ₗ[ℝ] E2) := by
    rw [show (A : E2 →ₗ[ℝ] E2) = LinearMap.id from rfl, LinearMap.det_id]; exact one_pos
  set K₀ : Set E2 := closedBall (0 : E2) c with hK₀
  have hK₀c : IsCompact K₀ := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK₀c).exists_bound_of_continuousOn (continuous_pathMap A).continuousOn
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set δ : ℝ := min (1 / 2) (min (c / (2 * (M' + 1))) (ρ / (2 * c))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδM : δ * M' < c := by
    have h1 : δ ≤ c / (2 * (M' + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : c / (2 * (M' + 1)) * M' < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    calc δ * M' ≤ c / (2 * (M' + 1)) * M' := mul_le_mul_of_nonneg_right h1 hM'0
      _ < c := h2
  have hδρ : δ * c < ρ := by
    have h1 : δ ≤ ρ / (2 * c) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * c ≤ ρ / (2 * c) * c := mul_le_mul_of_nonneg_right h1 hc.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  have hpos : ∀ t, famDet A δ t ≠ 0 := fun t => (famDet_pos A hAdet hδ0 hδ1 t).ne'
  -- the WHOLE compact track lies in the original closed `c`-disk
  have himage : famPD A δ hpos '' (Icc (0:ℝ) 1 ×ˢ K₀) ⊆ univ ×ˢ T := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    show famFun A δ t v ∈ T
    apply hcT
    rw [mem_closedBall_zero_iff]
    have hv' : ‖v‖ ≤ c := mem_closedBall_zero_iff.mp hv
    rcases le_total t (1 / 2) with htl | htl
    · rw [famFun_early A δ htl, norm_smul, Real.norm_eq_abs]
      obtain ⟨hc1, hc2⟩ := ctr_bounds hδ0 hδ1 t
      rw [abs_of_pos (lt_of_lt_of_le hδ0 hc1)]
      calc ctr δ t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
        _ ≤ c := by rw [one_mul]; exact hv'
    · rw [famFun_late A δ htl, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      have hb : ‖pathMap A (stime t) v‖ ≤ M := hM (stime t, v) ⟨stime_mem t, hv⟩
      calc δ * ‖pathMap A (stime t) v‖ ≤ δ * M' :=
            mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) hδ0.le
        _ ≤ c := hδM.le
  have hfixed : ∀ z ∈ (famPD A δ hpos).source, z.2 ∈ ({0} : Set E2) → (famPD A δ hpos z).2 = z.2 := by
    rintro ⟨t, v⟩ _ hv
    have hv0 : v = 0 := hv
    subst hv0
    exact famFun_zero_vec A δ t
  have hreflect : ∀ z ∈ (famPD A δ hpos).source, (famPD A δ hpos z).2 ∈ ({0} : Set E2) →
      z.2 ∈ ({0} : Set E2) := by
    rintro ⟨t, v⟩ _ hv
    have hv0 : famFun A δ t v = 0 := hv
    show v = 0
    rw [← famInv_famFun A δ (hpos t) v, hv0, famInv_zero_vec]
  obtain ⟨V, -, hKV, -, Φ, -, -, -, hΦtrack, -, S, hSc, hSO, hSfix⟩ :=
    PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed (famPD A δ hpos)
      (fun z _ => rfl) hfixed hreflect hK₀c (subset_univ _) hT himage
  have hΦ1 : ∀ x ∈ K₀, Φ 1 x = δ • A x := by
    intro x hx
    have h := hΦtrack 1 ⟨zero_le_one, le_rfl⟩ x (hKV hx)
    have h0 : (famPD A δ hpos (0, x)).2 = x := famFun_time_zero A δ x
    have h1 : (famPD A δ hpos (1, x)).2 = δ • A x := famFun_time_one A δ x
    rw [h0, h1] at h
    exact h
  refine ⟨δ * c, mul_pos hδ0 hc, hδρ, ?_, (Φ 1).toHomeomorph, S, hSc, hSO, fun y hy => (hSfix 1).1 hy, ?_⟩
  · calc δ * c ≤ 1 * c := mul_le_mul_of_nonneg_right hδ1 hc.le
      _ = c := one_mul c
  · intro w hw
    have hmem : c • w ∈ K₀ := by
      rw [hK₀, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      calc c * ‖w‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hw hc.le
        _ = c := mul_one c
    show Φ 1 (c • w) = _
    rw [hΦ1 _ hmem]
    show δ • (c • w) = (δ * c) • w
    rw [smul_smul]


/-! ## Smooth maps into the canonical sphere -/

theorem equalSet_codRestrict_smooth {X M E H F G : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace G M]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    {S T : Set X} (h : S = T) [ChartedSpace H T]
    (f : M → X) (hS : ∀ x, f x ∈ S)
    (hT : ContMDiff J I ∞ (Set.codRestrict f T (fun x => h ▸ hS x))) :
    let _ := ActualSmoothMorseNormalProducts.equalSetChartedSpace (H:=H) h
    ContMDiff J I ∞ (Set.codRestrict f S hS) := by
  subst T
  exact hT

theorem contMDiff_to_cellBoundary3 {f : E2 → CellBoundary 3} (hf : ContDiff ℝ ∞ (fun u => (f u : E3))) :
    ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ f := by
  have h1 : ∀ u, (f u : E3) ∈ sphere (0:E3) 1 := fun u => by
    rw [mem_sphere_zero_iff_norm]; exact (f u).2
  have h2 : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (Set.codRestrict (fun u => (f u : E3)) (sphere (0:E3) 1) h1) :=
    hf.contMDiff.codRestrict_sphere h1
  exact equalSet_codRestrict_smooth 𝓘(ℝ,E2) 𝓘(ℝ,E2) ActualSmoothMorseNormalProducts.cellBoundary3_set_eq_sphere
    (fun u => (f u : E3)) (fun u => (f u).2) h2

/-! ## Smooth coordinate formulas -/

theorem mk3_eq_sum (a b c : ℝ) : mk3 a b c = a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

theorem contDiff_mk3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => mk3 (f x) (g x) (h x)) := by
  simp only [mk3_eq_sum]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

theorem mk2_bridge (a b : ℝ) : mk2 a b = Poincare4D.ActualSignedBeltDiskProof.mk2 a b := by
  ext i
  fin_cases i <;> simp

theorem contDiffOn_mk2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ} {s : Set F}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => mk2 (f x) (g x)) s := by
  have h : (fun x => mk2 (f x) (g x)) = fun x => f x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g x • EuclideanSpace.single 1 1 := funext fun x => by
    rw [mk2_bridge]; exact Poincare4D.ActualSignedBeltDiskProof.mk2_eq _ _
  rw [h]
  exact (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)

theorem contDiff_coord3 (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiffOn_gnoInv_comp {s : Set E2} {F : E2 → E3} (hF : ContDiffOn ℝ ∞ F s)
    (hpos : ∀ v ∈ s, (F v) 2 ≠ 0) : ContDiffOn ℝ ∞ (fun v => gnoInv (F v)) s := by
  have c (i : Fin 3) : ContDiffOn ℝ ∞ (fun v => (F v) i) s := (contDiff_coord3 i).comp_contDiffOn hF
  have hinv : ContDiffOn ℝ ∞ (fun v => (2 * (F v) 2)⁻¹) s :=
    (contDiffOn_const.mul (c 2)).inv (fun v hv => mul_ne_zero two_ne_zero (hpos v hv))
  exact hinv.smul (contDiffOn_mk2 (c 0) (c 1))

theorem contDiff_gnoVec : ContDiff ℝ ∞ gnoVec :=
  contDiff_mk3 (Poincare4D.ActualSignedBeltDiskProof.contDiff_coord 0)
    (Poincare4D.ActualSignedBeltDiskProof.contDiff_coord 1) contDiff_const

theorem contDiff_gno_coe : ContDiff ℝ ∞ (fun v : E2 => (gno v : E3)) := by
  show ContDiff ℝ ∞ (fun v : E2 => ‖gnoVec v‖⁻¹ • gnoVec v)
  have hn : ContDiff ℝ ∞ (fun v : E2 => ‖gnoVec v‖) := contDiff_gnoVec.norm ℝ gnoVec_ne
  exact (hn.inv (fun v => norm_ne_zero_iff.mpr (gnoVec_ne v))).smul contDiff_gnoVec

/-! ## The north pole and the reflection onto it -/

def pole : E3 := mk3 0 0 1

theorem norm_pole : ‖pole‖ = 1 := by
  rw [ReferencePair.norm3]; simp [pole]

theorem gno_zero_coe : (gno 0 : E3) = pole := by
  have h := gno_gnoInv (p := ⟨pole, norm_pole⟩) (by show 0 < pole 2; simp [pole])
  have h0 : gnoInv pole = 0 := by
    ext i; fin_cases i <;> simp [gnoInv, pole]
  rw [show ((⟨pole, norm_pole⟩ : CellBoundary 3) : E3) = pole from rfl, h0] at h
  rw [h]


/-! ## The germ step: any smooth chart agrees with the gnomonic chart near `0`, after a homeomorphism -/

open Poincare4D.ActualRelativeMarkedNormalCorrection (exists_small_cutoff_smul exists_correction_family) in
open Poincare4D.ActualSignedBeltDiskProof (ent clm_apply_eq det_eq_ent) in
set_option maxHeartbeats 4000000 in
/-- **Germ comparison.** For an arbitrary smooth chart `χ : U → T` with inverse `ι`, there is a homeomorphism of
`S²` taking `ι v` to the gnomonic point `gno v` for EVERY small `v`. It is built from the reflection of `ι 0` to the
pole, the projective action of the inverse derivative, and an actual cut-off correction of the nonlinear part,
glued through the gnomonic chart. -/
theorem exists_germ_gno {T : Set E2} (hT : IsOpen T) {U : Set (CellBoundary 3)} (hU : IsOpen U)
    (χ : CellBoundary 3 → E2) (ι : E2 → CellBoundary 3)
    (hιT : MapsTo ι T U) (hιχ : ∀ x ∈ U, ι (χ x) = x) (hχι : ∀ y ∈ T, χ (ι y) = y)
    (hιs : ContDiffOn ℝ ∞ (fun v => (ι v : E3)) T) (hχs : ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ χ U)
    (h0T : (0:E2) ∈ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ball (0:E2) ρ ⊆ T ∧
      ∃ K : CellBoundary 3 ≃ₜ CellBoundary 3, ∀ v : E2, ‖v‖ < ρ → K (ι v) = gno v := by
  set p₀ : CellBoundary 3 := ι 0 with hp₀
  -- the reflection of `p₀` onto the pole
  let O : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((p₀ : E3) - pole))ᗮ.reflection
  have hOp : O (p₀ : E3) = pole :=
    Submodule.reflection_sub (by rw [norm_pole]; exact p₀.2)
  have hOhom : ∀ c : ℝ, 0 < c → ∀ x, O.toHomeomorph (c • x) = c • O.toHomeomorph x :=
    fun c _ x => O.map_smul c x
  let Os := hsm O.toHomeomorph hOhom
  have hOs : ∀ p, (Os p : E3) = O p := by
    intro p
    show ‖O (p : E3)‖⁻¹ • O (p : E3) = O p
    rw [O.norm_map, show ‖(p : E3)‖ = 1 from p.2, inv_one, one_smul]
  have hOss : ∀ p, (Os.symm p : E3) = O.symm p := by
    intro p
    show ‖O.symm (p : E3)‖⁻¹ • O.symm (p : E3) = O.symm p
    rw [O.symm.norm_map, show ‖(p : E3)‖ = 1 from p.2, inv_one, one_smul]
  -- the chart read in gnomonic coordinates, and its smooth left/right inverse
  let τ : E2 → E2 := fun v => gnoInv (O (ι v : E3))
  let Uτ : Set E2 := T ∩ (fun v => (O (ι v : E3)) 2) ⁻¹' Ioi 0
  have hOι : ContDiffOn ℝ ∞ (fun v => O (ι v : E3)) T :=
    O.toContinuousLinearEquiv.contDiff.comp_contDiffOn hιs
  have hUτ : IsOpen Uτ :=
    (((contDiff_coord3 2).comp_contDiffOn hOι).continuousOn).isOpen_inter_preimage hT isOpen_Ioi
  have hUτT : Uτ ⊆ T := inter_subset_left
  have hτs : ContDiffOn ℝ ∞ τ Uτ :=
    contDiffOn_gnoInv_comp (hOι.mono hUτT) (fun v hv => (show 0 < (O (ι v : E3)) 2 from hv.2).ne')
  have h0U : (0:E2) ∈ Uτ := ⟨h0T, show 0 < (O (ι 0 : E3)) 2 by rw [← hp₀, hOp]; simp [pole]⟩
  have hτ0 : τ 0 = 0 := by
    show gnoInv (O (ι 0 : E3)) = 0
    rw [← hp₀, hOp]
    ext i; fin_cases i <;> simp [gnoInv, pole]
  have hgnoτ : ∀ v ∈ Uτ, gno (τ v) = Os (ι v) := by
    intro v hv
    have hup : Os (ι v) ∈ upper := by
      show 0 < (Os (ι v) : E3) 2
      rw [hOs]; exact hv.2
    have h := gno_gnoInv hup
    rw [hOs] at h
    exact h
  let ψ : E2 → CellBoundary 3 := fun u => Os.symm (gno u)
  have hψs : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ ψ := by
    apply contMDiff_to_cellBoundary3
    have he : (fun u => (ψ u : E3)) = fun u => O.symm (gno u : E3) := funext fun u => hOss _
    rw [he]
    exact O.symm.toContinuousLinearEquiv.contDiff.comp contDiff_gno_coe
  have hψ0 : ψ 0 = p₀ := by
    apply Subtype.ext
    show (Os.symm (gno 0) : E3) = p₀
    rw [hOss, gno_zero_coe, ← hOp, O.symm_apply_apply]
  have hp₀U : p₀ ∈ U := hιT h0T
  let lam : E2 → E2 := fun u => χ (ψ u)
  have hlam0 : lam 0 = 0 := by
    show χ (ψ 0) = 0
    rw [hψ0, hp₀]; exact hχι 0 h0T
  have hlamd : DifferentiableAt ℝ lam 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ χ (ψ 0) := by
      rw [hψ0]; exact hχs.contMDiffAt (hU.mem_nhds hp₀U)
    have h2 := h1.comp 0 hψs.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)
  have hτd : DifferentiableAt ℝ τ 0 := (hτs.contDiffAt (hUτ.mem_nhds h0U)).differentiableAt (by simp)
  -- `lam ∘ τ = id` near `0` and `τ ∘ lam = id` near `0`
  have hlt : ∀ v ∈ Uτ, lam (τ v) = v := by
    intro v hv
    show χ (Os.symm (gno (τ v))) = v
    rw [hgnoτ v hv, Os.symm_apply_apply]
    exact hχι v (hUτT hv)
  have hWo : IsOpen (ψ ⁻¹' U) := hU.preimage hψs.continuous
  have h0W : (0:E2) ∈ ψ ⁻¹' U := by show ψ 0 ∈ U; rw [hψ0]; exact hp₀U
  have htl : ∀ u ∈ ψ ⁻¹' U, τ (lam u) = u := by
    intro u hu
    show gnoInv (O (ι (χ (ψ u)) : E3)) = u
    rw [hιχ _ hu, ← hOs]
    show gnoInv (Os (Os.symm (gno u)) : E3) = u
    rw [Os.apply_symm_apply, gnoInv_gno]
  set Lτ := fderiv ℝ τ 0 with hLτ
  set Lm := fderiv ℝ lam 0 with hLm
  have hτd' : HasFDerivAt τ Lτ 0 := hτd.hasFDerivAt
  have hcomp1 : Lm.comp Lτ = ContinuousLinearMap.id ℝ E2 := by
    have hl : HasFDerivAt lam Lm (τ 0) := by rw [hτ0]; exact hlamd.hasFDerivAt
    have h1 : HasFDerivAt (id : E2 → E2) (Lm.comp Lτ) 0 := by
      apply (hl.comp 0 hτd').congr_of_eventuallyEq
      filter_upwards [hUτ.mem_nhds h0U] with v hv
      exact (hlt v hv).symm
    exact h1.unique (hasFDerivAt_id 0)
  have hcomp2 : Lτ.comp Lm = ContinuousLinearMap.id ℝ E2 := by
    have ht : HasFDerivAt τ Lτ (lam 0) := by rw [hlam0]; exact hτd'
    have h1 : HasFDerivAt (id : E2 → E2) (Lτ.comp Lm) 0 := by
      apply (ht.comp 0 hlamd.hasFDerivAt).congr_of_eventuallyEq
      filter_upwards [hWo.mem_nhds h0W] with u hu
      exact (htl u hu).symm
    exact h1.unique (hasFDerivAt_id 0)
  have hdet : LinearMap.det (Lm : E2 →ₗ[ℝ] E2) ≠ 0 := by
    intro h0
    have h := congrArg (fun L : E2 →L[ℝ] E2 => LinearMap.det (L : E2 →ₗ[ℝ] E2)) hcomp1
    have e : ((Lm.comp Lτ : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = (Lm : E2 →ₗ[ℝ] E2) ∘ₗ (Lτ : E2 →ₗ[ℝ] E2) := rfl
    have e2 : ((ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = LinearMap.id := rfl
    simp only [e, e2, LinearMap.det_comp, LinearMap.det_id, h0, zero_mul] at h
    exact zero_ne_one h
  have hΔ : ent Lm 0 0 * ent Lm 1 1 - ent Lm 0 1 * ent Lm 1 0 ≠ 0 := by rw [← det_eq_ent]; exact hdet
  -- the projective action of `Lm = (Dτ 0)⁻¹`
  let Bs := hsm (blockHomeo _ _ _ _ hΔ) (blockHomeo_homog _ _ _ _ hΔ)
  have hB : ∀ v, Bs (gno v) = gno (Lm v) := by
    intro v
    rw [block_gno, clm_apply_eq Lm v, mk2_bridge]
  -- the actual cut-off correction of the nonlinear part `Lm ∘ τ - id`
  let f : E2 → E2 := fun v => Lm (τ v) - v
  have hfs : ContDiffOn ℝ ∞ f Uτ := (Lm.contDiff.comp_contDiffOn hτs).sub contDiffOn_id
  have hf0 : f 0 = 0 := by
    show Lm (τ 0) - 0 = 0
    rw [hτ0, map_zero, sub_zero]
  have hdf0 : fderiv ℝ f 0 = 0 := by
    have h : HasFDerivAt f (Lm.comp Lτ - ContinuousLinearMap.id ℝ E2) 0 :=
      (Lm.hasFDerivAt.comp 0 hτd').sub (hasFDerivAt_id 0)
    rw [h.fderiv, hcomp1, sub_self]
  obtain ⟨ψc, r, hr, -, hBr, hψout, hψone, hgs, -, -, hglip⟩ :=
    exists_small_cutoff_smul hUτ h0U hfs hf0 hdf0 (1/2) (by norm_num)
  obtain ⟨D, -, -, hD⟩ := exists_correction_family hgs hglip
  have hD1 : ∀ x, D 1 x = x + ψc x • f x := by
    intro x
    rw [hD, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
  have hDin : ∀ v : E2, ‖v‖ < r / 2 → D 1 v = Lm (τ v) := by
    intro v hv
    rw [hD1, hψone v (mem_ball_zero_iff.mpr hv), one_smul]
    show v + (Lm (τ v) - v) = Lm (τ v)
    abel
  have hDout : ∀ y ∉ closedBall (0:E2) r, D 1 y = y := by
    intro y hy
    rw [hD1, hψout y hy, zero_smul, add_zero]
  let Dh : E2 ≃ₜ E2 := (D 1).toHomeomorph
  have hDs : ∀ y ∉ closedBall (0:E2) r, Dh.symm y = y := by
    intro y hy
    rw [Homeomorph.symm_apply_eq]
    exact (hDout y hy).symm
  obtain ⟨G1, hG1⟩ := exists_gno_glue Dh.symm (isCompact_closedBall 0 r) hDs
  have hballU : ∀ v : E2, ‖v‖ < r / 2 → v ∈ Uτ := by
    intro v hv
    apply hBr
    rw [mem_closedBall_zero_iff]
    linarith
  refine ⟨r / 2, by positivity, fun v hv => hUτT (hballU v (mem_ball_zero_iff.mp hv)),
    Os.trans (Bs.trans G1), fun v hv => ?_⟩
  show G1 (Bs (Os (ι v))) = gno v
  rw [← hgnoτ v (hballU v hv), hB, ← hDin v hv, hG1]
  exact congrArg gno (Dh.symm_apply_apply v)


/-! ## The whole chart disk onto the gnomonic disk -/

open Poincare4D.ActualMarkedAttachingHandleReparam (exists_homeomorph_glue) in
/-- **Cap transfer.** The WHOLE closed `c`-disk of an arbitrary smooth chart goes onto the gnomonic closed unit disk,
with every point parametrized: `K (ι (c • w)) = gno w`. Order: radial contraction INSIDE the chart (track in the
original disk), the germ comparison, then the projective rescaling `diag(ε⁻¹, ε⁻¹, 1)`. -/
theorem exists_cap_gno {T : Set E2} (hT : IsOpen T) {U : Set (CellBoundary 3)} (hU : IsOpen U)
    (χ : CellBoundary 3 → E2) (ι : E2 → CellBoundary 3) (hχ : ContinuousOn χ U) (hι : ContinuousOn ι T)
    (hχU : MapsTo χ U T) (hιT : MapsTo ι T U) (hιχ : ∀ x ∈ U, ι (χ x) = x) (hχι : ∀ y ∈ T, χ (ι y) = y)
    (hιs : ContDiffOn ℝ ∞ (fun v => (ι v : E3)) T) (hχs : ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ χ U)
    {c : ℝ} (hc : 0 < c) (hcT : closedBall (0:E2) c ⊆ T) :
    ∃ K : CellBoundary 3 ≃ₜ CellBoundary 3, ∀ w : E2, ‖w‖ ≤ 1 → K (ι (c • w)) = gno w := by
  have h0T : (0:E2) ∈ T := hcT (mem_closedBall_self hc.le)
  obtain ⟨ρ, hρ, -, K', hK'⟩ := exists_germ_gno hT hU χ ι hιT hιχ hχι hιs hχs h0T
  obtain ⟨ε, hε0, hερ, -, g, S, hSc, hST, hgS, hgw⟩ := exists_chart_contraction hT hc hcT hρ
  obtain ⟨Ka, hKa, -, -, -, -⟩ := exists_homeomorph_glue hU hT χ ι hχ hι hχU hιT hιχ hχι g hSc hST hgS
  have hΔ : ε⁻¹ * ε⁻¹ - 0 * 0 ≠ 0 := by
    rw [mul_zero, sub_zero]; exact mul_ne_zero (inv_ne_zero hε0.ne') (inv_ne_zero hε0.ne')
  let Sc := hsm (blockHomeo ε⁻¹ 0 0 ε⁻¹ hΔ) (blockHomeo_homog ε⁻¹ 0 0 ε⁻¹ hΔ)
  refine ⟨Ka.trans (K'.trans Sc), fun w hw => ?_⟩
  have hcw : c • w ∈ T := hcT (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc c * ‖w‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hw hc.le
      _ = c := mul_one c)
  have hεw : ‖ε • w‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    calc ε * ‖w‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hw hε0.le
      _ = ε := mul_one ε
      _ < ρ := hερ
  show Sc (K' (Ka (ι (c • w)))) = gno w
  have h1 : Ka (ι (c • w)) = ι (ε • w) := by
    rw [hKa _ (hιT hcw), hχι _ hcw, hgw w hw]
  rw [h1, hK' _ hεw, block_gno]
  congr 1
  ext i
  fin_cases i
  · simp [hε0.ne']
  · simp [hε0.ne']

/-! ## The two original charts -/

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open Poincare4D.ActualMarkedTubeGerm (pd_symm_apply_apply) in
theorem exists_cap_xi (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) {ell : ℝ} (hell : 0 < ell)
    (hξt : closedBall (0:E2) ell ⊆ ξ.target) :
    ∃ K : CellBoundary 3 ≃ₜ CellBoundary 3, ∀ w : E2, ‖w‖ ≤ 1 → K (ξ.symm (ell • w)) = gno w := by
  have hιs : ContDiffOn ℝ ∞ (fun v => (ξ.symm v : E3)) ξ.target :=
    contMDiffOn_iff_contDiffOn.mp
      (ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth.comp_contMDiffOn ξ.contMDiffOn_invFun)
  exact exists_cap_gno ξ.open_target ξ.open_source ξ ξ.symm ξ.contMDiffOn_toFun.continuousOn
    ξ.contMDiffOn_invFun.continuousOn (fun x hx => ξ.map_source hx) (fun y hy => ξ.map_target hy)
    (fun x hx => pd_symm_apply_apply ξ hx) (fun y hy => ξ.right_inv hy) hιs ξ.contMDiffOn_toFun hell hξt

open Poincare4D.ActualMarkedTubeGerm (pd_symm_apply_apply) in
theorem exists_cap_R (D : Opens (CellBoundary 3)) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) {e₂ : ℝ}
    (he₂ : 0 < e₂) (hRt : closedBall (0:E2) e₂ ⊆ R.target) :
    ∃ K : CellBoundary 3 ≃ₜ CellBoundary 3, ∀ N : E2, ‖N‖ ≤ 1 → K (R.symm (e₂ • N)).val = gno N := by
  let χ : CellBoundary 3 → E2 := fun x => if h : x ∈ D then R ⟨x, h⟩ else 0
  let ι : E2 → CellBoundary 3 := fun v => (R.symm v).val
  have hχR : ∀ p : D, χ p = R p := fun p => dite_eq_left p.2
  let UR : Set (CellBoundary 3) := Subtype.val '' R.source
  have hUR : IsOpen UR := D.isOpen.isOpenMap_subtype_val _ R.open_source
  have hχs : ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ χ UR := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun y : D => χ y) p :=
      (R.contMDiffOn_toFun.contMDiffAt (R.open_source.mem_nhds hp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => hχR y)
    exact (contMDiffAt_subtype_iff.mp h1).contMDiffWithinAt
  have hιs : ContDiffOn ℝ ∞ (fun v => (ι v : E3)) R.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth.comp contMDiff_subtype_val).comp_contMDiffOn
        R.contMDiffOn_invFun)
  have hι : ContinuousOn ι R.target := continuous_subtype_val.comp_continuousOn R.contMDiffOn_invFun.continuousOn
  exact exists_cap_gno R.open_target hUR χ ι hχs.continuousOn hι
    (by rintro _ ⟨p, hp, rfl⟩; rw [hχR]; exact R.map_source hp)
    (fun v hv => ⟨R.symm v, R.map_target hv, rfl⟩)
    (by rintro _ ⟨p, hp, rfl⟩; rw [hχR]; show ((R.symm (R p) : D) : CellBoundary 3) = p; rw [pd_symm_apply_apply R hp])
    (fun y hy => by rw [hχR]; exact R.right_inv hy) hιs hχs he₂ hRt


/-! ## Both whole source-handle extensions -/

open Poincare4D.ActualMarkedAttachingHandleReparam (exists_cone_extension coneMap coneMap_of_eq coneMap_of_ne
  coneMap_norm) in
/-- The cone of `(y, z) ↦ (K y, z)` over the WHOLE `StandardHandle 3 2`, with every frozen law. -/
theorem exists_cone_handle (K : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ∃ E : StandardHandle 3 2 ≃ₜ StandardHandle 3 2,
      (∀ p, (E p).2 = p.2 ∧ (E.symm p).2 = p.2) ∧
      (∀ (m : CellBoundary 3) (w : ClosedCell 2),
        E (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 (K m), w) ∧
        E.symm (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 (K.symm m), w)) ∧
      (∀ w, E (closedCellCenter 3, w) = (closedCellCenter 3, w)) ∧
      (∀ p, ‖((E p).1 : E3)‖ = ‖(p.1 : E3)‖) ∧
      E '' attachingRegion 3 2 = attachingRegion 3 2 := by
  let f : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2) := K.prodCongr (Homeomorph.refl E2)
  obtain ⟨E, hE2, hE1⟩ := exists_cone_extension f (fun q => rfl) 1
  have hEs2 : ∀ p, (E.symm p).2 = p.2 := by
    intro p
    have h := hE2 (E.symm p)
    rw [E.apply_symm_apply] at h
    exact h.symm
  have hsph : ∀ (m : CellBoundary 3) (w : ClosedCell 2),
      E (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 (K m), w) := by
    intro m w
    refine Prod.ext (Subtype.ext ?_) (hE2 _)
    show ((E (cellBoundaryInclusion 3 m, w)).1 : E3) = (K m : E3)
    rw [hE1]
    have hy : ((cellBoundaryInclusion 3 m : ClosedCell 3) : E3) ≠ 0 := sphere_ne m
    rw [coneMap_of_ne f 1 _ hy]
    have hs : sphereOf _ hy = m := by
      apply Subtype.ext
      show ‖(m : E3)‖⁻¹ • (m : E3) = m
      rw [show ‖(m : E3)‖ = 1 from m.2, inv_one, one_smul]
    rw [hs]
    show ‖(m : E3)‖ • ((K m : CellBoundary 3) : E3) = _
    rw [show ‖(m : E3)‖ = 1 from m.2, one_smul]
  have hnorm : ∀ p, ‖((E p).1 : E3)‖ = ‖(p.1 : E3)‖ := fun p => by rw [hE1, coneMap_norm]
  refine ⟨E, fun p => ⟨hE2 p, hEs2 p⟩, fun m w => ⟨hsph m w, ?_⟩, fun w => ?_, hnorm, ?_⟩
  · rw [Homeomorph.symm_apply_eq, hsph, K.apply_symm_apply]
  · refine Prod.ext (Subtype.ext ?_) (hE2 _)
    rw [hE1, coneMap_of_eq f 1 _ rfl]
    rfl
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show ‖((E q).1 : E3)‖ = 1
      rw [hnorm]; exact hq
    · intro hp
      refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
      show ‖((E.symm p).1 : E3)‖ = 1
      have h := hnorm (E.symm p)
      rw [E.apply_symm_apply] at h
      rw [← h]; exact hp

/-- The swapped cone over the WHOLE `StandardHandle 2 3`. -/
theorem exists_swapped_cone_handle (K : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ∃ E : StandardHandle 2 3 ≃ₜ StandardHandle 2 3,
      (∀ p, (E p).1 = p.1 ∧ (E.symm p).1 = p.1) ∧
      (∀ (N : ClosedCell 2) (y : CellBoundary 3),
        E (N, cellBoundaryInclusion 3 y) = (N, cellBoundaryInclusion 3 (K y)) ∧
        E.symm (N, cellBoundaryInclusion 3 y) = (N, cellBoundaryInclusion 3 (K.symm y))) ∧
      (∀ N, E (N, closedCellCenter 3) = (N, closedCellCenter 3)) ∧
      E '' attachingRegion 2 3 = attachingRegion 2 3 := by
  obtain ⟨E3', hE2, hsph, hc, -, -⟩ := exists_cone_handle K
  let E : StandardHandle 2 3 ≃ₜ StandardHandle 2 3 :=
    ((Homeomorph.prodComm (ClosedCell 2) (ClosedCell 3)).trans E3').trans
      (Homeomorph.prodComm (ClosedCell 3) (ClosedCell 2))
  have hE : ∀ (n : ClosedCell 2) (x : ClosedCell 3), E (n, x) = (n, (E3' (x, n)).1) := by
    intro n x
    show ((E3' (x, n)).2, (E3' (x, n)).1) = _
    rw [(hE2 (x, n)).1]
  have hE1 : ∀ p, (E p).1 = p.1 ∧ (E.symm p).1 = p.1 := by
    have h : ∀ p, (E p).1 = p.1 := fun p => by rw [hE]
    intro p
    refine ⟨h p, ?_⟩
    have h2 := h (E.symm p)
    rw [E.apply_symm_apply] at h2
    exact h2.symm
  have hEs : ∀ (N : ClosedCell 2) (y : CellBoundary 3),
      E (N, cellBoundaryInclusion 3 y) = (N, cellBoundaryInclusion 3 (K y)) := by
    intro N y
    rw [hE, (hsph y N).1]
  refine ⟨E, hE1, fun N y => ⟨hEs N y, ?_⟩, fun N => ?_, ?_⟩
  · rw [Homeomorph.symm_apply_eq, hEs, K.apply_symm_apply]
  · rw [hE, hc N]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show ‖(((E q).1 : ClosedCell 2) : E2)‖ = 1
      rw [(hE1 q).1]; exact hq
    · intro hp
      refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
      show ‖(((E.symm p).1 : ClosedCell 2) : E2)‖ = 1
      rw [(hE1 p).2]; exact hp

/-! ## Target 1 -/

/-- **`originalChartReferenceCapsTarget`, PROVED.** -/
theorem originalChartReferenceCapsTarget_holds :
    ActualSignedReferencePairNextSpec.originalChartReferenceCapsTarget := by
  intro D ξ R ell e₂ hell he₂ hξt hRt
  obtain ⟨K₂, hK₂⟩ := exists_cap_xi ξ hell hξt
  obtain ⟨K₃', hK₃'⟩ := exists_cap_R D R he₂ hRt
  let K₃ : CellBoundary 3 ≃ₜ CellBoundary 3 := K₃'.trans (hsm coneHomeo coneHomeo_homog)
  have hK₃ : ∀ N : ClosedCell 2, K₃ (R.symm (e₂ • (N : E2))).val = ActualSignedReferencePairNextSpec.coneCap N := by
    intro N
    show hsm coneHomeo coneHomeo_homog (K₃' (R.symm (e₂ • (N : E2))).val) = _
    rw [hK₃' _ N.2, coneCap_eq]
  have hK₂' : ∀ w : ClosedCell 2, K₂ (ξ.symm (ell • (w : E2))) = ActualSignedReferencePairNextSpec.cylinderCap w := by
    intro w
    rw [hK₂ _ w.2, cylinderCap_eq_gno]
  obtain ⟨E₂, hE₂1, hE₂s, hE₂c, hE₂a⟩ := exists_swapped_cone_handle K₂
  obtain ⟨E₃, hE₃2, hE₃s, hE₃c, -, hE₃a⟩ := exists_cone_handle K₃
  refine ⟨K₂, K₃, E₂, E₃, ⟨fun w => ⟨hK₂' w, ?_⟩, fun N => ⟨hK₃ N, ?_⟩⟩,
    hE₂1, hE₃2, hE₂s, hE₃s, hE₂c, hE₃c, hE₂a, hE₃a⟩
  · rw [Homeomorph.symm_apply_eq, hK₂' w]
  · rw [Homeomorph.symm_apply_eq, hK₃ N]


/-! ## Target 2: the native adapter on the SAME package -/

section Adapter
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel)
open Poincare4D.NormalTubeParallelTransversality (normalDomain)
open Poincare4D.ActualMarkedTubeGerm (germLaws)
open Poincare4D.ActualRelativeMarkedNormalCorrection (correctionLaws overlapLaws)

/-- **The whole `R.target` disk**, derived from the SAME `germLaws`/`correctionLaws`/`overlapLaws`: the zero fibre
`H⁻¹(N, 0) = (N, 0)` (the HandleReparam derivation from the genuine core law `Γ(n, 0) = (n, 0)`) turns the overlap
membership `(H⁻¹(N, 0)).1 ∈ R.target` into `N ∈ R.target` for every `‖N‖ ≤ e₂`. -/
theorem overlap_R_target {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} {O₂ : Opens X} {T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂}
    {Os : Opens X} {Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os}
    {h0 : ‖(0 : E2)‖ < r₂} {h03 : ‖(0 : E2)‖ < r₃}
    {hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0,h03⟩,m)).val)}
    {m₀ : CellBoundary 3} {κ₂ κ₃ a b : ℝ}
    {R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0,h03⟩,m)).val) hσ) E2 ∞}
    {ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞}
    {Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)}
    {c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞}
    {Γ : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞}
    {a₁ δ ε : ℝ} {J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)} {P V : Set X} {r₁ ρ η : ℝ}
    {H : PartialDiffeomorph 𝓘(ℝ,E2 × E2) 𝓘(ℝ,E2 × E2) (E2 × E2) (E2 × E2) ∞} {e₂ e₃ : ℝ}
    (hgerm : germLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε)
    (hcl : correctionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H)
    (hov : overlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H e₂ e₃) :
    closedBall (0:E2) e₂ ⊆ R.target := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _⟩ := id hgerm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hρ0, hρa, _, hη0, _, _, _, hHlaw, _,
    hηH, hηbd, _, hHinv2⟩ := id hcl
  obtain ⟨_, _, _, he₂η, he₃, _, _, _, hall⟩ := id hov
  -- the zero-fibre identity from the genuine core law `Γ(n, 0) = (n, 0)`
  have hH0 : ∀ N : E2, ‖N‖ ≤ η → H.symm (N, 0) = (N, 0) := by
    intro N hN
    have hw : (N, (0 : E2)) ∈ H.target :=
      hηH ⟨mem_closedBall_zero_iff.mpr hN, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hη0.le)⟩
    obtain ⟨_, _, hp2, hp1⟩ := hHinv2 _ hw
    obtain ⟨hpρ, _⟩ := hηbd N 0 hN (by rw [norm_zero]; exact hη0.le)
    have hpe : H.symm (N, 0) = ((H.symm (N, 0)).1, 0) := Prod.ext rfl hp2
    have hcore' := hcore (H.symm (N, 0)).1 (hpρ.trans hρa.le)
    rw [hpe, hcore'] at hp1
    rw [hpe, show (H.symm (N, 0)).1 = N from hp1]
  intro N hN
  have hN' : ‖N‖ ≤ e₂ := mem_closedBall_zero_iff.mp hN
  obtain ⟨_, _, _, _, _, _, hRT, _, _⟩ := hall N 0 hN' (by rw [norm_zero]; exact he₃.le)
  rw [hH0 N (hN'.trans he₂η.le)] at hRT
  exact hRT

/-- **`actualSignedReferenceCapsTarget`, PROVED.** The SAME `ξ, Γ, e₃` go through the ALREADY PROVED signed
normalization (not redone); its output `ell` and the derived whole `e₂`-disk feed the cap producer. -/
theorem actualSignedReferenceCapsTarget_holds :
    ActualSignedReferencePairNextSpec.actualSignedReferenceCapsTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε J P V r₁ ρ η H e₂ e₃ hκ₂ hκ₃
    hgerm hcl hov
  obtain ⟨neg, ell, Kb, Eb, hsb⟩ := Poincare4D.ActualSignedBeltDiskProof.actualSignedBeltDiskTarget_holds O₂ T₂
    Os Ts h0 h03 hσ m₀ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε J P V r₁ ρ η H e₂ e₃ hκ₂ hκ₃ hgerm hcl hov
  have hRt := overlap_R_target hgerm hcl hov
  obtain ⟨_, hell, hellξ, _⟩ := id hsb
  obtain ⟨he₂, _⟩ := id hov
  obtain ⟨K₂, K₃, E₂, E₃, hcap, hwhole⟩ := originalChartReferenceCapsTarget_holds _ ξ R ell e₂ hell he₂ hellξ hRt
  exact ⟨neg, ell, Kb, Eb, hsb, hRt, K₂, K₃, E₂, E₃, hcap, hwhole⟩

end Adapter

/-! ## Target 3: the raw original-data consumer, ONE replay of the SAME signed witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeGerm Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualRegularCollarIsotopyExtension Poincare4D.ActualMarkedTubeRadiusTransport
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

set_option maxHeartbeats 4000000 in
/-- **The raw original-data consumer, PROVED.** -/
theorem signedReferencePairRawTarget_holds :
    Poincare4D.ActualSignedReferencePairRaw.signedReferencePairRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁)
      (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  -- ONE replay of the accepted signed-belt consumer
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, h7, hmeet⟩ :=
    Poincare4D.ActualSignedBeltDiskProof.signedBeltRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂
      hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hΨe, hmk, hW⟩ := hmeet y₀ m₀ h₀ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hstr, hgerm, hΨe, hmk, ?_⟩
  intro W₀ hW₀ hx
  obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hJe, hloc, hN5⟩ := hW W₀ hW₀ hx
  refine ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hJe, hloc, fun hU => ?_⟩
  -- N5 is USED here as the explicit upstream premise; nothing below produces it
  obtain ⟨e₂, e₃, hov, hold, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann, hAe, hlev, α, β, Ocol, Fc, hc1, hc2,
    hc3, hc4, hc5, hc6, sM, sP, χ, Hc, hcol, hg, hHe, hHl, hWiff, Fh, Eh, hrl, hprod, hsig, hwhole⟩ := hN5 hU
  -- the SAME measured sign, `ell`, `Kb`, `Eb` of the replayed branch (no rechoice)
  obtain ⟨neg, ell, Kb, Eb, hsb, hinc⟩ := hsig
  have hRt := overlap_R_target hgerm hcl hov
  obtain ⟨_, hell, hellξ, _⟩ := id hsb
  obtain ⟨he₂, _⟩ := id hov
  obtain ⟨Kc₂, Kc₃, Ec₂, Ec₃, hcap, hwh⟩ :=
    originalChartReferenceCapsTarget_holds _ ξ R ell e₂ hell he₂ hellξ hRt
  exact ⟨e₂, e₃, hov, hold, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann, hAe, hlev, α, β, Ocol, Fc, hc1, hc2,
    hc3, hc4, hc5, hc6, sM, sP, χ, Hc, hcol, hg, hHe, hHl, hWiff, Fh, Eh, hrl, hprod,
    ⟨neg, ell, Kb, Eb, hsb, hRt, ⟨Kc₂, Kc₃, Ec₂, Ec₃, hcap, hwh⟩, hinc⟩, hwhole⟩
end Raw

end Poincare4D.ActualSignedReferenceCapProof

#print axioms Poincare4D.ActualSignedReferenceCapProof.originalChartReferenceCapsTarget_holds
#print axioms Poincare4D.ActualSignedReferenceCapProof.actualSignedReferenceCapsTarget_holds
#print axioms Poincare4D.ActualSignedReferenceCapProof.signedReferencePairRawTarget_holds
