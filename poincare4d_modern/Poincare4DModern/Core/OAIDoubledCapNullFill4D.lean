import Poincare4DModern.Core.OAISphereGlobalization4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

/-! Null filling of the native doubled cap linked by the Fig.17.2
annulus. The sphere is not postulated nullhomotopic: the normal winding
of its linking annulus contracts through the parent's normal disk, and
the straightened annulus is exactly a continuous family of parallel
copies of the same opposite cap. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold unitInterval

/-- Radially paste a sphere homotopy on the outer half of a closed
three-ball, and a null filling at its inner boundary. -/
theorem exists_ball3_of_boundary_sphereHomotopy {M : Type} [TopologicalSpace M]
    (A : C(unitInterval × SphereS2,M)) (F : C(SphereFillBall3,M))
    (hmatch : ∀ z : SphereS2, A (1,z) = F ⟨z.1,sphere_subset_closedBall z.2⟩) :
    ∃ D : C(SphereFillBall3,M),
      (∀ z : SphereS2, D ⟨z.1,sphere_subset_closedBall z.2⟩ = A (0,z)) ∧
      range D ⊆ range F ∪ range A := by
  classical
  let Inner : Set SphereFillBall3 := {x | ‖(x:Euc3)‖ ≤ 1/2}
  let OuterSet : Set SphereFillBall3 := {x | (1/2 : ℝ) ≤ ‖(x:Euc3)‖}
  have hI : IsClosed Inner := isClosed_le continuous_subtype_val.norm continuous_const
  have hO : IsClosed OuterSet := isClosed_le continuous_const continuous_subtype_val.norm
  let inn (x : Inner) : SphereFillBall3 :=
    ⟨(2:ℝ) • x.1.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hx : ‖(x.1:Euc3)‖ ≤ 1/2 := x.2
      linarith)⟩
  have hInn : Continuous inn :=
    ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2:ℝ)).subtype_mk _
  have hpos (x : OuterSet) : 0 < ‖(x.1:Euc3)‖ := by
    have hx : (1/2:ℝ) ≤ ‖(x.1:Euc3)‖ := x.2
    linarith
  let out (x : OuterSet) : unitInterval × SphereS2 :=
    (⟨2-2*‖(x.1:Euc3)‖,by
      have hx : (1/2:ℝ) ≤ ‖(x.1:Euc3)‖ := x.2
      have hx1 := mem_closedBall_zero_iff.mp x.1.2
      exact ⟨by linarith,by linarith⟩⟩,
    ⟨‖(x.1:Euc3)‖⁻¹ • x.1.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hpos x).ne'])⟩)
  have hoX : Continuous (fun x : OuterSet => (x.1:Euc3)) := continuous_subtype_val.comp continuous_subtype_val
  have hOut : Continuous out :=
    ((continuous_const.sub (continuous_const.mul hoX.norm)).subtype_mk _).prodMk
      (((hoX.norm.inv₀ fun x => (hpos x).ne').smul hoX).subtype_mk _)
  have houtside (x : SphereFillBall3) (hx : x ∉ Inner) : x ∈ OuterSet := by
    change ¬ ‖(x:Euc3)‖ ≤ 1/2 at hx
    change (1/2:ℝ) ≤ ‖(x:Euc3)‖
    exact le_of_not_ge hx
  let f (x : SphereFillBall3) : M := if hx : x ∈ Inner then F (inn ⟨x,hx⟩)
    else A (out ⟨x,houtside x hx⟩)
  have hglue (x : SphereFillBall3) (hxi : x ∈ Inner) (hxo : x ∈ OuterSet) :
      F (inn ⟨x,hxi⟩) = A (out ⟨x,hxo⟩) := by
    have hn : ‖(x:Euc3)‖ = 1/2 := le_antisymm hxi hxo
    let y := out ⟨x,hxo⟩
    have ht : y.1 = 1 := by apply Subtype.ext; change 2-2*‖(x:Euc3)‖ = 1; rw [hn]; norm_num
    have hz : (⟨y.2.1,sphere_subset_closedBall y.2.2⟩ : SphereFillBall3) = inn ⟨x,hxi⟩ := by
      apply Subtype.ext
      change ‖(x:Euc3)‖⁻¹ • x.1 = (2:ℝ) • x.1
      rw [hn]; norm_num
    change F (inn ⟨x,hxi⟩) = A (y.1,y.2)
    rw [ht,hmatch,hz]
  have hfi : ContinuousOn f Inner := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Inner.domRestrict f = F ∘ inn := by funext x; exact dite_eq_left x.2
    rw [he]
    exact F.continuous.comp hInn
  have hfo : ContinuousOn f OuterSet := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : OuterSet.domRestrict f = A ∘ out := by
      funext x
      by_cases hx : x.1 ∈ Inner
      · change f x.1 = A (out x)
        rw [show f x.1 = F (inn ⟨x.1,hx⟩) from dite_eq_left hx]
        exact hglue x.1 hx x.2
      · exact dite_eq_right hx
    rw [he]
    exact A.continuous.comp hOut
  have hun : Inner ∪ OuterSet = univ := by
    ext x
    simp only [mem_union,mem_univ,iff_true]
    exact le_total ‖(x:Euc3)‖ (1/2)
  have hc := continuousOn_univ.mp (hun ▸ hfi.union_of_isClosed hfo hI hO)
  refine ⟨⟨f,hc⟩,?_,?_⟩
  · intro z
    let x : SphereFillBall3 := ⟨z.1,sphere_subset_closedBall z.2⟩
    have hn : ‖(x:Euc3)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hx : x ∉ Inner := by intro h; change ‖(x:Euc3)‖ ≤ 1/2 at h; linarith
    change f x = A (0,z)
    rw [show f x = A (out ⟨x,houtside x hx⟩) from dite_eq_right hx]
    congr 1
    apply Prod.ext
    · apply Subtype.ext; change 2-2*‖(x:Euc3)‖ = 0; rw [hn]; norm_num
    · apply Subtype.ext; change ‖(x:Euc3)‖⁻¹ • x.1 = z.1; rw [hn]; simp [x]
  · rintro _ ⟨x,rfl⟩
    change f x ∈ range F ∪ range A
    by_cases hx : x∈Inner
    · refine Or.inl ⟨inn ⟨x,hx⟩,?_⟩
      simp [f,hx]
    · refine Or.inr ⟨out ⟨x,houtside x hx⟩,?_⟩
      simp [f,hx]

/-- Planar projection from the sphere's ambient three-space. -/
def doubleCapPlanar (x : Euc3) : Euc2 := WithLp.toLp 2 ![x 0,x 1]

lemma doubleCapPlanar_continuous : Continuous doubleCapPlanar := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).continuous

lemma doubleCapPlanar_sq (x : Euc3) : ‖x‖^2 = ‖doubleCapPlanar x‖^2 + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
  simp [doubleCapPlanar,Real.norm_eq_abs,sq_abs]

/-- Latitude cut off continuously at ±1/2. -/
def doubleCapLat (x : Euc3) : ℝ := max (-(1/2:ℝ)) (min (1/2:ℝ) (x 2))

lemma doubleCapLat_continuous : Continuous doubleCapLat :=
  continuous_const.max (continuous_const.min (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous)

lemma doubleCapLat_abs_le_half (x : Euc3) : |doubleCapLat x| ≤ 1/2 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma doubleCapLat_eq_mid {x : Euc3} (h : |x 2| ≤ 1/2) : doubleCapLat x = x 2 := by
  unfold doubleCapLat
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

lemma doubleCapLat_eq_top {x : Euc3} (h : (1/2:ℝ) ≤ x 2) : doubleCapLat x = 1/2 := by
  unfold doubleCapLat
  rw [min_eq_left h,max_eq_right (by norm_num)]

lemma doubleCapLat_eq_bot {x : Euc3} (h : x 2 ≤ -(1/2:ℝ)) : doubleCapLat x = -(1/2:ℝ) := by
  unfold doubleCapLat
  rw [min_eq_right (h.trans (by norm_num)),max_eq_left h]

lemma doubleCapLat_abs_le (x : Euc3) : |doubleCapLat x| ≤ |x 2| := by
  by_cases hlo : x 2 ≤ -(1/2:ℝ)
  · rw [doubleCapLat_eq_bot hlo,abs_of_nonpos (by norm_num : -(1/2:ℝ)≤0),abs_of_nonpos (hlo.trans (by norm_num))]
    linarith
  by_cases hhi : (1/2:ℝ) ≤ x 2
  · rw [doubleCapLat_eq_top hhi,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),abs_of_nonneg (by linarith)]
    exact hhi
  have hmid : |x 2| ≤ 1/2 := abs_le.mpr ⟨le_of_lt (lt_of_not_ge hlo),le_of_lt (lt_of_not_ge hhi)⟩
  rw [doubleCapLat_eq_mid hmid]

/-- Denominator for the cap planar parameter on the whole ball. -/
def doubleCapDenom (x : Euc3) : ℝ := Real.sqrt (1-(doubleCapLat x)^2)

lemma doubleCapDenom_pos (x : Euc3) : 0 < doubleCapDenom x := by
  have hs : (doubleCapLat x)^2 ≤ (1/2:ℝ)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (doubleCapLat_abs_le_half x) 2
  exact Real.sqrt_pos.2 (by linarith)

lemma doubleCapDenom_sq (x : Euc3) : (doubleCapDenom x)^2 = 1-(doubleCapLat x)^2 := by
  unfold doubleCapDenom
  apply Real.sq_sqrt
  have hp := doubleCapDenom_pos x
  unfold doubleCapDenom at hp
  exact (Real.sqrt_pos.1 hp).le

lemma doubleCapDenom_continuous : Continuous doubleCapDenom :=
  Real.continuous_sqrt.comp (continuous_const.sub (doubleCapLat_continuous.pow 2))

/-- Planar cap coordinate: normalized by the latitude on the middle
band, and by the fixed circle radius `sqrt(3/4)` on either polar cap. -/
def doubleCapBase (x : Euc3) : Euc2 := (doubleCapDenom x)⁻¹ • doubleCapPlanar x

lemma doubleCapBase_continuous : Continuous doubleCapBase :=
  (doubleCapDenom_continuous.inv₀ (fun x => (doubleCapDenom_pos x).ne')).smul doubleCapPlanar_continuous

lemma doubleCapBase_norm_le {x : Euc3} (hx : x ∈ closedBall (0:Euc3) 1) : ‖doubleCapBase x‖ ≤ 1 := by
  have hlat : (doubleCapLat x)^2 ≤ (x 2)^2 := by
    rw [←sq_abs (doubleCapLat x),←sq_abs (x 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (doubleCapLat_abs_le x) 2
  have hsq := doubleCapPlanar_sq x
  have hn : ‖x‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
  have hD := doubleCapDenom_sq x
  have hle : ‖doubleCapPlanar x‖ ≤ doubleCapDenom x := by
    nlinarith [norm_nonneg (doubleCapPlanar x),(doubleCapDenom_pos x).le]
  unfold doubleCapBase
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (doubleCapDenom_pos x),inv_mul_le_iff₀ (doubleCapDenom_pos x),mul_one]
  exact hle

lemma doubleCapBase_norm_eq_one_mid (x : SphereS2) (hx : |x.1 2| ≤ 1/2) : ‖doubleCapBase x.1‖ = 1 := by
  have hs := doubleCapPlanar_sq x.1
  rw [mem_sphere_zero_iff_norm.mp x.2,one_pow] at hs
  have ht := doubleCapDenom_sq x.1
  rw [doubleCapLat_eq_mid hx] at ht
  have hEq : ‖doubleCapPlanar x.1‖ = doubleCapDenom x.1 := by
    nlinarith [norm_nonneg (doubleCapPlanar x.1),(doubleCapDenom_pos x.1).le]
  unfold doubleCapBase
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (doubleCapDenom_pos x.1),hEq,
    inv_mul_cancel₀ (doubleCapDenom_pos x.1).ne']

/-- Parallel cap offsets along their first native normal coordinate;
on the lower and upper polar caps these are precisely ∓sin α. -/
def doubleCapNormal (α : ℝ) (x : Euc3) : Euc2 := (2*doubleCapLat x*Real.sin α) • torusBaseE0

lemma doubleCapNormal_continuous (α : ℝ) : Continuous (doubleCapNormal α) :=
  ((continuous_const.mul doubleCapLat_continuous).mul continuous_const).smul continuous_const

lemma doubleCapNormal_norm_le {α : ℝ} (hα : |α| ≤ 1/16) (x : Euc3) : ‖doubleCapNormal α x‖ ≤ 1 := by
  have hsin := Real.abs_sin_le_abs.trans hα
  unfold doubleCapNormal
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_torusBaseE0,mul_one]
  have hlat : 2 * |doubleCapLat x| ≤ 1 := by linarith [doubleCapLat_abs_le_half x]
  exact (mul_le_mul_of_nonneg_right hlat (abs_nonneg (Real.sin α))).trans (by linarith)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_ball3_of_boundary_sphereHomotopy
#print axioms Poincare4DModern.Core.doubleCapBase_norm_le
#print axioms Poincare4DModern.Core.doubleCapBase_norm_eq_one_mid

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold unitInterval

/-- Map a point of the three-ball into the original opposite cap's
framed handle. The normal coordinate varies continuously between the
two subcap offsets. -/
def doubleCapHandle (α : ℝ) (hα : |α| ≤ 1/16) (x : SphereFillBall3) : StandardHandle :=
  (⟨doubleCapBase x.1,mem_closedBall_zero_iff.mpr (doubleCapBase_norm_le x.2)⟩,
    ⟨doubleCapNormal α x.1,mem_closedBall_zero_iff.mpr (doubleCapNormal_norm_le hα x.1)⟩)

lemma doubleCapHandle_continuous (α : ℝ) (hα : |α| ≤ 1/16) : Continuous (doubleCapHandle α hα) :=
  ((doubleCapBase_continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    ((doubleCapNormal_continuous α |>.comp continuous_subtype_val).subtype_mk _)

def doubleCapSphereSource (s : SphereS2) : SphereFillBall3 := ⟨s.1,sphere_subset_closedBall s.2⟩

lemma doubleCapSphereSource_continuous : Continuous doubleCapSphereSource := continuous_subtype_val.subtype_mk _

/-- The native winding normal coordinate of the linking annulus core. -/
def doubleCapNativeNormal (t : ℝ) : Euc2 :=
  (1-(1/4:ℝ)*(1-t^2)) • rotAngle2D (Real.pi*(1-t)) torusBaseE0

/-- The native longitude coordinate of the linking annulus core. -/
def doubleCapPhi (α t : ℝ) : Euc2 := rotAngle2D ((1/8:ℝ)*t*Real.sin α) torusAntiE0

lemma doubleCapNativeNormal_continuous : Continuous doubleCapNativeNormal := by
  unfold doubleCapNativeNormal
  exact (continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))).smul
    (contDiff_rotAngle2D.continuous.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_const))

lemma doubleCapPhi_continuous (α : ℝ) : Continuous (doubleCapPhi α) := by
  unfold doubleCapPhi
  exact contDiff_rotAngle2D.continuous.comp
    (((continuous_const.mul continuous_id).mul continuous_const).prodMk continuous_const)

lemma doubleCapNativeNormal_norm_le {t : ℝ} (ht : |t| ≤ 1) : ‖doubleCapNativeNormal t‖ ≤ 1 := by
  have hs : t^2 ≤ 1 := by rw [←sq_abs t]; simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  unfold doubleCapNativeNormal
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [sq_nonneg t]),norm_rotAngle2D,norm_torusBaseE0,mul_one]
  linarith

lemma doubleCapNativeNormal_top : doubleCapNativeNormal 1 = torusBaseE0 := by
  norm_num [doubleCapNativeNormal,rotAngle2D_zero]

lemma doubleCapNativeNormal_bot : doubleCapNativeNormal (-1) = torusBaseE0 := by
  have h : Real.pi*(1-(-1:ℝ))=2*Real.pi := by ring
  rw [doubleCapNativeNormal,h]
  norm_num
  rw [rotAngle2D_torusBaseE0]
  ext i; fin_cases i <;> simp [torusBaseE0,Real.cos_two_pi,Real.sin_two_pi]

/-- Varying the annulus normal coordinate anywhere inside the full
normal disk keeps the map within the actual model punctured torus. -/
lemma doubleCapTorusPoint_mem {α t : ℝ} (hα : |α| ≤ 1/16) (ht : |t| ≤ 1)
    (θ : BoundaryS1) (v : ClosedD2) :
    torusThickMap θ.1 (doubleCapPhi α t) v.1 ∈ modelPuncturedTorus4D := by
  let b : ℝ := (1/8:ℝ)*t*Real.sin α
  have hb : |b| ≤ 1/8 := by
    dsimp [b]
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/8)]
    have ht1 : (1/8:ℝ)*|t| ≤ 1/8 := by linarith only [ht]
    exact (mul_le_mul_of_nonneg_right ht1 (abs_nonneg (Real.sin α))).trans
      (by linarith [Real.abs_sin_le_abs.trans hα])
  have hφ₀ : (rotAngle2D b torusAntiE0) 0 ≤ -(1/2) := by
    rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x:=b)
    nlinarith [sq_abs b,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hdist : (1:ℝ) ≤ ‖doubleCapPhi α t-torusBaseE0‖^2 := by
    change (1:ℝ) ≤ ‖rotAngle2D b torusAntiE0-torusBaseE0‖^2
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,torusBaseE0,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      sub_zero,Real.norm_eq_abs,sq_abs]
    nlinarith
  let φ : BoundaryS1 := ⟨doubleCapPhi α t,mem_sphere_zero_iff_norm.mpr
    (by unfold doubleCapPhi; rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  exact ⟨((θ,φ),v),⟨show (1/16:ℝ) ≤ ‖θ.1-torusBaseE0‖^2+‖φ.1-torusBaseE0‖^2 by
    dsimp [φ]; nlinarith [sq_nonneg ‖θ.1-torusBaseE0‖],trivial⟩,rfl⟩

/-- The exact unthickened native linking-annulus expression on the
chosen central sphere latitude band. -/
lemma doubleCapNative_eq_linkingAnnulus (α ρ : ℝ) (s : SphereS2) (hs : |s.1 2| ≤ 1/2) :
    torusThickMap (doubleCapBase s.1) (doubleCapPhi α (2*s.1 2)) (doubleCapNativeNormal (2*s.1 2)) =
      modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 ((1+s.1 2) • doubleCapBase s.1,0)) := by
  have hr : 0 < 1+s.1 2 := by linarith [(abs_le.mp hs).1]
  have hn : ‖(1+s.1 2) • doubleCapBase s.1‖ = 1+s.1 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,doubleCapBase_norm_eq_one_mid s hs,mul_one]
  have hθ : (1+s.1 2)⁻¹ • ((1+s.1 2) • doubleCapBase s.1) = doubleCapBase s.1 := by
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  unfold modelLinkingAnnulus4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4,hn,hθ]
  rw [show 2*((1+s.1 2)-1)=2*s.1 2 by ring]
  simp [doubleCapPhi,doubleCapNativeNormal]

/-- The canonical doubled opposite cap, connected by the native
linking annulus, has an explicit continuous null filling. Its polar
pieces are the two parallel cap cores; its middle band is the exact
native linking-annulus core. The filling is supported entirely in the
original opposite cap framing and parent torus.

This is a null filling of the honest continuous unsmoothed sphere;
a later smooth seam adapter must preserve its boundary homotopy. -/
theorem SmoothModelSurfaceStage4D.exists_nativeDoubledCap_nullFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (D : SmoothCap4D (S.toThickened.basisA j)) {α ρ : ℝ} (hα : |α| ≤ 1/16) :
    ∃ H : C(SphereFillBall3,M),
      (∀ s : SphereS2, (1/2:ℝ) ≤ |s.1 2| →
        H (doubleCapSphereSource s) = D.disc.framing (doubleCapHandle α hα (doubleCapSphereSource s))) ∧
      (∀ s : SphereS2, |s.1 2| ≤ 1/2 →
        H (doubleCapSphereSource s) = S.torusMap j
          (modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 ((1+s.1 2) • doubleCapBase s.1,0)))) ∧
      range H ⊆ range D.disc.framing ∪ (S.torusMap j '' modelPuncturedTorus4D) := by
  classical
  let F : C(SphereFillBall3,M) := D.disc.framing.comp ⟨doubleCapHandle α hα,doubleCapHandle_continuous α hα⟩
  let W := unitInterval × SphereS2
  let Mid : Set W := {p | |p.2.1 2| ≤ 1/2}
  let Out : Set W := {p | (1/2:ℝ) ≤ |p.2.1 2|}
  have hcoord : Continuous (fun p : W => p.2.1 2) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hMid : IsClosed Mid := isClosed_le hcoord.abs continuous_const
  have hOut : IsClosed Out := isClosed_le continuous_const hcoord.abs
  let t (p : Mid) : ℝ := 2*p.1.2.1 2
  have ht (p : Mid) : |t p| ≤ 1 := by
    dsimp [t]
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h : |p.1.2.1 2| ≤ 1/2 := p.2
    linarith
  have htcont : Continuous t := continuous_const.mul (hcoord.comp continuous_subtype_val)
  let θ (p : Mid) : Euc2 := doubleCapBase p.1.2.1
  have hθ (p : Mid) : ‖θ p‖ = 1 := doubleCapBase_norm_eq_one_mid p.1.2 p.2
  have hθcont : Continuous θ := doubleCapBase_continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  let v (p : Mid) : Euc2 := (1-(p.1.1:ℝ)) • doubleCapNativeNormal (t p)+(p.1.1:ℝ) • torusBaseE0
  have hucont : Continuous (fun p : Mid => (p.1.1:ℝ)) := continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val)
  have hvcont : Continuous v := ((continuous_const.sub hucont).smul
    (doubleCapNativeNormal_continuous.comp htcont)).add (hucont.smul continuous_const)
  have hvle (p : Mid) : ‖v p‖ ≤ 1 := by
    have h0 : 0 ≤ (p.1.1:ℝ) := p.1.1.2.1
    have h1 : (p.1.1:ℝ) ≤ 1 := p.1.1.2.2
    change ‖(1-(p.1.1:ℝ)) • doubleCapNativeNormal (t p)+(p.1.1:ℝ) • torusBaseE0‖ ≤ 1
    calc _ ≤ ‖(1-(p.1.1:ℝ)) • doubleCapNativeNormal (t p)‖+‖(p.1.1:ℝ) • torusBaseE0‖ := norm_add_le _ _
      _ = (1-(p.1.1:ℝ))*‖doubleCapNativeNormal (t p)‖+(p.1.1:ℝ) := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg h0,norm_torusBaseE0,mul_one]
      _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (doubleCapNativeNormal_norm_le (ht p)))]
  let φ (p : Mid) : Euc2 := doubleCapPhi α (t p)
  have hφcont : Continuous φ := (doubleCapPhi_continuous α).comp htcont
  let point (p : Mid) : Euc4 := torusThickMap (θ p) (φ p) (v p)
  have hpoint (p : Mid) : point p ∈ modelPuncturedTorus4D :=
    doubleCapTorusPoint_mem hα (ht p) ⟨θ p,mem_sphere_zero_iff_norm.mpr (hθ p)⟩
      ⟨v p,mem_closedBall_zero_iff.mpr (hvle p)⟩
  have hpointCont : Continuous point := by
    unfold point torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.comp hvcont))).smul hθcont).prodMk
      ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hvcont))).smul hφcont))
  let B (p : W) : M := F (doubleCapSphereSource p.2)
  have hB : Continuous B := F.continuous.comp (doubleCapSphereSource_continuous.comp continuous_snd)
  let C (p : Mid) : M := S.torusMap j (point p)
  have hC : Continuous C := (S.contMDiffOn_torusMap j).continuousOn.comp_continuous hpointCont
    (fun p => S.torus_subset_dom j (hpoint p))
  -- At the straightened normal direction, the annulus is precisely the
  -- cap's boundary at the corresponding parallel offset.
  have hStraight (p : Mid) (hv : v p = torusBaseE0) : C p = B p.1 := by
    let s := doubleCapSphereSource p.1.2
    let q : attachingRegion := ⟨doubleCapHandle α hα s,mem_sphere_zero_iff_norm.mpr (hθ p)⟩
    have hBq : B p.1 = (S.toThickened.basisA j).map q := D.disc.agrees_boundary q
    rw [hBq,S.basisA_eq j]
    change S.torusMap j (torusThickMap (θ p) (φ p) (v p)) = S.torusMap j (torusBasisAMap q)
    rw [hv]
    apply congrArg (S.torusMap j)
    have h0 : (q.1.2:Euc2) 0 = t p*Real.sin α := by
      change doubleCapNormal α p.1.2.1 0 = _
      simp [doubleCapNormal,doubleCapLat_eq_mid p.2,t,torusBaseE0]
    have h1 : (q.1.2:Euc2) 1 = 0 := by
      change doubleCapNormal α p.1.2.1 1 = 0
      simp [doubleCapNormal,torusBaseE0]
    unfold torusBasisAMap
    rw [h0,h1,mul_zero,rotAngle2D_zero]
    change torusThickMap (θ p) (doubleCapPhi α (t p)) torusBaseE0 =
      torusThickMap (θ p) (rotAngle2D ((1/8:ℝ)*(t p*Real.sin α)) torusAntiE0) torusBaseE0
    unfold doubleCapPhi
    rw [mul_assoc]
  have hSeam (p : W) (hm : p ∈ Mid) (ho : p ∈ Out) : C ⟨p,hm⟩ = B p := by
    have habs : |p.2.1 2| = 1/2 := le_antisymm hm ho
    have hlat : p.2.1 2=-(1/2:ℝ) ∨ p.2.1 2=1/2 := by
      by_cases h : 0 ≤ p.2.1 2
      · right; rwa [abs_of_nonneg h] at habs
      · left; rw [abs_of_neg (lt_of_not_ge h)] at habs; linarith
    have hn : doubleCapNativeNormal (t ⟨p,hm⟩) = torusBaseE0 := by
      rcases hlat with h|h
      · have he : t ⟨p,hm⟩ = -1 := by dsimp [t]; rw [h]; norm_num
        rw [he,doubleCapNativeNormal_bot]
      · have he : t ⟨p,hm⟩ = 1 := by dsimp [t]; rw [h]; norm_num
        rw [he,doubleCapNativeNormal_top]
    apply hStraight
    dsimp [v]
    rw [hn,←add_smul]
    simp
  let g (p : W) : M := if hm : p∈Mid then C ⟨p,hm⟩ else B p
  have hgMid : ContinuousOn g Mid := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Mid.domRestrict g=C := by funext p; exact dite_eq_left p.2
    rw [he]; exact hC
  have hgOut : ContinuousOn g Out := hB.continuousOn.congr fun p hp => by
    by_cases hm : p∈Mid
    · rw [show g p=C ⟨p,hm⟩ from dite_eq_left hm]
      exact hSeam p hm hp
    · exact dite_eq_right hm
  have hCover : Mid ∪ Out = univ := by
    ext p
    simp only [mem_union,mem_univ,iff_true]
    exact le_total |p.2.1 2| (1/2)
  have hg : Continuous g := continuousOn_univ.mp (hCover ▸ hgMid.union_of_isClosed hgOut hMid hOut)
  let A : C(unitInterval × SphereS2,M) := ⟨g,hg⟩
  have hA1 (s : SphereS2) : A (1,s) = F (doubleCapSphereSource s) := by
    change g (1,s) = B (1,s)
    by_cases hm : (1,s) ∈ Mid
    · rw [show g (1,s)=C ⟨(1,s),hm⟩ from dite_eq_left hm]
      apply hStraight
      simp [v]
    · exact dite_eq_right hm
  obtain ⟨H,hH,hHsub⟩ := exists_ball3_of_boundary_sphereHomotopy A F hA1
  have hFsub : range F ⊆ range D.disc.framing := by
    rintro _ ⟨x,rfl⟩
    exact ⟨doubleCapHandle α hα x,rfl⟩
  have hAsub : range A ⊆ range D.disc.framing ∪ (S.torusMap j '' modelPuncturedTorus4D) := by
    rintro _ ⟨x,rfl⟩
    change g x ∈ _
    by_cases hm : x∈Mid
    · rw [show g x=C ⟨x,hm⟩ from dite_eq_left hm]
      exact Or.inr ⟨point ⟨x,hm⟩,hpoint ⟨x,hm⟩,rfl⟩
    · rw [show g x=B x from dite_eq_right hm]
      exact Or.inl (hFsub ⟨doubleCapSphereSource x.2,rfl⟩)
  refine ⟨H,?_,?_,hHsub.trans (union_subset (hFsub.trans subset_union_left) hAsub)⟩
  · intro s hs
    rw [hH s]
    change g (0,s)=F (doubleCapSphereSource s)
    by_cases hm : (0,s)∈Mid
    · rw [show g (0,s)=C ⟨(0,s),hm⟩ from dite_eq_left hm]
      exact hSeam _ hm hs
    · exact dite_eq_right hm
  · intro s hs
    rw [hH s]
    change g (0,s) = _
    have hm : (0,s)∈Mid := hs
    rw [show g (0,s)=C ⟨(0,s),hm⟩ from dite_eq_left hm]
    change S.torusMap j (torusThickMap (doubleCapBase s.1) (doubleCapPhi α (2*s.1 2))
      (v ⟨(0,s),hm⟩)) = _
    have hv : v ⟨(0,s),hm⟩ = doubleCapNativeNormal (2*s.1 2) := by simp [v,t]
    rw [hv,doubleCapNative_eq_linkingAnnulus α ρ s hs]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.exists_nativeDoubledCap_nullFill
