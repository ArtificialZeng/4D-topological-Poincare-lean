import Poincare4DModern.Core.SmoothCInfDET
import Poincare4DModern.DiffTop.Smooth4DApproximation
import Poincare4DModern.DiffTop.SardTransversality
import Mathlib.Topology.MetricSpace.Thickening

/-! Smooth globalization of framed sphere germs. In contrast to disk
handles, a local smooth sphere framing need not extend globally: a
nullhomotopy of its zero section is needed. The first lemmas implement
the relative smooth approximation step on a compact Euclidean source
and the radial clamp used to globalize that approximation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private def sphereGlobalClamp {k : ℕ} (R : ℝ) (x : Euc k) : Euc k :=
  (1-Real.smoothTransition ((‖x‖^2-R^2)/((R+1)^2-R^2))) • x

private theorem sphereGlobalClamp_cd {k : ℕ} (R : ℝ) :
    ContDiff ℝ ∞ (sphereGlobalClamp (k:=k) R) := by
  unfold sphereGlobalClamp
  have h : ContDiff ℝ ∞ (fun x : Euc k => (‖x‖^2-R^2)/((R+1)^2-R^2)) :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp h)).smul contDiff_id

private theorem sphereGlobalClamp_eq {k : ℕ} {R : ℝ} (hR : 0 < R) {x : Euc k}
    (hx : ‖x‖ ≤ R) : sphereGlobalClamp R x = x := by
  unfold sphereGlobalClamp
  have hden : 0 < (R+1)^2-R^2 := by nlinarith
  have hnum : ‖x‖^2-R^2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),sub_zero,one_smul]

private theorem sphereGlobalClamp_bound {k : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc k) :
    ‖sphereGlobalClamp R x‖ ≤ R+1 := by
  let t : ℝ := (‖x‖^2 - R^2)/((R+1)^2-R^2)
  have hden : 0 < (R+1)^2-R^2 := by nlinarith
  by_cases hx : ‖x‖ ≤ R+1
  · have hn : 0 ≤ 1-Real.smoothTransition t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hl : 1-Real.smoothTransition t ≤ 1 := by linarith [Real.smoothTransition.nonneg t]
    change ‖(1-Real.smoothTransition t) • x‖ ≤ R+1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact (by simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg x) :
      (1-Real.smoothTransition t)*‖x‖ ≤ ‖x‖).trans hx
  · have ht : 1 ≤ t := by
      dsimp [t]
      rw [one_le_div hden]
      have hx' : R+1 < ‖x‖ := lt_of_not_ge hx
      nlinarith [norm_nonneg x]
    change ‖(1-Real.smoothTransition t) • x‖ ≤ R+1
    rw [Real.smoothTransition.one_of_one_le ht,sub_self,zero_smul,norm_zero]
    linarith

/-- A continuous manifold-valued extension already smooth near a
compact set can be made globally smooth with the *entire original
smooth germ* fixed there. The relative compact approximation from
`Smooth4DApproximation` is followed by a globally smooth radial clamp. -/
theorem exists_globalSmooth_germ_of_continuous_extension
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {k : ℕ} {f : Euc k → M} (hf : Continuous f)
    {K : Set (Euc k)} (hK : IsCompact K) {W : Set (Euc k)} (hW : IsOpen W) (hKW : K ⊆ W)
    (hfW : ContMDiffOn (𝓘(ℝ,Euc k)) (𝓘(ℝ,Euc4)) ∞ f W) :
    ∃ (g : Euc k → M) (V : Set (Euc k)),
      IsOpen V ∧ K ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc k)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g f V := by
  obtain ⟨R₀,hR₀⟩ := hK.isBounded.subset_ball (0:Euc k)
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hKR : K ⊆ ball (0:Euc k) R := hR₀.trans (ball_subset_ball (le_max_right _ _))
  obtain ⟨δ,hδ,hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨g,U,hU,hCU,_,_,hgU,hgA,_,_⟩ := exists_rel_smooth_approx_manifold hf
    (isCompact_closedBall (0:Euc k) (R+1)) isOpen_univ (subset_univ _)
    (A := Metric.cthickening δ K) (V₀ := W) Metric.isClosed_cthickening hW hδW hfW
    (ε:=1) zero_lt_one
  let V := ball (0:Euc k) R ∩ Metric.thickening δ K
  have hV : IsOpen V := isOpen_ball.inter Metric.isOpen_thickening
  have hKV : K ⊆ V := fun x hx => ⟨hKR hx, Metric.self_subset_thickening hδ _ hx⟩
  let G := g ∘ sphereGlobalClamp (k:=k) R
  have hG : ContMDiff (𝓘(ℝ,Euc k)) (𝓘(ℝ,Euc4)) ∞ G := by
    apply contMDiffOn_univ.mp
    exact hgU.comp (sphereGlobalClamp_cd (k:=k) R).contMDiff.contMDiffOn
      (fun x _ => hCU (mem_closedBall_zero_iff.mpr (sphereGlobalClamp_bound hR x)))
  refine ⟨G,V,hV,hKV,hG,fun x hx => ?_⟩
  change g (sphereGlobalClamp R x) = f x
  rw [sphereGlobalClamp_eq hR (mem_ball_zero_iff.mp hx.1).le]
  exact hgA x (Metric.thickening_subset_cthickening _ _ hx.2)

/-- Product-source version for the ambient domain of a
framed sphere (`Euc 3 × Euc 2`, dimension five). -/
theorem exists_globalSmooth_productSphere_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {f : Euc3 × Euc2 → M} (hf : Continuous f)
    {K : Set (Euc3 × Euc2)} (hK : IsCompact K) {W : Set (Euc3 × Euc2)} (hW : IsOpen W) (hKW : K ⊆ W)
    (hfW : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ f W) :
    ∃ (g : Euc3 × Euc2 → M) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ K ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g f V := by
  let e : (Euc3 × Euc2) ≃L[ℝ] Euc 5 := prodEucEquiv (by norm_num)
  let F := f ∘ e.symm
  let A := e '' K
  let U := e.symm ⁻¹' W
  have hA : IsCompact A := hK.image e.continuous
  have hU : IsOpen U := hW.preimage e.symm.continuous
  have hAU : A ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    change e.symm (e x) ∈ W
    rw [e.symm_apply_apply]
    exact hKW hx
  have hFU : ContMDiffOn (𝓘(ℝ,Euc 5)) (𝓘(ℝ,Euc4)) ∞ F U :=
    hfW.comp e.symm.contDiff.contMDiff.contMDiffOn fun _ h => h
  obtain ⟨G,V,hV,hAV,hG,hEq⟩ := exists_globalSmooth_germ_of_continuous_extension
    (hf.comp e.symm.continuous) hA hU hAU hFU
  let V' := e ⁻¹' V
  refine ⟨G ∘ e,V',hV.preimage e.continuous,fun x hx => hAV ⟨x,hx,rfl⟩,
    hG.comp e.contDiff.contMDiff,fun x hx => ?_⟩
  change G (e x) = f x
  rw [hEq hx]
  change f (e.symm (e x)) = _
  rw [e.symm_apply_apply]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_globalSmooth_germ_of_continuous_extension
#print axioms Poincare4DModern.Core.exists_globalSmooth_productSphere_germ

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Compact thickened source shell of a framed sphere in its ambient
five-dimensional smooth extension domain. -/
def sphereFrameShell : Set (Euc3 × Euc2) :=
  sphere (0:Euc3) 1 ×ˢ closedBall (0:Euc2) 1

abbrev SphereFillBall3 := ↥(closedBall (0:Euc3) 1)

lemma isCompact_sphereFrameShell : IsCompact sphereFrameShell :=
  (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

private lemma sphereExt_radialNorm_dist {k : ℕ} (x : Euc k) (hx : 0 < ‖x‖)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖(R/‖x‖) • x‖ = R ∧ dist x ((R/‖x‖) • x) = |‖x‖-R| := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hR,abs_of_pos hx,div_mul_cancel₀ _ hx.ne']
  · rw [dist_eq_norm,show x-(R/‖x‖) • x=(1-R/‖x‖) • x by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,show (1-R/‖x‖)=(‖x‖-R)/‖x‖ by field_simp [hx.ne'],
      abs_div,abs_of_pos hx,div_mul_cancel₀ _ hx.ne']

/-- Compactness of the thickened source shell gives a common radial band
on which the originally specified local smooth frame is defined. -/
theorem exists_sphereFrameShell_radialRoom {W : Set (Euc3 × Euc2)} (hW : IsOpen W)
    (hKW : sphereFrameShell ⊆ W) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧
      (∀ z : Euc3 × Euc2, 1-d ≤ ‖z.1‖ → ‖z.1‖ ≤ 1+d → ‖z.2‖ ≤ 1+d → z ∈ W) := by
  obtain ⟨a,ha,hroom⟩ := isCompact_sphereFrameShell.exists_thickening_subset_open hW hKW
  let d : ℝ := min (a/2) (1/8)
  have hd : 0 < d := lt_min (half_pos ha) (by norm_num)
  have hd8 : d ≤ 1/8 := min_le_right _ _
  have hda : d < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  refine ⟨d,hd,hd8,fun z hlo hhi hv => ?_⟩
  have hxpos : 0 < ‖z.1‖ := by linarith
  let x₀ : Euc3 := (1/‖z.1‖) • z.1
  have hX := sphereExt_radialNorm_dist z.1 hxpos (R:=1) zero_le_one
  have hx₀ : x₀ ∈ sphere (0:Euc3) 1 := mem_sphere_zero_iff_norm.mpr hX.1
  have hxDist : dist z.1 x₀ ≤ d := by
    change dist z.1 ((1/‖z.1‖) • z.1) ≤ d
    rw [hX.2,abs_le]
    constructor <;> linarith
  let v₀ : Euc2 := if ‖z.2‖ ≤ 1 then z.2 else (1/‖z.2‖) • z.2
  have hv₀ : v₀ ∈ closedBall (0:Euc2) 1 ∧ dist z.2 v₀ ≤ d := by
    by_cases hz : ‖z.2‖ ≤ 1
    · simp only [v₀,hz,ite_true,dist_self]
      exact ⟨mem_closedBall_zero_iff.mpr hz,hd.le⟩
    · have hp : 0 < ‖z.2‖ := by linarith [lt_of_not_ge hz]
      have hY := sphereExt_radialNorm_dist z.2 hp (R:=1) zero_le_one
      simp only [v₀,hz,ite_false]
      refine ⟨mem_closedBall_zero_iff.mpr hY.1.le,?_⟩
      rw [hY.2,abs_le]
      constructor <;> linarith [lt_of_not_ge hz]
  apply hroom
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(x₀,v₀),⟨hx₀,hv₀.1⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hxDist.trans_lt hda,hv₀.2.trans_lt hda⟩

/-- A continuous three-ball filling of the zero section of a local
framed sphere supplies a genuine globally continuous map in the entire
ambient product source, preserving its local framing on an open
neighborhood of the compact shell.

The radial transition retracts the normal variable to zero before the
source sphere radius passes below the local frame band, and then uses
the given null filling in the remaining inner ball. This hypothesis is
essential: an arbitrary pair of glued disks need not have such a fill. -/
theorem exists_continuous_sphere_extension_of_nullFill
    {M : Type} [TopologicalSpace M]
    {F : Euc3 × Euc2 → M} {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W) (hF : ContinuousOn F W)
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = F (s.1,0)) :
    ∃ (f : C(Euc3 × Euc2,M)) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ sphereFrameShell ⊆ V ∧ V ⊆ W ∧ EqOn f F V := by
  classical
  obtain ⟨d,hd,hd8,hBand⟩ := exists_sphereFrameShell_radialRoom hW hKW
  let a : ℝ := 1-d
  let b : ℝ := 1-d/2
  let R : ℝ := 1+d
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hR : 1 < R := by dsimp [R]; linarith
  let clamp (v : Euc2) : Euc2 := (R/max R ‖v‖) • v
  have hcden (v : Euc2) : 0 < max R ‖v‖ := (zero_lt_one.trans hR).trans_le (le_max_left _ _)
  have hccont : Continuous clamp :=
    (continuous_const.div₀ (continuous_const.max continuous_norm) (fun v => (hcden v).ne')).smul continuous_id
  have hcEq (v : Euc2) (hv : ‖v‖ ≤ R) : clamp v = v := by
    dsimp [clamp]
    rw [max_eq_left hv,div_self (zero_lt_one.trans hR).ne',one_smul]
  have hcNorm (v : Euc2) : ‖clamp v‖ ≤ R := by
    by_cases hv : ‖v‖ ≤ R
    · rwa [hcEq v hv]
    · have hp : 0 < ‖v‖ := (zero_lt_one.trans hR).trans (lt_of_not_ge hv)
      dsimp [clamp]
      rw [max_eq_right (le_of_not_ge hv)]
      exact (sphereExt_radialNorm_dist v hp (zero_lt_one.trans hR).le).1.le
  let Inner : Set (Euc3 × Euc2) := {z | ‖z.1‖ ≤ a}
  let Outer : Set (Euc3 × Euc2) := {z | a ≤ ‖z.1‖}
  have hInner : IsClosed Inner := isClosed_le continuous_fst.norm continuous_const
  have hOuter : IsClosed Outer := isClosed_le continuous_const continuous_fst.norm
  have hX : Continuous (fun z : Outer => z.1.1) := continuous_fst.comp continuous_subtype_val
  have hY : Continuous (fun z : Outer => z.1.2) := continuous_snd.comp continuous_subtype_val
  have hpos (z : Outer) : 0 < ‖z.1.1‖ := ha.trans_le z.2
  let τ (z : Outer) : ℝ := min 1 ((‖z.1.1‖-a)/(b-a))
  have hτcont : Continuous τ := continuous_const.min ((hX.norm.sub continuous_const).div_const (b-a))
  have hτ0 (z : Outer) : 0 ≤ τ z := le_min zero_le_one
    (div_nonneg (sub_nonneg.mpr z.2) (sub_nonneg.mpr hab.le))
  have hτ1 (z : Outer) : τ z ≤ 1 := min_le_left _ _
  let r (z : Outer) : ℝ := (1-τ z) + τ z * min ‖z.1.1‖ R
  have hrcont : Continuous r := (continuous_const.sub hτcont).add
    (hτcont.mul (hX.norm.min continuous_const))
  have hrlo (z : Outer) : a ≤ r z := by
    have hmin : a ≤ min ‖z.1.1‖ R := le_min z.2 (by linarith [hab,hb,hR])
    have ha1 : a ≤ 1 := by linarith
    dsimp [r]
    nlinarith [mul_nonneg (hτ0 z) (sub_nonneg.mpr hmin),
      mul_nonneg (sub_nonneg.mpr (hτ1 z)) (sub_nonneg.mpr ha1)]
  have hrhi (z : Outer) : r z ≤ R := by
    have hmin : min ‖z.1.1‖ R ≤ R := min_le_right _ _
    dsimp [r]
    nlinarith [mul_nonneg (hτ0 z) (sub_nonneg.mpr hmin),
      mul_nonneg (sub_nonneg.mpr (hτ1 z)) (sub_nonneg.mpr hR.le)]
  let out (z : Outer) : Euc3 × Euc2 := ((r z/‖z.1.1‖) • z.1.1, τ z • clamp z.1.2)
  have houtcont : Continuous out :=
    ((hrcont.div₀ hX.norm (fun z => (hpos z).ne')).smul hX).prodMk
      (hτcont.smul (hccont.comp hY))
  have houtW (z : Outer) : out z ∈ W := by
    have hrnorm : ‖(out z).1‖ = r z :=
      (sphereExt_radialNorm_dist z.1.1 (hpos z) (ha.trans_le (hrlo z)).le).1
    apply hBand
    · rw [hrnorm]; exact hrlo z
    · rw [hrnorm]; exact hrhi z
    · change ‖τ z • clamp z.1.2‖ ≤ R
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hτ0 z)]
      calc τ z * ‖clamp z.1.2‖ ≤ 1 * ‖clamp z.1.2‖ := mul_le_mul_of_nonneg_right (hτ1 z) (norm_nonneg _)
        _ ≤ R := by simpa using hcNorm z.1.2
  have hOuterF : Continuous (fun z : Outer => F (out z)) := hF.comp_continuous houtcont houtW
  let inn (z : Inner) : SphereFillBall3 :=
    ⟨a⁻¹ • z.1.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha, mul_one]
      exact z.2)⟩
  have hInn : Continuous inn := ((continuous_fst.comp continuous_subtype_val).const_smul a⁻¹).subtype_mk _
  have hInnerF : Continuous (H ∘ inn) := H.continuous.comp hInn
  have hOutside (z : Euc3 × Euc2) (hz : z ∉ Inner) : z ∈ Outer := by
    change ¬ ‖z.1‖ ≤ a at hz
    exact le_of_not_ge hz
  let f (z : Euc3 × Euc2) : M := if hz : z ∈ Inner then H (inn ⟨z,hz⟩)
    else F (out ⟨z,hOutside z hz⟩)
  have hGlue (z : Euc3 × Euc2) (hi : z ∈ Inner) (ho : z ∈ Outer) :
      H (inn ⟨z,hi⟩) = F (out ⟨z,ho⟩) := by
    have hn : ‖z.1‖ = a := le_antisymm hi ho
    let y : Outer := ⟨z,ho⟩
    have hτ : τ y=0 := by simp [τ,y,hn]
    have hr : r y=1 := by simp [r,hτ]
    let s : SphereS2 := ⟨a⁻¹ • z.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hn,inv_mul_cancel₀ ha.ne'])⟩
    have hEq : out y = (s.1,(0:Euc2)) := by
      unfold out
      rw [hτ,hr]
      change ((1/‖z.1‖) • z.1,0 • clamp z.2)=(a⁻¹ • z.1,0)
      rw [hn,one_div,zero_smul]
    change H (inn ⟨z,hi⟩) = F (out y)
    rw [hEq]
    exact hH s
  have hfI : ContinuousOn f Inner := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Inner.domRestrict f = H ∘ inn := by funext z; exact dite_eq_left z.2
    rw [he]
    exact hInnerF
  have hfO : ContinuousOn f Outer := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Outer.domRestrict f = fun z => F (out z) := by
      funext z
      by_cases hz : z.1 ∈ Inner
      · change f z.1 = F (out z)
        rw [show f z.1 = H (inn ⟨z.1,hz⟩) from dite_eq_left hz]
        exact hGlue z.1 hz z.2
      · exact dite_eq_right hz
    rw [he]
    exact hOuterF
  have hCover : Inner ∪ Outer = univ := by
    ext z
    simp only [mem_union,mem_univ,iff_true]
    exact le_total ‖z.1‖ a
  have hf : Continuous f := continuousOn_univ.mp (hCover ▸ hfI.union_of_isClosed hfO hInner hOuter)
  let V : Set (Euc3 × Euc2) := {z | b < ‖z.1‖ ∧ ‖z.1‖ < R ∧ ‖z.2‖ < R}
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hKV : sphereFrameShell ⊆ V := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz.1
    have hv := mem_closedBall_zero_iff.mp hz.2
    exact ⟨hn.symm ▸ hb,hn.symm ▸ hR,hv.trans_lt hR⟩
  have hVW : V ⊆ W := fun z hz => hBand z (hab.le.trans hz.1.le) hz.2.1.le hz.2.2.le
  refine ⟨⟨f,hf⟩,V,hVo,hKV,hVW,fun z hz => ?_⟩
  have hnI : z ∉ Inner := by intro hi; change ‖z.1‖ ≤ a at hi; linarith [hz.1,hab]
  let y : Outer := ⟨z,hOutside z hnI⟩
  have hτ : τ y=1 := by
    dsimp [τ,y]
    exact min_eq_left ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hz.1]))
  have hr : r y=‖z.1‖ := by
    simp [r,hτ,y,min_eq_left hz.2.1.le]
  have hout : out y=z := by
    unfold out
    rw [hr,hτ]
    change ((‖z.1‖/‖z.1‖) • z.1,1 • clamp z.2)=z
    have hp : 0 < ‖z.1‖ := ha.trans (hab.trans hz.1)
    rw [div_self hp.ne',one_smul,one_smul,hcEq z.2 hz.2.2.le]
  change f z=F z
  rw [show f z=F (out y) from dite_eq_right hnI,hout]

/-- A local smooth thickened sphere with an explicit continuous null
filling of its core admits a global smooth extension fixing its entire
local germ around the thickened source sphere. -/
theorem exists_globalSmooth_sphere_of_nullFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {F : Euc3 × Euc2 → M} {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ F W)
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = F (s.1,0)) :
    ∃ (g : Euc3 × Euc2 → M) (V : Set (Euc3 × Euc2)),
      IsOpen V ∧ sphereFrameShell ⊆ V ∧ ContMDiff (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ g ∧ EqOn g F V := by
  obtain ⟨f,U,hU,hKU,hUW,hEq⟩ := exists_continuous_sphere_extension_of_nullFill hW hKW hF.continuousOn H hH
  have hfU : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ f U :=
    (hF.mono hUW).congr hEq
  obtain ⟨g,V,hV,hKV,hg,hgf⟩ := exists_globalSmooth_productSphere_germ
    f.continuous isCompact_sphereFrameShell hU hKU hfU
  refine ⟨g,V ∩ U,hV.inter hU,subset_inter hKV hKU,hg,fun p hp => ?_⟩
  exact (hgf hp.1).trans (hEq hp.2)

set_option maxHeartbeats 800000 in
/-- Upgrade a genuine local framed sphere to `CInfFramedSphere`, without
assuming that an arbitrary glued sphere extends. The null fill of its
core and the local smooth germ are explicit inputs. -/
theorem FramedImmersedSphere.exists_CInfFramedSphere_of_local_smooth_and_nullFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (g : FramedImmersedSphere M K)
    (F : Euc3 × Euc2 → M) {W : Set (Euc3 × Euc2)}
    (hW : IsOpen W) (hKW : sphereFrameShell ⊆ W)
    (hF : ContMDiffOn (𝓘(ℝ,Euc3 × Euc2)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hMatch : ∀ (s : SphereS2) (v : ClosedD2), F (s.1,v.1) = g.framing (s,v))
    (H : C(SphereFillBall3,M))
    (hH : ∀ s : SphereS2, H ⟨s.1,sphere_subset_closedBall s.2⟩ = g.core s) :
    ∃ (G : CInfFramedSphere M K) (V : Set (Euc3 × Euc2)),
      G.toFramedImmersedSphere = g ∧ IsOpen V ∧ sphereFrameShell ⊆ V ∧ EqOn G.extMap F V := by
  have hh (s : SphereS2) : H ⟨s.1,sphere_subset_closedBall s.2⟩ = F (s.1,0) :=
    (hH s).trans (hMatch s ⟨0,mem_closedBall_self zero_le_one⟩).symm
  obtain ⟨E,V,hV,hKV,hEd,hEq⟩ := exists_globalSmooth_sphere_of_nullFill hW hKW hF H hh
  have hEval (s : SphereS2) (v : ClosedD2) : E (s.1,v.1) = g.framing (s,v) := by
    have hp : (s.1,v.1) ∈ sphereFrameShell := ⟨s.2,v.2⟩
    exact (hEq (hKV hp)).trans (hMatch s v)
  let G : CInfFramedSphere M K :=
    { toFramedImmersedSphere := g
      extMap := E
      contMDiff_extMap := hEd
      extMap_eq := hEval }
  exact ⟨G,V,rfl,hV,hKV,hEq⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_sphereFrameShell_radialRoom
#print axioms Poincare4DModern.Core.exists_continuous_sphere_extension_of_nullFill
#print axioms Poincare4DModern.Core.exists_globalSmooth_sphere_of_nullFill
#print axioms Poincare4DModern.Core.FramedImmersedSphere.exists_CInfFramedSphere_of_local_smooth_and_nullFill
