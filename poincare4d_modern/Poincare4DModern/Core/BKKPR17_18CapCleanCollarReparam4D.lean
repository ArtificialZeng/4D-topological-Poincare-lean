import Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

/-! A regular cap has an actual self-intersection-free boundary tube.
Move its clean collar to the entire outer half disk by a smooth
diffeomorphism fixing the boundary pointwise, without losing any
original cap core. This supplies the compact injective inner annulus
required by the stronger relative gluing theorem. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open Poincare4DModern.DiffTop

/-- Lift a global smooth base reparametrization without changing any
normal coordinate. -/
def capBaseReparam4D (φ : SmoothEucDiffeo 2) : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (φ.toEquiv (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
      invFun := fun z => euc2ProdToEuc4 (φ.toEquiv.symm (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
      left_inv := by
        intro z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,φ.toEquiv.symm_apply_apply,
          euc2ProdToEuc4_euc4ToEuc2Prod]
      right_inv := by
        intro z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,φ.toEquiv.apply_symm_apply,
          euc2ProdToEuc4_euc4ToEuc2Prod] }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((φ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((φ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

lemma capBaseReparam4D_pair (φ : SmoothEucDiffeo 2) (z : Euc4) :
    euc4ToEuc2Prod ((capBaseReparam4D φ).toEquiv z) =
      (φ.toEquiv (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) :=
  euc4ToEuc2Prod_euc2ProdToEuc4 _

lemma capBaseReparam4D_zero (φ : SmoothEucDiffeo 2) (u : Euc2) :
    (capBaseReparam4D φ).toEquiv (zeroLocPush u) = zeroLocPush (φ.toEquiv u) := by
  change euc2ProdToEuc4 (φ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

private theorem capRadialScaleOuter {r : ℝ} (hr : 1/2 < r) (hr1 : r < 1) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ u : Euc2, ‖u‖ = 1 → φ.toEquiv u = u) ∧
      (∀ u : Euc2, ‖φ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1) ∧
      (∀ u : Euc2, ‖φ.toEquiv u‖ < 1 ↔ ‖u‖ < 1) ∧
      (∀ u : Euc2, ‖φ.toEquiv u‖ < r ↔ ‖u‖ < 1/2) ∧
      (∀ u : Euc2, ‖u‖ ≤ 1/2 → φ.toEquiv u = (2*r) • u) := by
  let R : ℝ := (1+r)/2
  obtain ⟨φ,hfix,hscale⟩ := exists_local_radial_scale_2d (0:Euc2)
    (ρ₀ := 1/2) (ρ₁ := r) (R := R) (by norm_num) (by linarith)
    (max_lt (by dsimp [R]; linarith) (by dsimp [R]; linarith))
  have hfix' (u : Euc2) (hu : R ≤ ‖u‖) : φ.toEquiv u = u :=
    hfix u (by simpa using hu)
  have hs (u : Euc2) (hu : ‖u‖ ≤ 1/2) : φ.toEquiv u = (2*r) • u := by
    simpa [show r / (1/2:ℝ) = 2*r by ring] using hscale u hu
  have hpres (u : Euc2) (h : 1 ≤ ‖φ.toEquiv u‖) : φ.toEquiv u = u := by
    have h' := hfix' (φ.toEquiv u) (by dsimp [R]; linarith)
    exact φ.toEquiv.injective h'
  refine ⟨φ,fun u hu => hfix' u (by dsimp [R]; linarith),?_,?_,?_,hs⟩
  · intro u
    constructor
    · intro hu
      by_contra hn
      have hf := hfix' u (by dsimp [R]; linarith [lt_of_not_ge hn])
      rw [hf] at hu
      exact hn hu
    · intro hu
      by_contra hn
      have h := hpres u (le_of_lt (lt_of_not_ge hn))
      rw [h] at hn
      exact hn hu
  · intro u
    constructor
    · intro hu
      by_contra hn
      have hf := hfix' u (by dsimp [R]; linarith [le_of_not_gt hn])
      rw [hf] at hu
      exact hn hu
    · intro hu
      by_contra hn
      have h := hpres u (le_of_not_gt hn)
      rw [h] at hn
      exact hn hu
  · intro u
    constructor
    · intro hu
      let x : Euc2 := (2*r)⁻¹ • φ.toEquiv u
      have ha : 0 < 2*r := by linarith
      have hx : ‖x‖ < 1/2 := by
        rw [show ‖x‖ = (2*r)⁻¹ * ‖φ.toEquiv u‖ by
          simp [x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]]
        rw [inv_mul_eq_div,div_lt_iff₀ ha]
        linarith
      have he := hs x hx.le
      have he' : (2*r) • x = φ.toEquiv u := by
        dsimp [x]; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
      rw [he'] at he
      rw [← φ.toEquiv.injective he]
      exact hx
    · intro hu
      rw [hs u hu.le,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 2*r)]
      nlinarith

section Ambient
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Find a normal half-width and a base radius strictly below one
on which the cap is embedded, every point of its zero sheet there has
a unique original core preimage, and the collar misses a given closed
set disjoint from the attaching circle. No genericity hypothesis
is needed to construct this collar. -/
theorem SmoothCap4D.exists_clean_coreCollar
    (D : SmoothCap4D b) (A : Set M) (hAc : IsClosed A)
    (hA : ∀ θ : BoundaryS1, D.zeroSheetPush θ.1 ∉ A) :
    ∃ (r ρ : ℝ), 1/2 < r ∧ r < 1 ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      InjOn D.disc.extMap {z : Euc4 | r ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ∧
      (∀ u ∈ ClosedD2, r ≤ ‖u‖ → ∀ v ∈ ClosedD2,
        D.zeroSheetPush u = D.zeroSheetPush v → v = u) ∧
      (∀ u ∈ ClosedD2, r ≤ ‖u‖ → D.zeroSheetPush u ∉ A) := by
  let L := sphere (0:Euc2) 1
  have hLc : IsCompact L := isCompact_sphere _ _
  have hLD : L ⊆ ClosedD2 := sphere_subset_closedBall
  have hNoSelf (u : Euc2) (hu : u ∈ L) (v : Euc2) (hv : v ∈ ClosedD2)
      (he : D.zeroSheetPush u = D.zeroSheetPush v) : v = u :=
    D.zeroSheetPush_boundary_unique (mem_sphere_zero_iff_norm.mp hu) hv he
  obtain ⟨W,inv,hWo,hFwo,hInv,hLeft,hRight,hLW,hWV,hPre,hCore⟩ :=
    D.exists_zeroSheet_openChart L hLc hLD hNoSelf Aᶜ hAc.isOpen_compl
      (fun u hu => hA ⟨u,hu⟩)
  let Q := zeroLocPush '' L
  have hQc : IsCompact Q :=
    hLc.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hQW : Q ⊆ W := by rintro _ ⟨u,hu,rfl⟩; exact hLW u hu
  obtain ⟨η,hη,hηW⟩ := hQc.exists_thickening_subset_open hWo hQW
  let ρ : ℝ := min (η/8) (1/8)
  let r : ℝ := 1-ρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ8 : ρ ≤ 1/8 := min_le_right _ _
  have hρη : ρ ≤ η/8 := min_le_left _ _
  have hr : 1/2 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hTube (z : Euc4) (hz : r ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ) : z ∈ W := by
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    have hu : 0 < ‖u‖ := by dsimp [u]; linarith [hz.1]
    let θ := ‖u‖⁻¹ • u
    have hθ : ‖θ‖ = 1 := by
      dsimp [θ]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']
    have hθu : ‖u‖ • θ = u := by
      dsimp [θ]; rw [smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
    have hdistu : ‖u-θ‖ = 1-‖u‖ := by
      have he : u-θ = (‖u‖-1) • θ := by
        rw [sub_smul,one_smul,hθu]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by dsimp [u]; linarith [hz.2.1]),hθ,mul_one,neg_sub]
    apply hηW
    rw [Metric.mem_thickening_iff]
    refine ⟨zeroLocPush θ,⟨θ,mem_sphere_zero_iff_norm.mpr hθ,rfl⟩,?_⟩
    rw [dist_eq_norm,←euc2ProdToEuc4_euc4ToEuc2Prod z]
    change ‖euc2ProdToEuc4 (u,v) - euc2ProdToEuc4 (θ,0)‖ < η
    have hh := norm_euc2ProdToEuc4_sub_le u v θ 0
    rw [hdistu,sub_zero] at hh
    dsimp [r] at hz
    dsimp [u,v] at hh
    linarith [hz.1,hz.2.2]
  have hW_inj : InjOn D.disc.extMap W := fun z hz w hw he => by
    rw [← hLeft z hz,← hLeft w hw,he]
  have hAxis (u : Euc2) (hu : u ∈ ClosedD2) (hr' : r ≤ ‖u‖) : zeroLocPush u ∈ W := by
    apply hTube
    rw [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]
    exact ⟨hr',mem_closedBall_zero_iff.mp hu,hρ0.le⟩
  refine ⟨r,ρ,hr,hr1,hρ0,by linarith,fun z hz w hw he =>
    hW_inj (hTube z hz) (hTube w hw) he,?_,?_⟩
  · intro u hu hr' v hv he
    have hvW : zeroLocPush v ∈ W := by
      apply hPre ⟨v,hv⟩
      exact ⟨zeroLocPush u,hAxis u hu hr',
        he.trans ((D.zeroSheetPush_eq_core ⟨v,hv⟩))⟩
    have h := hW_inj hvW (hAxis u hu hr') he.symm
    simpa [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
  · intro u hu hr'
    exact hWV ⟨zeroLocPush u,hAxis u hu hr',rfl⟩

/-- Actual base diffeomorphism yielding an injective annulus from
radius 1/2 to 1, entirely clear (on the zero sheet) of any other
original core branch and of the requested closed set. -/
theorem SmoothCap4D.exists_glueReadyReparam
    (D : SmoothCap4D b) (A : Set M) (hAc : IsClosed A)
    (hA : ∀ θ : BoundaryS1, D.zeroSheetPush θ.1 ∉ A) :
    ∃ (φ : SmoothEucDiffeo 2) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ 1/2 ∧
      (∀ u : Euc2, ‖u‖ = 1 → φ.toEquiv u = u) ∧
      (∀ u : Euc2, ‖φ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1) ∧
      (∀ u : Euc2, ‖φ.toEquiv u‖ < 1 ↔ ‖u‖ < 1) ∧
      InjOn (D.disc.extMap ∘ (capBaseReparam4D φ).toEquiv)
        {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ∧
      (∀ u ∈ ClosedD2, 1/2 ≤ ‖u‖ → ∀ v ∈ ClosedD2,
        D.zeroSheetPush (φ.toEquiv u) = D.zeroSheetPush (φ.toEquiv v) → v = u) ∧
      (∀ u ∈ ClosedD2, 1/2 ≤ ‖u‖ → D.zeroSheetPush (φ.toEquiv u) ∉ A) := by
  obtain ⟨r,ρ,hr,hr1,hρ,hρ1,hInj,hNoSelf,hAvoid⟩ := D.exists_clean_coreCollar A hAc hA
  obtain ⟨φ,hFix,hLe,hLt,hRad,_⟩ := capRadialScaleOuter hr hr1
  have hOuter (u : Euc2) (hu : 1/2 ≤ ‖u‖) : r ≤ ‖φ.toEquiv u‖ :=
    le_of_not_gt fun h => (not_lt_of_ge hu) ((hRad u).mp h)
  have hD (u : Euc2) (hu : u ∈ ClosedD2) : φ.toEquiv u ∈ ClosedD2 :=
    mem_closedBall_zero_iff.mpr ((hLe u).mpr (mem_closedBall_zero_iff.mp hu))
  refine ⟨φ,ρ,hρ,hρ1,hFix,hLe,hLt,?_,?_,?_⟩
  · intro z hz w hw he
    have hZ (q : Euc4) (hq : 1/2 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
        ‖(euc4ToEuc2Prod q).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ ρ) :
        (capBaseReparam4D φ).toEquiv q ∈ {z : Euc4 | r ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
      change _ ≤ ‖(euc4ToEuc2Prod ((capBaseReparam4D φ).toEquiv q)).1‖ ∧ _ ∧ _
      rw [capBaseReparam4D_pair]
      exact ⟨hOuter _ hq.1,(hLe _).mpr hq.2.1,hq.2.2⟩
    exact (capBaseReparam4D φ).toEquiv.injective (hInj (hZ z hz) (hZ w hw) he)
  · intro u hu hur v hv he
    exact φ.toEquiv.injective (hNoSelf _ (hD u hu) (hOuter _ hur) _ (hD v hv) he)
  · intro u hu hur
    exact hAvoid _ (hD u hu) (hOuter _ hur)

end Ambient

#print axioms SmoothCap4D.exists_clean_coreCollar
#print axioms SmoothCap4D.exists_glueReadyReparam

end Poincare4DModern.Core
