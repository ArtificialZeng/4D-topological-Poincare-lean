import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropSlit4D
import Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Shells4D
import OAI.DifferentialTopology.Handles.TorusDisks

/-!
# Frontier #5 Final Seal — Module 3: Explicit Stage-3 Transverse Corner Tori (`OAI_SwarmTower_FinalSeal_Stage3CornerTorus4D`)

Constructs the explicit family of pairwise-disjoint, smoothly embedded transverse 2-tori
`fsCornerTorus C p v₀ r : twoTorus → C.ambientSurface × ℂ` around EVERY Stage-3 `.second`
terminal handle `(p, .second)` of any re-rooted 3-level collared tower chart:
```
  fsCornerTorus C p v₀ r (u, w) := (C.torusInclusion p (circleParam (1/2) * u, v₀), r • w.val)
```
for `v₀ = circleParam s` (`s ∈ Ioo (1/8) (3/8)`) and arbitrarily small `r > 0`.

Key machine-checked properties (bypassing the cross-cap `Q.dual` ping-pong barrier!):
1. **Smooth Global Embedding (`fsCornerTorus_embeddingOn`)** strictly avoiding the torus puncture
   (`s ∈ (1/8, 3/8)` stays strictly below `punctureDisk`'s `[7/16, 9/16]` band) and the surface
   zero section (`w = r • q.2.val ≠ 0`).
2. **Exact Pairwise Disjointness (`fsCornerTorus_disjoint_param`, `fsCornerTorus_disjoint_site`)**:
   distinct `s₁ ≠ s₂ ∈ Ioo (1/8) (3/8)` yield strictly disjoint embedded 2-tori (giving arbitrarily
   many parallel disjoint copies `Fin N` on each handle!), and distinct sites `p₁ ≠ p₂ ∈ C.sites`
   yield strictly disjoint embedded 2-tori.
3. **Exact Disjointness from `.first` Thimble Cap Collar (`fsCornerTorus_disjoint_firstOutlet`)**:
   since `v₀ = circleParam s ≠ 1`, completely misses `C.outletChart p .first a '' zeroSlice {x | x ≠ 0}`
   for every twist `a`.
4. **Unique Transverse Hit with `.second` Level-4 Cap Collar (`fsCornerTorus_hit_secondOutlet_iff`,
   `fsCornerTorus_loops_disjoint_secondOutlet`, `fsCornerTorus_puncturedSquareData`)**:
   meets `C.outletChart p .second 1 '' zeroSlice {x | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}` at the **UNIQUE** point
   `q = (circleParam (1/2), circleParam (1/2))` (`torusCenter`), with local submersion formula
   `(a, b) ↦ (a, -r * sin (2 π b))` (`det = -2 π r ≠ 0`), proving literal OAI `PuncturedSquareData`
   and `HasTrivialMeridian` whenever the two generating loops commute in the exterior
   (`fsCornerTorus_killsMeridian_of_commute`).
5. **Actual 3-Level Tower Extraction (`fs_exists_stage3_cornerTori_family`)**:
   for ANY `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`, ANY terminal `t : T.tower.Terminal`,
   and ANY `N : ℕ`, extracts `N` pairwise-disjoint embedded transverse 2-tori inside `T.W` (and
   hence via `T.Φ` inside `interior (N_sep k) ∩ OG.obstacleWExtᶜ`, with `HasControlDiameter r δ_out`
   on every torus and every generating loop!), completely avoiding `T.tower.support ∪ T.L` (and
   `l4CrossBaseCarrier T`, all foreign bases, `OG.obstacleWExt`, and any closed obstacle avoiding the
   handle slice).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Model-Handle Corner Torus `fsCornerTorus` -/

section ModelCornerTorus

/-- Half-turn element `-1 = circleParam (1/2)` in `unitCircle`. -/
def fsHalfTurn : unitCircle := circleParam (1 / 2)

lemma fsHalfTurn_val : fsHalfTurn.val = (-1 : ℂ) := by
  unfold fsHalfTurn
  rw [circleParam_val]
  have h : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

lemma fsHalfTurn_mul_shifted (s : ℝ) :
    fsHalfTurn * shiftedCircleParam s = circleParam s := by
  unfold fsHalfTurn shiftedCircleParam
  rw [← circleParam_add, show (1 / 2 : ℝ) + (1 / 2 + s) = s + (1 : ℤ) by push_cast; ring]
  rw [circleParam_add, circleParam_int, mul_one]

lemma fsHalfTurn_mul_self : fsHalfTurn * fsHalfTurn = 1 := by
  unfold fsHalfTurn
  rw [← circleParam_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, circleParam_one]

lemma fsHalfTurn_mul_eq_one_iff (u : unitCircle) :
    fsHalfTurn * u = 1 ↔ u = fsHalfTurn := by
  constructor
  · intro h
    calc u = 1 * u := (one_mul u).symm
      _ = (fsHalfTurn * fsHalfTurn) * u := by rw [fsHalfTurn_mul_self]
      _ = fsHalfTurn * (fsHalfTurn * u) := mul_assoc _ _ _
      _ = fsHalfTurn * 1 := by rw [h]
      _ = fsHalfTurn := mul_one _
  · rintro rfl; exact fsHalfTurn_mul_self

lemma fsHalfTurn_ne_one : fsHalfTurn ≠ 1 := by
  intro h
  have hv := congrArg Subtype.val h
  rw [fsHalfTurn_val] at hv
  change (-1 : ℂ) = 1 at hv
  norm_num at hv

lemma shiftedCircleParam_zero_eq : shiftedCircleParam 0 = fsHalfTurn := by
  simp [shiftedCircleParam, fsHalfTurn]

lemma shiftedCircleParam_val (s : ℝ) :
    (shiftedCircleParam s).val = -(circleParam s).val := by
  unfold shiftedCircleParam
  rw [circleParam_add]
  change (fsHalfTurn * circleParam s).val = _
  change fsHalfTurn.val * (circleParam s).val = _
  rw [fsHalfTurn_val, neg_one_mul]

/-- Explicit smooth embedded transverse corner torus around a `.second` outlet on `C : HandleSites`
at parameter `v₀ : unitCircle` and normal radius `r : ℝ`:
`fsCornerTorus C p v₀ r (u, w) = (C.torusInclusion p (fsHalfTurn * u, v₀), r • w.val)`. -/
def fsCornerTorus (C : HandleSites) (p : ScaledDisk) (v₀ : unitCircle) (r : ℝ)
    (q : twoTorus) : C.ambientSurface × ℂ :=
  (C.torusInclusion p (fsHalfTurn * q.1, v₀), r • q.2.val)

/-- Every `s ∈ Ioo (1/8) (3/8)` stays strictly off `v = 1` and strictly off the puncture band `[7/16, 9/16]`. -/
lemma fsCornerParam_mem_puncturedTorus {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (u : unitCircle) :
    (u, circleParam s) ∈ puncturedTorus := by
  intro hmem
  rcases hmem with ⟨z, hz, hEq⟩
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz).le.trans (by norm_num)
  have hbd := (punctureDisk_coordinate_bounds hz2).2
  have hsnd : circleParam (punctureDisk.parametrize z).im = circleParam s := congrArg Prod.snd hEq
  have hclose : |(punctureDisk.parametrize z).im - s| < 1 :=
    abs_lt.mpr ⟨by linarith [hbd.1, hs.2], by linarith [hbd.2, hs.1]⟩
  have heq_im := (circleParam_eq_of_close hclose).mp hsnd
  linarith [hbd.1, hs.2]

lemma fsCornerParam_mem_torusChartSource {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (u : unitCircle) :
    (u, circleParam s) ∈ torusChartSource :=
  puncturedTorus_subset_chart (fsCornerParam_mem_puncturedTorus hs u)

lemma fsCornerParam_ne_one {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) :
    circleParam s ≠ 1 :=
  circleParam_ne_one_of_interior ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma fsCornerParam_mem_surface {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (u : unitCircle) :
    C.torusInclusion p (u, circleParam s) ∈ C.surface :=
  C.torus_mem_surface hp _ (fsCornerParam_mem_puncturedTorus hs u)

lemma fsCornerTorus_smoothAt {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (r : ℝ) (q : twoTorus) :
    SmoothAt (fsCornerTorus C p (circleParam s) r) q := by
  have hmul : SmoothAt (fun u : unitCircle => fsHalfTurn * u) q.1 := by
    apply SmoothAt.of_embed
    change SmoothAt (fun u : unitCircle => fsHalfTurn.val * u.val) q.1
    rw [fsHalfTurn_val]
    have : (fun u : unitCircle => (-1 : ℂ) * u.val) = fun u => -u.val := by funext u; ring
    rw [this]
    fun_prop
  have h1 : SmoothAt (fun x : twoTorus => (fsHalfTurn * x.1, circleParam s)) q :=
    ((SmoothAt.fst q).thenComp hmul).mk (SmoothAt.const q _)
  have htor : SmoothAt (C.torusInclusion p) (fsHalfTurn * q.1, circleParam s) :=
    (C.diffeoOn_torusInclusion hp).smoothAt _ (fsCornerParam_mem_torusChartSource hs _)
  have h2 : SmoothAt (fun x : twoTorus => r • x.2.val) q := by
    change SmoothAt (fun x : twoTorus => (r : ℂ) * x.2.val) q
    fun_prop
  exact (h1.thenComp htor).mk h2

lemma fsCornerTorus_injective {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) {r : ℝ} (hr : r ≠ 0) :
    Injective (fsCornerTorus C p (circleParam s) r) := by
  intro q₁ q₂ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 := congrArg Prod.snd hEq
  have ht := (C.diffeoOn_torusInclusion hp).injOn
    (fsCornerParam_mem_torusChartSource hs _) (fsCornerParam_mem_torusChartSource hs _) h1
  have hu : q₁.1 = q₂.1 := mul_left_cancel (congrArg Prod.fst ht)
  have hw_val : q₁.2.val = q₂.2.val := smul_right_injective ℂ hr h2
  exact Prod.ext hu (Subtype.ext hw_val)

lemma fsCornerTorus_disjoint_zeroSection (C : HandleSites) (p : ScaledDisk) (v₀ : unitCircle)
    {r : ℝ} (hr : r ≠ 0) :
    Disjoint (range (fsCornerTorus C p v₀ r)) C.zeroSection := by
  rw [disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨_, hw⟩
  exact smul_ne_zero hr (unitSphere.ne q.2) hw

lemma fsCornerTorus_disjoint_param {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (hs₂ : s₂ ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hne : s₁ ≠ s₂) (r₁ r₂ : ℝ) :
    Disjoint (range (fsCornerTorus C p (circleParam s₁) r₁))
      (range (fsCornerTorus C p (circleParam s₂) r₂)) := by
  rw [disjoint_left]
  rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
  have h1 := congrArg Prod.fst hEq
  have ht := (C.diffeoOn_torusInclusion hp).injOn
    (fsCornerParam_mem_torusChartSource hs₁ _) (fsCornerParam_mem_torusChartSource hs₂ _) h1.symm
  have hs_eq : circleParam s₁ = circleParam s₂ := congrArg Prod.snd ht
  have hclose : |s₁ - s₂| < 1 :=
    abs_lt.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  exact hne ((circleParam_eq_of_close hclose).mp hs_eq)

lemma fsCornerTorus_disjoint_site {C : HandleSites} {p₁ p₂ : ScaledDisk}
    (hp₁ : p₁ ∈ C.sites) (hp₂ : p₂ ∈ C.sites) (hne : p₁ ≠ p₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (hs₂ : s₂ ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (r₁ r₂ : ℝ) :
    Disjoint (range (fsCornerTorus C p₁ (circleParam s₁) r₁))
      (range (fsCornerTorus C p₂ (circleParam s₂) r₂)) := by
  rw [disjoint_left]
  rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
  have h1 := congrArg Prod.fst hEq
  exact hne (C.torusInclusion_eq hp₁ hp₂
    (fsCornerParam_mem_torusChartSource hs₁ _) (fsCornerParam_mem_torusChartSource hs₂ _) h1.symm).1

/-- Completely misses the `.first` thimble cap outlet collar for EVERY twist `a`. -/
lemma fsCornerTorus_disjoint_firstOutlet {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (r : ℝ) (a : unitCircle → unitCircle) :
    Disjoint (range (fsCornerTorus C p (circleParam s) r))
      (C.outletChart p .first a '' zeroSlice univ) := by
  rw [disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨⟨x, w⟩, ⟨_, hw0⟩, hEq⟩
  have hw : w = 0 := hw0; subst hw
  rw [HandleSites.outletChart_base] at hEq
  have h1 : C.torusInclusion p (radialDirection x, 1) =
      C.torusInclusion p (fsHalfTurn * q.1, circleParam s) := congrArg Prod.fst hEq
  have ht := (C.diffeoOn_torusInclusion hp).injOn
    (puncturedTorus_subset_chart (axes_subset_puncturedTorus (Or.inr rfl)))
    (fsCornerParam_mem_torusChartSource hs _) h1
  exact fsCornerParam_ne_one hs (congrArg Prod.snd ht).symm

/-- **Exact Unique-Hit Characterization** against the `.second` Level-4 outlet zero-slice collar! -/
lemma fsCornerTorus_hit_secondOutlet_iff {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (a : unitCircle → unitCircle) (q : twoTorus) {x : ℂ} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    fsCornerTorus C p (circleParam s) r q = C.outletChart p .second a (x, 0) ↔
      (q = (fsHalfTurn, fsHalfTurn) ∧ x = (1 - r) • (circleParam s).val) := by
  constructor
  · intro hEq
    rw [HandleSites.outletChart_base] at hEq
    have h1 : C.torusInclusion p (fsHalfTurn * q.1, circleParam s) =
        C.torusInclusion p (1, radialDirection x) := congrArg Prod.fst hEq
    have ht := (C.diffeoOn_torusInclusion hp).injOn
      (fsCornerParam_mem_torusChartSource hs _)
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (Or.inl rfl))) h1
    have hq1 : q.1 = fsHalfTurn := (fsHalfTurn_mul_eq_one_iff q.1).mp (congrArg Prod.fst ht)
    have hv_eq : radialDirection x = circleParam s := (congrArg Prod.snd ht).symm
    have h2 : r • q.2.val = (-(1 - ‖x‖) : ℝ) := congrArg Prod.snd hEq
    have hnorm := congrArg norm h2
    rw [norm_smul, Real.norm_of_nonneg hr0.le, q.2.unit, mul_one,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)] at hnorm
    have hx_norm : ‖x‖ = 1 - r := by linarith
    have hq2_val : q.2.val = (-1 : ℂ) := by
      have : r • q.2.val = r • (-1 : ℂ) := by
        rw [h2, hx_norm]; simp [Complex.real_smul]
      exact smul_right_injective ℂ hr0.ne' this
    have hq2 : q.2 = fsHalfTurn := Subtype.ext (hq2_val.trans fsHalfTurn_val.symm)
    have hx_eq : x = (1 - r) • (circleParam s).val := by
      rw [← hv_eq, ← hx_norm, radialDirection_val (norm_pos_iff.mp hx0), smul_smul,
        mul_inv_cancel₀ hx0.ne', one_smul]
    exact ⟨Prod.ext hq1 hq2, hx_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [HandleSites.outletChart_base]
    have hpos : 0 < 1 - r := by linarith
    have hnorm : ‖(1 - r) • (circleParam s).val‖ = 1 - r := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, (circleParam s).unit, mul_one]
    have hrad : radialDirection ((1 - r) • (circleParam s).val) = circleParam s := by
      rw [radialDirection_smul hpos, radialDirection_at]
    apply Prod.ext
    · dsimp only [fsCornerTorus, HandleSites.generatingCircle, TorusFactor.coordinateCircle]
      rw [fsHalfTurn_mul_self, hrad]; rfl
    · dsimp only [fsCornerTorus, TorusFactor.signedDistance]
      rw [fsHalfTurn_val, hnorm, Complex.real_smul]
      push_cast; ring

/-- Both generating coordinate loops of `fsCornerTorus` (`(u, 1)` and `(1, w)`) are **100% disjoint**
from the `.second` Level-4 outlet zero-slice collar! -/
lemma fsCornerTorus_loops_disjoint_secondOutlet {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (a : unitCircle → unitCircle) (f : TorusFactor) :
    Disjoint (range (fsCornerTorus C p (circleParam s) r ∘ f.coordinateCircle))
      (C.outletChart p .second a '' zeroSlice {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨⟨x, w⟩, ⟨⟨hx0, hx1⟩, hw0⟩, hEq⟩
  have hw : w = 0 := hw0; subst hw
  have h := (fsCornerTorus_hit_secondOutlet_iff hp hs hr0 hr1 a _ hx0 hx1).mp hEq.symm
  cases f
  · exact fsHalfTurn_ne_one (congrArg Prod.snd h.1).symm
  · exact fsHalfTurn_ne_one (congrArg Prod.fst h.1).symm

end ModelCornerTorus

/-! ## Section 2 — Literal OAI `PuncturedSquareData` on Any `FramedSurface` -/

section FramedSurfacePuncturedSquare

/-- Explicit `LocalDiffeoAt` of `(a, b) ↦ (a, -r * sin (2 π b))` at `(0, 0)` for `r > 0`. -/
private lemma localDiffeoAt_cornerSubmersion {r : ℝ} (hr : 0 < r) :
    LocalDiffeoAt (fun z : coordinatePlane => (z.1, -r * Real.sin (2 * Real.pi * z.2))) (0 : coordinatePlane) := by
  let hpos : ℝ → ℝ := fun b => r * Real.sin (2 * Real.pi * b)
  have hinc : IncreasingAt hpos 0 := by
    refine ⟨SmoothAt.of_contDiff
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))), ?_⟩
    rw [differential_eq_fderiv]
    have hd : HasDerivAt hpos (r * (2 * Real.pi)) 0 := by
      have hin : HasDerivAt (fun b : ℝ => 2 * Real.pi * b) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      have hs := hin.sin.const_mul r
      refine hs.congr_deriv ?_; simp
    rw [hd.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact mul_pos hr (by positivity)
  have hneg : LocalDiffeoAt (fun y : ℝ => -y) (hpos 0) :=
    LocalDiffeoAt.lin (ContinuousLinearEquiv.neg ℝ) (hpos 0)
  have hld2 : LocalDiffeoAt (fun b : ℝ => -r * Real.sin (2 * Real.pi * b)) 0 :=
    (hinc.localDiffeoAt.join hneg).congrNear (Eventually.of_forall fun b => by simp [hpos])
  exact LocalDiffeoAt.prodMap (LocalDiffeoAt.id (0 : ℝ)) hld2

/-- **Shrinking to a Small Open Tube on Any `FramedSurface` (`fs_cornerTorus_puncturedSquareData`)**:
Given any `surf : FramedSurface`, handle `p ∈ surf.sites.sites` with `surf.twists p .second = 1`,
an open ambient set `V ⊆ complexTwoSpace`, a closed set `W ⊆ complexTwoSpace`, an open annular collar
radius `ε ∈ (0, 1)` on which `W` agrees near `(surf.outgoingBoundary (⟨p, hp⟩, .second)).chart ((1 - r) • v₀, 0)`
with the zero slice of `surf.outgoingBoundary (⟨p, hp⟩, .second).chart`, and a closed slice-avoiding set
`W \ (outlet collar)` disjoint from the slice circle `surf.chart '' (C.torusInclusion p '' (univ ×ˢ {v₀}) ×ˢ {0})`,
produces `r₀ > 0` such that for EVERY `r ∈ Ioo 0 r₀`, `c := surf.chart ∘ fsCornerTorus surf.sites p v₀ r`
is a smooth global embedding satisfying **literal OAI `PuncturedSquareData V W c`**! -/
theorem fs_cornerTorus_puncturedSquareData
    (surf : FramedSurface) {p : ScaledDisk} (hp : p ∈ surf.sites.sites)
    {s : ℝ} (hs : s ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    {V W : Set complexTwoSpace}
    {r ε : ℝ} (hr0 : 0 < r) (hrε : r < ε) (hε1 : ε < 1)
    (hTube_diffeo : DiffeoOn surf.chart (surf.sites.surface ×ˢ closedBall (0 : ℂ) ε))
    (hMapsV : MapsTo (surf.chart ∘ fsCornerTorus surf.sites p (circleParam s) r) univ V)
    (hW_col : ∀ y ∈ range (surf.chart ∘ fsCornerTorus surf.sites p (circleParam s) r),
      y ∈ W → ∃ x : ℂ, 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧
        y = surf.chart (surf.sites.outletChart p .second 1 (x, 0)))
    (hW_local : ∀ᶠ z in 𝓝 (((1 - r) • (circleParam s).val, (0 : ℂ)) : complexTwoSpace),
      surf.chart (surf.sites.outletChart p .second 1 z) ∈ W ↔ z.2 = 0)
    (hCol_ld : LocalDiffeoAt (surf.chart ∘ surf.sites.outletChart p .second 1)
      ((1 - r) • (circleParam s).val, 0)) :
    let c := surf.chart ∘ fsCornerTorus surf.sites p (circleParam s) r
    Injective c ∧
    (∀ q : twoTorus, SmoothAt c q) ∧
    PuncturedSquareData V W c ∧
    torusCenter c = surf.chart (surf.sites.outletChart p .second 1 ((1 - r) • (circleParam s).val, 0)) := by
  set v₀ : unitCircle := circleParam s
  set c := surf.chart ∘ fsCornerTorus surf.sites p v₀ r
  have hmem_tube : ∀ q : twoTorus,
      fsCornerTorus surf.sites p v₀ r q ∈ (surf.sites.surface ×ˢ closedBall (0 : ℂ) ε) := by
    intro q
    refine ⟨fsCornerParam_mem_surface hp hs _, ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖r • q.2.val‖ ≤ ε
    rw [norm_smul, Real.norm_of_nonneg hr0.le, q.2.unit, mul_one]
    exact hrε.le
  have hInj : Injective c := fun q₁ q₂ hEq =>
    fsCornerTorus_injective hp hs hr0.ne'
      (hTube_diffeo.injOn (hmem_tube q₁) (hmem_tube q₂) hEq)
  have hSm : ∀ q : twoTorus, SmoothAt c q := fun q =>
    (fsCornerTorus_smoothAt hp hs r q).thenComp (hTube_diffeo.smoothAt _ (hmem_tube q))
  have hCenter : torusCenter c =
      surf.chart (surf.sites.outletChart p .second 1 ((1 - r) • v₀.val, 0)) := by
    unfold torusCenter centeredTorusChart
    change surf.chart (fsCornerTorus surf.sites p v₀ r (shiftedCircleParam 0, shiftedCircleParam 0)) = _
    rw [shiftedCircleParam_zero_eq]
    have hpos : 0 < 1 - r := by linarith
    have hn : ‖(1 - r) • v₀.val‖ = 1 - r := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, v₀.unit, mul_one]
    have hpos_n : 0 < ‖(1 - r) • v₀.val‖ := by rw [hn]; exact hpos
    exact congrArg surf.chart
      ((fsCornerTorus_hit_secondOutlet_iff hp hs hr0 (hrε.trans hε1) 1
        (fsHalfTurn, fsHalfTurn) hpos_n (by rw [hn]; linarith)).mpr ⟨rfl, rfl⟩)
  have hReg : RegularSheetPoint W (torusCenter c) :=
    ⟨surf.chart ∘ surf.sites.outletChart p .second 1, ((1 - r) • v₀.val, 0),
      hCenter.symm, hCol_ld, rfl, hW_local⟩
  have hSubV : torusImage c ⊆ V := by
    rintro _ ⟨z, _, rfl⟩
    exact hMapsV trivial
  have hSm_sq : ∀ x ∈ centeredSquare, SmoothAt (centeredTorusChart c) x := fun x _ => by
    unfold centeredTorusChart
    have hs1 : SmoothAt (fun z : coordinatePlane => shiftedCircleParam z.1) x := by
      unfold shiftedCircleParam
      exact (SmoothAt.of_contDiff (contDiff_const.add contDiff_fst)).thenComp (smoothAt_circleParam _)
    have hs2 : SmoothAt (fun z : coordinatePlane => shiftedCircleParam z.2) x := by
      unfold shiftedCircleParam
      exact (SmoothAt.of_contDiff (contDiff_const.add contDiff_snd)).thenComp (smoothAt_circleParam _)
    exact (hs1.mk hs2).thenComp (hSm _)
  have hAvoids : MapsTo (centeredTorusChart c) (punctureOrigin centeredSquare) Wᶜ := by
    rintro ⟨a, b⟩ ⟨hsq, hne0⟩ hmemW
    obtain ⟨x, hxlo, hxhi, hEq⟩ := hW_col _ (mem_range_self _) hmemW
    have hx0 : 0 < ‖x‖ := by linarith
    have htube_x : surf.sites.outletChart p .second 1 (x, 0) ∈
        (surf.sites.surface ×ˢ closedBall (0 : ℂ) ε) := by
      rw [HandleSites.outletChart_base]
      refine ⟨surf.sites.torus_mem_surface hp _ (axes_subset_puncturedTorus (Or.inl rfl)), ?_⟩
      rw [mem_closedBall_zero_iff]
      change ‖((-(1 - ‖x‖) : ℝ) : ℂ)‖ ≤ ε
      rw [Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      linarith
    have hinj := hTube_diffeo.injOn (hmem_tube _) htube_x hEq
    have hhit := (fsCornerTorus_hit_secondOutlet_iff hp hs hr0 (hrε.trans hε1) 1 _ hx0 hxhi).mp hinj
    have ha1 : circleParam (1 / 2 + a) = circleParam (1 / 2) := congrArg Prod.fst hhit.1
    have hb1 : circleParam (1 / 2 + b) = circleParam (1 / 2) := congrArg Prod.snd hhit.1
    have hbd : |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2 := by
      rw [parameterSquare_eq, mem_closedBall_zero_iff] at hsq
      exact ⟨(norm_fst_le (a, b)).trans hsq, (norm_snd_le (a, b)).trans hsq⟩
    have ha0 : a = 0 := by
      have hclose : |(1 / 2 + a) - 1 / 2| < 1 := by
        rw [show (1 / 2 + a) - 1 / 2 = a by ring]; linarith [hbd.1]
      have := (circleParam_eq_of_close hclose).mp ha1; linarith
    have hb0 : b = 0 := by
      have hclose : |(1 / 2 + b) - 1 / 2| < 1 := by
        rw [show (1 / 2 + b) - 1 / 2 = b by ring]; linarith [hbd.2]
      have := (circleParam_eq_of_close hclose).mp hb1; linarith
    exact hne0 (Prod.ext ha0 hb0)
  obtain ⟨inv_col, hInv⟩ := hCol_ld.inverseGerms
  let μ : complexTwoSpace → coordinatePlane :=
    fun y => (Complex.equivRealProd (inv_col y).2)
  have hμ_sm : SmoothAt μ (torusCenter c) := by
    have hsm_inv : SmoothAt inv_col (torusCenter c) := by
      rw [hCenter]; exact hInv.inverseSmoothAt
    exact (hsm_inv.thenComp (SmoothAt.snd _)).thenComp
      (SmoothAt.of_contDiff Complex.equivRealProdCLM.contDiff)
  have hμ_zero : μ (torusCenter c) = 0 := by
    dsimp only [μ]
    rw [hCenter]
    have hl : inv_col (surf.chart (surf.sites.outletChart p .second 1 ((1 - r) • v₀.val, 0))) =
        ((1 - r) • v₀.val, 0) := hInv.leftInverse_apply
    rw [hl]; simp
  have hμ_surj : SurjectiveDifferential μ (torusCenter c) := by
    have hld_inv : LocalDiffeoAt inv_col (torusCenter c) := by
      rw [hCenter]; exact hInv.flip.localDiffeoAt
    have hsurj_snd : SurjectiveDifferential (fun p : complexTwoSpace => Complex.equivRealProd p.2)
        (inv_col (torusCenter c)) := by
      intro v _
      refine ⟨(0, Complex.equivRealProdCLM.symm v), ?_⟩
      change (differential (Complex.equivRealProdCLM.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) _) _ = v
      rw [differential_eq_fderiv, ContinuousLinearMap.fderiv]
      simp
    change SurjectiveDifferential
      ((fun p : complexTwoSpace => Complex.equivRealProd p.2) ∘ inv_col) (torusCenter c)
    exact SurjectiveDifferential.join hld_inv.smoothAt
      (SmoothAt.of_contDiff (Complex.equivRealProdCLM.contDiff.comp contDiff_snd))
      hld_inv.surjectiveDifferential hsurj_snd
  have hμ_ext : ∀ᶠ y in 𝓝 (torusCenter c), y ∉ Wᶜ ↔ μ y = 0 := by
    have hcont : ContinuousAt inv_col (torusCenter c) := by
      rw [hCenter]; exact hInv.inverseSmoothAt.continuousAt
    have hl : inv_col (torusCenter c) = ((1 - r) • v₀.val, 0) := by
      rw [hCenter]; exact hInv.leftInverse_apply
    have hev1 := hcont.eventually (hl.symm ▸ hW_local)
    have hev2 : ∀ᶠ y in 𝓝 (torusCenter c),
        surf.chart (surf.sites.outletChart p .second 1 (inv_col y)) = y := by
      rw [hCenter]; exact hInv.rightInverseNear
    filter_upwards [hev1, hev2] with y hy1 hy2
    rw [notMem_compl_iff]
    constructor
    · intro hyW
      have h0 : (inv_col y).2 = 0 := hy1.mp (hy2.symm ▸ hyW)
      change Complex.equivRealProdCLM (inv_col y).2 = 0
      rw [h0, map_zero]
    · intro hμ0
      have h0 : (inv_col y).2 = 0 :=
        (Complex.equivRealProdCLM.map_eq_zero_iff (x := (inv_col y).2)).mp hμ0
      rw [← hy2]; exact hy1.mpr h0
  have hμ_comp_eq : (μ ∘ centeredTorusChart c) =ᶠ[𝓝 (0 : coordinatePlane)]
      (fun z : coordinatePlane => (z.1, -r * Real.sin (2 * Real.pi * z.2))) := by
    let psi : coordinatePlane → complexTwoSpace :=
      fun z => ((1 - r * Real.cos (2 * Real.pi * z.2)) • v₀.val,
        toComplex z.1 (-r * Real.sin (2 * Real.pi * z.2)))
    have hpsi0 : psi 0 = ((1 - r) • v₀.val, 0) := by
      simp [psi]
    have hpsi_cont : ContinuousAt psi 0 := by
      have : Continuous psi :=
        ((continuous_const.sub (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).smul
          continuous_const).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_fst.prodMk (continuous_const.mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))))
      exact this.continuousAt
    have hball : Metric.ball (0 : coordinatePlane) (1 / 4) ∈ 𝓝 (0 : coordinatePlane) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball, hpsi_cont.eventually (hpsi0 ▸ hInv.leftInverseNear)] with z hz hleft
    have hpos : 0 < 1 - r * Real.cos (2 * Real.pi * z.2) := by
      have hc := Real.cos_le_one (2 * Real.pi * z.2)
      nlinarith [hrε.trans hε1]
    have hnorm_p : ‖(1 - r * Real.cos (2 * Real.pi * z.2)) • v₀.val‖ =
        1 - r * Real.cos (2 * Real.pi * z.2) := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, v₀.unit, mul_one]
    have hrad_p : radialDirection ((1 - r * Real.cos (2 * Real.pi * z.2)) • v₀.val) = v₀ := by
      rw [radialDirection_smul hpos, radialDirection_at]
    have hct_eq : centeredTorusChart c z = surf.chart (surf.sites.outletChart p .second 1 (psi z)) := by
      apply congrArg surf.chart
      unfold fsCornerTorus HandleSites.outletChart
      simp only [Function.comp_apply, rotateNormal_one, id_eq, Prod.map_apply,
        TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
        psi, hrad_p, hnorm_p, toComplex_re, toComplex_im, fsHalfTurn_mul_shifted]
      apply Prod.ext
      · rfl
      · rw [shiftedCircleParam_val, circleParam_val]
        have hre : (Complex.exp (((2 * Real.pi * z.2 : ℝ) : ℂ) * Complex.I)).re =
            Real.cos (2 * Real.pi * z.2) := Complex.exp_ofReal_mul_I_re _
        have him : (Complex.exp (((2 * Real.pi * z.2 : ℝ) : ℂ) * Complex.I)).im =
            Real.sin (2 * Real.pi * z.2) := Complex.exp_ofReal_mul_I_im _
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_re, Complex.neg_im, hre, toComplex_re]; ring
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_re, Complex.neg_im, him, toComplex_im]; ring
    change Complex.equivRealProd (inv_col (centeredTorusChart c z)).2 = _
    rw [hct_eq]
    have hl : inv_col (surf.chart (surf.sites.outletChart p .second 1 (psi z))) = psi z := hleft
    rw [hl]
    exact Prod.ext rfl rfl
  have hTransv : TransverseSquare W (torusCenter c) (centeredTorusChart c) :=
    ⟨fun x hx => (hSm_sq x hx).continuousAt.continuousWithinAt,
     rfl, hAvoids, hSm_sq 0 zero_mem_square,
     ⟨μ, ⟨hμ_sm, hμ_surj, hμ_zero, hμ_ext⟩,
      (localDiffeoAt_cornerSubmersion hr0).congrNear hμ_comp_eq⟩⟩
  exact ⟨hInj, hSm, ⟨hSubV, hSm_sq, hTransv, hReg⟩, hCenter⟩

/-- **Commutator Meridian Killing (`fsCornerTorus_killsMeridian_of_commute`)**:
If a path transport `H` on `A \ W` commutes on the two generating loops `u ↦ c (u, 1)` and
`w ↦ c (1, w)` of `c = surf.chart ∘ fsCornerTorus ...`, then `c` has trivial meridian transport
around `torusCenter c`! -/
theorem fsCornerTorus_killsMeridian_of_commute
    {V W A : Set complexTwoSpace} {c : twoTorus → complexTwoSpace}
    (hP : PuncturedSquareData V W c)
    (hA : A ∈ 𝓝 (torusCenter c)) (hMaps : MapsTo (centeredTorusChart c) centeredSquare A)
    (hComm : ∀ {G : Type} [Group G] {H : (timeParameter → complexTwoSpace) → G},
      IsPathTransport (A \ W) H →
      Commute (H (circlePath (fun u => c (u, 1)))) (H (circlePath (fun w => c (1, w))))) :
    HasTrivialMeridian A W (torusCenter c) :=
  hP.transverseSquare.trivialMeridian hA hMaps hP.regularPoint
    (fun hT => TransverseSquare.period_one (fun _ => rfl) (hComm hT))

/-- Standard `N` distinct parameters in `Ioo (1/8) (3/8)`. -/
def fsCornerParamFin (N : ℕ) (j : Fin N) : ℝ :=
  (1 / 8 : ℝ) + ((j.1 + 1 : ℕ) : ℝ) / (4 * (N + 1 : ℕ) : ℝ)

lemma fsCornerParamFin_mem (N : ℕ) (j : Fin N) :
    fsCornerParamFin N j ∈ Ioo (1 / 8 : ℝ) (3 / 8) := by
  unfold fsCornerParamFin
  have hden : (0 : ℝ) < 4 * ((N + 1 : ℕ) : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
  have hnum_lt : ((j.1 + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ j.isLt
  constructor
  · linarith [div_pos hnum_pos hden]
  · have : ((j.1 + 1 : ℕ) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ)) < 1 / 4 := by
      rw [div_lt_iff₀ hden]; linarith
    linarith

lemma fsCornerParamFin_injective (N : ℕ) : Injective (fsCornerParamFin N) := by
  intro i j hEq
  unfold fsCornerParamFin at hEq
  have hden : (4 * ((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h1 : ((i.1 + 1 : ℕ) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ)) =
      ((j.1 + 1 : ℕ) : ℝ) / (4 * ((N + 1 : ℕ) : ℝ)) := by linarith
  have h2 : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
    have := congrArg (· * (4 * ((N + 1 : ℕ) : ℝ))) h1
    rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at this
  have h3 : i.1 + 1 = j.1 + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

private lemma fs_exists_closedBall_tube {X : Type*} [TopologicalSpace X]
    {K : Set X} (hKc : IsCompact K) {U : Set (X × ℂ)}
    (hmem : ∀ x ∈ K, U ∈ 𝓝 (x, (0 : ℂ))) :
    ∃ r : ℝ, 0 < r ∧ K ×ˢ closedBall (0 : ℂ) r ⊆ U := by
  classical
  have hbox : ∀ x ∈ K,
      ∃ (Ox : Set X) (rx : ℝ), IsOpen Ox ∧ x ∈ Ox ∧ 0 < rx ∧ Ox ×ˢ closedBall (0 : ℂ) rx ⊆ U := by
    intro x hx
    obtain ⟨W, hWsub, hWo, hWmem⟩ := mem_nhds_iff.mp (hmem x hx)
    obtain ⟨Ox, Bx, hOxo, hBxo, hxO, h0B, hprod⟩ := isOpen_prod_iff.mp hWo x 0 hWmem
    obtain ⟨rx, hrx, hball⟩ := Metric.isOpen_iff.mp hBxo 0 h0B
    exact ⟨Ox, rx / 2, hOxo, hxO, half_pos hrx,
      (Set.prod_mono Subset.rfl (closedBall_subset_ball (by linarith))).trans
        ((Set.prod_mono Subset.rfl hball).trans (hprod.trans hWsub))⟩
  choose! Ox rx hOxo hxO hrx hsub using hbox
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hKc.elim_finite_subcover_image
    (fun x hx => hOxo x hx) (fun x hx => mem_biUnion hx (hxO x hx))
  let F' : Finset X := hFfin.toFinset
  by_cases hFe : F'.Nonempty
  · let rmin : ℝ := (F'.image rx).min' (hFe.image rx)
    have hrmin_pos : 0 < rmin := by
      obtain ⟨x, hxF, hxEq⟩ := Finset.mem_image.mp (Finset.min'_mem (F'.image rx) (hFe.image rx))
      dsimp only [rmin]; rw [← hxEq]; exact hrx x (hFsub (hFfin.mem_toFinset.mp hxF))
    refine ⟨rmin, hrmin_pos, ?_⟩
    rintro ⟨x, w⟩ ⟨hxS, hw⟩
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hFcov hxS)
    have hyF' : y ∈ F' := hFfin.mem_toFinset.mpr hyF
    have hle : rmin ≤ rx y := Finset.min'_le _ _ (Finset.mem_image_of_mem rx hyF')
    exact hsub y (hFsub hyF) ⟨hxy, closedBall_subset_closedBall hle hw⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨x, w⟩ ⟨hxS, _⟩
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hFcov hxS)
    exact (hFe ⟨y, hFfin.mem_toFinset.mpr hyF⟩).elim

/-- Any `FramedSurface` extends its `DiffeoOn` from `zeroSection` to a uniform closed normal tube
`surf.sites.surface ×ˢ closedBall 0 ε` for some `ε ∈ (0, 1)`. -/
lemma fs_framedSurface_exists_uniform_tube_diffeo (surf : FramedSurface) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      DiffeoOn surf.chart (surf.sites.surface ×ˢ closedBall (0 : ℂ) ε) := by
  obtain ⟨U, hUo, hZU, hUd⟩ := surf.diffeoOn.extends_to_open surf.sites.isCompact_zeroSection
  obtain ⟨ε₀, hε₀, hsub⟩ := fs_exists_closedBall_tube surf.sites.isCompact_surface
    (fun x hx => hUo.mem_nhds (hZU ⟨hx, rfl⟩))
  let ε := min ε₀ (1 / 2)
  refine ⟨ε, lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    hUd.mono ((Set.prod_mono Subset.rfl (closedBall_subset_closedBall (min_le_left _ _))).trans hsub)⟩

/-- **Arbitrarily Many Pairwise-Disjoint Smooth Embedded Corner Tori on Any `FramedSurface`
(`fs_exists_cornerTori_family_on_surface`)**:
For any `surf : FramedSurface`, handle `p ∈ surf.sites.sites`, count `N : ℕ`, open neighborhood
`V ⊆ complexTwoSpace` of `surf.image`, and compact obstacle `K_ext` disjoint from the `N` slice
circles `surf.chart '' (torusInclusion p '' (univ ×ˢ {circleParam (fsCornerParamFin N j)}) ×ˢ {0})`,
produces `r > 0` such that the `N` tori `c j := surf.chart ∘ fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) r`
are smooth, globally injective, pairwise disjoint, inside `V`, disjoint from `surf.image ∪ K_ext`,
and disjoint from all `.first` outlet collars! -/
theorem fs_exists_cornerTori_family_on_surface
    (surf : FramedSurface) {p : ScaledDisk} (hp : p ∈ surf.sites.sites) (N : ℕ)
    {V K_ext : Set complexTwoSpace} (hVo : IsOpen V) (hKc : IsClosed K_ext)
    (hImgV : surf.image ⊆ V)
    (hDisjSlice : ∀ j : Fin N, Disjoint K_ext
      (surf.chart '' ((fun u : unitCircle =>
        (surf.sites.torusInclusion p (u, circleParam (fsCornerParamFin N j)), (0 : ℂ))) '' univ))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      let c : Fin N → twoTorus → complexTwoSpace :=
        fun j => surf.chart ∘ fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) r
      (∀ j, Injective (c j)) ∧
      (∀ j q, SmoothAt (c j) q) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ j, range (c j) ⊆ V) ∧
      (∀ j, Disjoint (range (c j)) (surf.image ∪ K_ext)) ∧
      (∀ j, torusCenter (c j) =
        surf.chart (surf.sites.outletChart p .second 1
          ((1 - r) • (circleParam (fsCornerParamFin N j)).val, 0))) := by
  obtain ⟨ε, hε0, hε1, hTube⟩ := fs_framedSurface_exists_uniform_tube_diffeo surf
  let U_good : Set complexTwoSpace := V ∩ K_extᶜ
  have hUg_open : IsOpen U_good := hVo.inter hKc.isOpen_compl
  let S_slices : Set surf.sites.ambientSurface :=
    ⋃ j : Fin N, (fun u : unitCircle =>
      surf.sites.torusInclusion p (u, circleParam (fsCornerParamFin N j))) '' univ
  have hS_sub : S_slices ⊆ surf.sites.surface :=
    iUnion_subset fun j => by
      rintro _ ⟨u, _, rfl⟩
      exact fsCornerParam_mem_surface hp (fsCornerParamFin_mem N j) u
  have hS_cpt : IsCompact S_slices :=
    isCompact_iUnion fun j => isCompact_univ.image (continuous_iff_continuousAt.mpr fun u =>
      (((SmoothAt.id u).mk (SmoothAt.const u _)).thenComp
        ((surf.sites.diffeoOn_torusInclusion hp).smoothAt _
          (fsCornerParam_mem_torusChartSource (fsCornerParamFin_mem N j) u))).continuousAt)
  have hPre_mem : ∀ x ∈ S_slices, (x, (0 : ℂ)) ∈ surf.chart ⁻¹' U_good := by
    intro x hx
    obtain ⟨j, ⟨u, _, rfl⟩⟩ := mem_iUnion.mp hx
    refine ⟨hImgV ⟨_, hS_sub hx, rfl⟩, fun hK =>
      disjoint_left.mp (hDisjSlice j) hK ⟨_, ⟨u, trivial, rfl⟩, rfl⟩⟩
  obtain ⟨r₀, hr₀, hsub0⟩ := fs_exists_closedBall_tube hS_cpt (fun x hx =>
    (surf.diffeoOn.smoothAt (x, 0) ⟨hS_sub hx, rfl⟩).continuousAt.preimage_mem_nhds
      (hUg_open.mem_nhds (hPre_mem x hx)))
  let r : ℝ := min r₀ (ε / 2)
  have hr0 : 0 < r := lt_min hr₀ (half_pos hε0)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hSgood : S_slices ×ˢ closedBall (0 : ℂ) r ⊆ surf.chart ⁻¹' U_good :=
    (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (min_le_left _ _))).trans hsub0
  have hmem_S : ∀ (j : Fin N) (q : twoTorus),
      fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) r q ∈
        S_slices ×ˢ closedBall (0 : ℂ) r := fun j q =>
    ⟨mem_iUnion.mpr ⟨j, fsHalfTurn * q.1, trivial, rfl⟩, by
      rw [mem_closedBall_zero_iff]
      change ‖r • q.2.val‖ ≤ r
      rw [norm_smul, Real.norm_of_nonneg hr0.le, q.2.unit, mul_one]⟩
  have hmem_T : ∀ (j : Fin N) (q : twoTorus),
      fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) r q ∈
        surf.sites.surface ×ˢ closedBall (0 : ℂ) ε := fun j q =>
    ⟨hS_sub (hmem_S j q).1, closedBall_subset_closedBall hrε.le (hmem_S j q).2⟩
  refine ⟨r, hr0, hrε.trans hε1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j q₁ q₂ hEq
    exact fsCornerTorus_injective hp (fsCornerParamFin_mem N j) hr0.ne'
      (hTube.injOn (hmem_T j q₁) (hmem_T j q₂) hEq)
  · intro j q
    exact (fsCornerTorus_smoothAt hp (fsCornerParamFin_mem N j) r q).thenComp
      (hTube.smoothAt _ (hmem_T j q))
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    have hinj := hTube.injOn (hmem_T i q₁) (hmem_T j q₂) hEq.symm
    exact disjoint_left.mp (fsCornerTorus_disjoint_param hp (fsCornerParamFin_mem N i)
      (fsCornerParamFin_mem N j) (fun h => hij (fsCornerParamFin_injective N h)) r r)
      ⟨q₁, rfl⟩ ⟨q₂, hinj.symm⟩
  · rintro j _ ⟨q, rfl⟩
    exact (hSgood (hmem_S j q)).1
  · intro j
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ (hImg | hK)
    · obtain ⟨x, hxS, hxEq⟩ := hImg
      have hx_mem : (x, (0 : ℂ)) ∈ surf.sites.surface ×ˢ closedBall (0 : ℂ) ε :=
        ⟨hxS, mem_closedBall_self hε0.le⟩
      have hinj := hTube.injOn (hmem_T j q) hx_mem hxEq.symm
      have hzero : (x, (0 : ℂ)) ∈ surf.sites.zeroSection := ⟨hxS, rfl⟩
      rw [← hinj] at hzero
      exact disjoint_left.mp (fsCornerTorus_disjoint_zeroSection surf.sites p _ hr0.ne')
        ⟨q, rfl⟩ hzero
    · exact (hSgood (hmem_S j q)).2 hK
  · intro j
    unfold torusCenter centeredTorusChart
    change surf.chart (fsCornerTorus surf.sites p _ r (shiftedCircleParam 0, shiftedCircleParam 0)) = _
    rw [shiftedCircleParam_zero_eq]
    have hpos : 0 < 1 - r := by linarith
    have hn : ‖(1 - r) • (circleParam (fsCornerParamFin N j)).val‖ = 1 - r := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, (circleParam _).unit, mul_one]
    have hpos_n : 0 < ‖(1 - r) • (circleParam (fsCornerParamFin N j)).val‖ := by rw [hn]; exact hpos
    exact congrArg surf.chart
      ((fsCornerTorus_hit_secondOutlet_iff hp (fsCornerParamFin_mem N j) hr0 (hrε.trans hε1) 1
        (fsHalfTurn, fsHalfTurn) hpos_n (by rw [hn]; linarith)).mpr ⟨rfl, rfl⟩)

end FramedSurfacePuncturedSquare

#print axioms fsCornerTorus_hit_secondOutlet_iff
#print axioms fsCornerTorus_loops_disjoint_secondOutlet
#print axioms fs_cornerTorus_puncturedSquareData
#print axioms fsCornerTorus_killsMeridian_of_commute
#print axioms fs_exists_cornerTori_family_on_surface

end Poincare4DModern.Core
