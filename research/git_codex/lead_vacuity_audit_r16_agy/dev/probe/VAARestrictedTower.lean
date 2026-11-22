import VAANodeBlockResident
import VAAWedgeAnalytic
import B7ACanonicalRange
import Nov18SmoothStageClosed
import SBA5R4Assembly
import PlacementSuppliersR3
import R34Instances

/-!
# VAA RestrictedTower: Emptiness on Canonical Rounded Towers & Refutation of `restrictTowerTarget`

At any top-level seam `s : SeamIndex T (m + 1)` (`s.d = m`) of a canonical rounded
`(m + 2)`-stage tower, `stageMap T (Nat.le_succ m)` maps into the `180°` parent half-plane
`{q.1.im ≤ 0}`, which `SSRimCharts.rimChart C 0 0` maps into the `120°` convex wedge
`{0 ≤ y 0 ∧ 0 ≤ y 0 + √3 * y 2}`. Thus `SmoothEmbedding4 (stageMap T (Nat.le_succ m))` fails.

Consequences:
- `IsEmpty (Row4Design.RestrictedTower (linearCanonicalTower m))` for every `m : ℕ`;
- `¬ Row4Design.restrictTowerTarget` (frozen B8a is FALSE);
- `IsEmpty (Row4Design.TriangularStage (linearCanonicalTower 3) G₃)` (since `G₃` cannot exist).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology Manifold ContDiff ContinuousMap

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage SmoothStage SmoothEmbedding4 GeometricTower
  stageSet stageMap blockIn correctedCalibration)
open Thm51Rows34 (linearTree)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead SSRimCharts
open Row4Design (RestrictedTower restrictTowerTarget TriangularStage)

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

/-- At a top-level seam `s.d = m`, any collar point in `range (stageMap T (Nat.le_succ m))`
has nonpositive depth `q.1.im ≤ 0`. -/
theorem rim_im_nonpos_of_mem_stageMap {T : LevelTree} {m : ℕ} {B : StageBase T (m + 1)}
    {s : SeamIndex T (m + 1)} (hs : s.d = m) (C : SeamCollar B s)
    (q : GlobalSelfPlumbing.Ambient) (hq : q ∈ seamModel s.delta C.ε)
    (hmem : C.Γ q ∈ range (stageMap T (Nat.le_succ m))) : q.1.im ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨o, _, ho_eq⟩ := C.child q hq hpos
  have hoff : FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o ∉
      range (FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w)) := by
    rintro ⟨a, ha⟩
    have hclosed : C.Γ q ∈ closedSeam T (m + 1) s := by
      refine ⟨a, ?_⟩
      change blockIn T (m + 1) (s.d + 1) s.hd s.w
        (FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w) a) = C.Γ q
      rw [ha, ← ho_eq]
    have hcore := C.off_seams q hq (mem_iUnion.mpr ⟨s, hclosed⟩)
    linarith [hcore.1]
  obtain ⟨y, hy⟩ := hmem
  have hst : (C.Γ q).val ∈ stageSet T m := by rw [← hy]; exact y.property
  rw [ho_eq] at hst
  rcases s with ⟨d, hd, w⟩
  change d = m at hs
  subst hs
  exact child_off_correctedMark_not_mem_stageSet T d w _ hoff hst

/-- In any atlas containing the canonical rounded rim chart at a top-level seam `s.d = m`,
`stageMap T (Nat.le_succ m)` cannot be a `SmoothEmbedding4`. -/
theorem not_smoothEmbedding4_stageMap_of_rimChart {T : LevelTree} {m : ℕ}
    {B : StageBase T (m + 1)} {s : SeamIndex T (m + 1)} (hs : s.d = m) (C : SeamCollar B s)
    (S : SmoothStage T m) (P : SmoothStage T (m + 1))
    (hatlas : rimChart C 0 0 ∈ P.charts.atlas) :
    letI := S.charts
    letI := P.charts
    ¬ SmoothEmbedding4 (stageMap T (Nat.le_succ m)) := by
  let _ := S.charts
  let _ := P.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage T m) := S.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage T (m + 1)) := P.manifold
  let f := stageMap T (Nat.le_succ m)
  let e := rimChart C 0 0
  change ¬ (ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f ∧ Topology.IsEmbedding f ∧
    ∀ y, Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f y))
  intro hsm
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  let q₀ : GlobalSelfPlumbing.Ambient := (0, (s.delta : ℂ))
  have hq₀_model : q₀ ∈ seamModel s.delta C.ε := by
    refine ⟨by simpa [q₀] using C.ε_pos, ?_, Or.inl (by simp [q₀])⟩
    change ‖(s.delta : ℂ)‖ < s.delta + C.ε
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    linarith [C.ε_pos]
  have hq₀_src : q₀ ∈ rimSrc C 0 0 := by
    refine ⟨⟨hq₀_model, by change |(0 : ℂ).re - 0| < 1 / 4; norm_num⟩, ?_, ?_⟩
    · change s.delta - C.ε < ‖(s.delta : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      linarith [C.ε_pos]
    · change (s.delta : ℂ) * (Circle.exp (-(0 : ℝ)) : ℂ) ∈ Complex.slitPlane
      simp [Complex.mem_slitPlane_iff, hδ]
  obtain ⟨p, hp⟩ := C.parent q₀ hq₀_model (by simp [q₀])
  let x : Stage T m := blockIn T m s.d (by omega) s.parent p
  have hx : f x = C.Γ q₀ := Subtype.ext (congrArg Subtype.val hp)
  have hxsrc : f x ∈ e.source := by rw [hx, rimChart_source]; exact ⟨q₀, hq₀_src, rfl⟩
  have hevent : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    f.continuous.continuousAt.tendsto.eventually (e.open_source.mem_nhds hxsrc)
  have hb : ∀ᶠ y in 𝓝 x, 0 ≤ (e (f y)).val 0 ∧
      0 ≤ (e (f y)).val 0 + Real.sqrt 3 * (e (f y)).val 2 := by
    filter_upwards [hevent] with y hy
    have ht : e (f y) ∈ rimTarget C 0 0 := by rw [← rimChart_target C 0 0]; exact e.map_source hy
    let q := inverseModel s.delta (e (f y))
    have hq : q ∈ rimSrc C 0 0 := inverseModel_mem_source C 0 0 ht
    have hΓ : C.Γ q = f y := (rimChart_symm_apply C 0 0 _ ht).symm.trans (e.left_inv hy)
    have him : q.1.im ≤ 0 :=
      rim_im_nonpos_of_mem_stageMap hs C q (rimSrc_model C 0 0 hq).1 ⟨y, hΓ.symm⟩
    have hsec := forwardNormal_mem_sector C (rimSrc_model C 0 0 hq).1
    change 0 ≤ (rimChart C 0 0 (f y)).val 0 ∧
      0 ≤ (rimChart C 0 0 (f y)).val 0 + Real.sqrt 3 * (rimChart C 0 0 (f y)).val 2
    rw [← hΓ, rimChart_apply_val C 0 0 hq]
    simpa using pow23_wedge_of_im_nonpos hsec him
  have he_md : e.MDifferentiable (𝓡∂ 4) (𝓡∂ 4) := mdifferentiable_of_mem_atlas hatlas
  have hf' := (hsm.1 x).mdifferentiableAt (by simp)
  have he' := he_md.mdifferentiableAt hxsrc
  let g : Stage T m → H4 := e ∘ f
  let D : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) (g x) :=
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) e (f x)).comp (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x)
  have hD : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) g x D := he'.hasMFDerivAt.comp x hf'.hasMFDerivAt
  have hDi : Function.Injective D := (he_md.mfderiv_injective hxsrc).comp (hsm.2.2 x)
  let L : E →L[ℝ] E :=
    (tangentSpaceCastModel (𝓡∂ 4) (g x)).toContinuousLinearMap.comp
      (D.comp (tangentSpaceCastModel (𝓡∂ 4) x).symm.toContinuousLinearMap)
  have hLi : Function.Injective L :=
    (tangentSpaceCastModel (𝓡∂ 4) (g x)).injective.comp
      (hDi.comp (tangentSpaceCastModel (𝓡∂ 4) x).symm.injective)
  let X := extChartAt (𝓡∂ 4) x
  let F : E → E := fun z => (g (X.symm z)).val
  have hder : HasFDerivWithinAt F L H (X x) := by
    have h := hD.2
    change HasFDerivWithinAt F L (range (𝓡∂ 4)) (X x) at h
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hbase : X x ∈ H := by
    change 0 ≤ (X x) 0
    exact (chartAt (EuclideanHalfSpace 4) x x).property
  have hxx : X.symm (X x) = x := extChartAt_to_inv (I := 𝓡∂ 4) x
  have ht : Tendsto X.symm (𝓝[H] (X x)) (𝓝 x) := by
    have hc : ContinuousWithinAt X.symm H (X x) :=
      (continuousAt_extChartAt_symm (I := 𝓡∂ 4) x).continuousWithinAt
    simpa only [hxx] using hc.tendsto
  have hzero : forwardNormal s.delta q₀ = 0 := by
    simp [q₀, forwardNormal, rotateNormal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hF₀ : F (X x) 0 = 0 := by
    change (rimChart C 0 0 (f (X.symm (X x)))).val 0 = 0
    rw [hxx, hx, rimChart_apply_val C 0 0 hq₀_src]; simp [hzero, SSLeafPow.pow23]
  have hF₂ : F (X x) 2 = 0 := by
    change (rimChart C 0 0 (f (X.symm (X x)))).val 2 = 0
    rw [hxx, hx, rimChart_apply_val C 0 0 hq₀_src]; simp [hzero, SSLeafPow.pow23]
  exact not_injective_of_halfSpace_wedge hbase hder hF₀ hF₂ (ht.eventually hb) hLi

private theorem stageBaseWithCollars (T : LevelTree) (m : ℕ) :
    ∃ B : StageBase T (m + 1), ∀ s : SeamIndex T (m + 1), Nonempty (SeamCollar B s) :=
  SBA5.R4.stageBase_of_A2certified_and_parentR4
    ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18
    SBA5.R4.parentCompatibilityTargetR4_holds T (m + 1)

/-- Canonical rounded `(m+2)`-stage geometric tower over `linearTree`. -/
def linearCanonicalTower (m : ℕ) : GeometricTower linearTree (m + 1) where
  nonterminal _ _ := Nat.one_pos
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines linearTree (m + 1)
  smoothStage := smoothStageOf (stageBaseWithCollars linearTree m).choose fun s =>
    SSRimRounding.roundedSeam ((stageBaseWithCollars linearTree m).choose_spec s).some

theorem linearCanonicalTower_blockPin (m : ℕ) : BlockPin (linearCanonicalTower m) :=
  fun d v => SpinesR3Assembly.finiteSpines_block linearTree (m + 1) d v

/-- **EMPTY #4:** `Row4Design.RestrictedTower (linearCanonicalTower m)` is EMPTY for EVERY `m : ℕ`. -/
theorem restrictedTower_linearCanonicalTower_isEmpty (m : ℕ) :
    IsEmpty (RestrictedTower (linearCanonicalTower m)) := by
  constructor
  intro R
  let B := (stageBaseWithCollars linearTree m).choose
  let C : ∀ s : SeamIndex linearTree (m + 1), SeamCollar B s :=
    fun s => ((stageBaseWithCollars linearTree m).choose_spec s).some
  let s : SeamIndex linearTree (m + 1) := ⟨m, Nat.lt_succ_self m, (0 : Fin 1)⟩
  let Rs : ∀ t : SeamIndex linearTree (m + 1), RoundedSeam B t :=
    fun t => SSRimRounding.roundedSeam (C t)
  have hatlas : rimChart (C s) 0 0 ∈ (linearCanonicalTower m).smoothStage.charts.atlas := by
    let i : AtlasIndex B Rs := Sum.inr (Sum.inr ⟨s, Sum.inr (0, 0)⟩)
    have hi := smoothStageOf_atlas B Rs i
    change rimChart (C s) 0 0 ∈ (smoothStageOf B Rs).charts.atlas at hi
    exact hi
  exact not_smoothEmbedding4_stageMap_of_rimChart rfl (C s) R.tower.smoothStage
    (linearCanonicalTower m).smoothStage hatlas R.smooth

/-- **REFUTED FROZEN TARGET (B8a):** `Row4Design.restrictTowerTarget` is FALSE. -/
theorem not_restrictTowerTarget : ¬ restrictTowerTarget := by
  intro h
  obtain ⟨R⟩ := h linearTree 3 (linearCanonicalTower 3) (linearCanonicalTower_blockPin 3)
  exact (restrictedTower_linearCanonicalTower_isEmpty 3).false R

/-- `TriangularStage (linearCanonicalTower 3) G₃` is empty (since `G₃` cannot exist). -/
theorem triangularStage_linearCanonicalTower_isEmpty
    (G₃ : RestrictedTower (m := 3) (linearCanonicalTower 3)) :
    IsEmpty (TriangularStage (linearCanonicalTower 3) G₃) :=
  ⟨fun _ => (restrictedTower_linearCanonicalTower_isEmpty 3).false G₃⟩

end Poincare4D.VAA
