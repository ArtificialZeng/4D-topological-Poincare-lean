import H2PChamberPi1R2
import H1I1Defining
import B1XCutBands
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty

-- === BEGIN dev/probe/H2PPocketEuclidean_probe.lean ===

/-! Unit boundary half-5-ball pocket model (`Half5`, `Half5Open`, `Hemi4`, `EqSphere3`)
and rational strong deformation retraction of `Half5` onto `Hemi4`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N

def Half5 : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 ∧ 0 ≤ q.2}
def Half5Open : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 ∧ 0 ≤ q.2}
def Hemi4 : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2}
def EqSphere3 : Set Euclidean4 := {y | ‖y‖ = 1}

theorem hemi4_sub_half5 : Hemi4 ⊆ Half5 := fun _ h => ⟨h.1.le, h.2⟩
theorem half5Open_sub_half5 : Half5Open ⊆ Half5 := fun _ h => ⟨h.1.le, h.2⟩

theorem convex_half5 : Convex ℝ Half5 := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨?_, add_nonneg (mul_nonneg ha hq₁.2) (mul_nonneg hb hq₂.2)⟩
  change ‖a • q₁.1 + b • q₂.1‖ ^ 2 + (a * q₁.2 + b * q₂.2) ^ 2 ≤ 1
  have htri : ‖a • q₁.1 + b • q₂.1‖ ≤ a * ‖q₁.1‖ + b * ‖q₂.1‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • q₁.1 + b • q₂.1‖ ^ 2 ≤ (a * ‖q₁.1‖ + b * ‖q₂.1‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
  have hid : (a * ‖q₁.1‖ + b * ‖q₂.1‖) ^ 2 + (a * q₁.2 + b * q₂.2) ^ 2 =
      a * (a + b) * (‖q₁.1‖ ^ 2 + q₁.2 ^ 2) + b * (a + b) * (‖q₂.1‖ ^ 2 + q₂.2 ^ 2) -
        a * b * ((‖q₁.1‖ - ‖q₂.1‖) ^ 2 + (q₁.2 - q₂.2) ^ 2) := by ring
  rw [hab, mul_one, mul_one] at hid
  nlinarith [hq₁.1, hq₂.1, sq_nonneg (‖q₁.1‖ - ‖q₂.1‖), sq_nonneg (q₁.2 - q₂.2), mul_nonneg ha hb]

theorem half5_contractible : ContractibleSpace Half5 :=
  convex_half5.contractibleSpace ⟨(0, 0), by simp [Half5]⟩

private theorem hemi4_to_ball4 (q : Hemi4) : q.val.1 ∈ Metric.closedBall (0 : Euclidean4) 1 :=
  mem_closedBall_zero_iff.2
    ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [q.property.1, sq_nonneg q.val.2]))

private theorem ball4_to_hemi4 (u : Ball4) : (u.val, Real.sqrt (1 - ‖u.val‖ ^ 2)) ∈ Hemi4 := by
  have hle : ‖u.val‖ ^ 2 ≤ 1 ^ 2 :=
    (sq_le_sq₀ (norm_nonneg u.val) zero_le_one).2 (mem_closedBall_zero_iff.1 u.property)
  refine ⟨?_, Real.sqrt_nonneg _⟩
  change ‖u.val‖ ^ 2 + (Real.sqrt (1 - ‖u.val‖ ^ 2)) ^ 2 = 1
  rw [Real.sq_sqrt (by linarith)]; ring

def hemi4Homeo : Hemi4 ≃ₜ Ball4 where
  toFun q := ⟨q.val.1, hemi4_to_ball4 q⟩
  invFun u := ⟨(u.val, Real.sqrt (1 - ‖u.val‖ ^ 2)), ball4_to_hemi4 u⟩
  left_inv q := Subtype.ext (Prod.ext rfl (by
    dsimp; rw [show 1 - ‖q.val.1‖ ^ 2 = q.val.2 ^ 2 by linarith [q.property.1], Real.sqrt_sq q.property.2]))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk hemi4_to_ball4
  continuous_invFun := (continuous_subtype_val.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))).subtype_mk ball4_to_hemi4

theorem hemi4_contractible : ContractibleSpace Hemi4 := by
  let : ContractibleSpace Ball4 :=
    (convex_closedBall (0 : Euclidean4) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact hemi4Homeo.contractibleSpace

private theorem joined_sphere_of_ne_neg {u v : EqSphere3} (hne : u.val ≠ -v.val) : Joined u v := by
  let w : unitInterval → Euclidean4 := fun s => (1 - (s : ℝ)) • u.val + (s : ℝ) • v.val
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hw_nz : ∀ s : unitInterval, w s ≠ 0 := fun s h0 => by
    have heq : (1 - (s : ℝ)) • u.val = -((s : ℝ) • v.val) := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.property.2),
      Real.norm_of_nonneg s.property.1, show ‖u.val‖ = 1 from u.property,
      show ‖v.val‖ = 1 from v.property, mul_one, mul_one] at hn
    have hs : (s : ℝ) = 1 / 2 := by linarith
    have hsum : u.val + v.val = 0 := by
      have h1 : (1 / 2 : ℝ) • (u.val + v.val) = 0 := by
        rw [smul_add]; dsimp only [w] at h0; rw [hs] at h0; norm_num at h0; exact h0
      exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
    exact hne (eq_neg_of_add_eq_zero_left hsum)
  have hw_mem (s : unitInterval) : ‖w s‖⁻¹ • w s ∈ EqSphere3 := by
    change ‖‖w s‖⁻¹ • w s‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw_nz s))]
  exact ⟨{
    toFun := fun s => ⟨‖w s‖⁻¹ • w s, hw_mem s⟩
    continuous_toFun := ((hw_cont.norm.inv₀ fun s => norm_ne_zero_iff.2 (hw_nz s)).smul hw_cont).subtype_mk hw_mem
    source' := Subtype.ext (by dsimp [w]; simp [show ‖u.val‖ = 1 from u.property])
    target' := Subtype.ext (by dsimp [w]; simp [show ‖v.val‖ = 1 from v.property]) }⟩

theorem eqSphere3_pathConnected : PathConnectedSpace EqSphere3 := by
  let e₀ : EqSphere3 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    change ‖(EuclideanSpace.single 0 (1 : ℝ) : Euclidean4)‖ = 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
  let e₁ : EqSphere3 := ⟨EuclideanSpace.single 1 (1 : ℝ), by
    change ‖(EuclideanSpace.single 1 (1 : ℝ) : Euclidean4)‖ = 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
  have h01 : e₁.val ≠ -e₀.val := fun h => by
    have h1 := congrArg (fun v : Euclidean4 => v 1) h; simp [e₀, e₁] at h1
  have to_e0 (u : EqSphere3) : Joined u e₀ := by
    by_cases h : u.val = -e₀.val
    · have hu1 : u.val ≠ -e₁.val := fun h' => by
        have h1 := congrArg (fun v : Euclidean4 => v 1) (h.symm.trans h'); simp [e₀, e₁] at h1
      exact (joined_sphere_of_ne_neg hu1).trans (joined_sphere_of_ne_neg h01)
    · exact joined_sphere_of_ne_neg h
  exact ⟨⟨e₀⟩, fun x y => (to_e0 x).trans (to_e0 y).symm⟩

private def half5Tau (q : Euclidean4 × ℝ) : ℝ :=
  2 * (q.2 + 1) / (‖q.1‖ ^ 2 + (q.2 + 1) ^ 2)

private def half5RetRaw (q : Euclidean4 × ℝ) : Euclidean4 × ℝ :=
  (half5Tau q • q.1, half5Tau q * (q.2 + 1) - 1)

private theorem half5Ret_mem (q : Half5) : half5RetRaw q.val ∈ Hemi4 := by
  have hD : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]
  have htau_ge : 1 ≤ half5Tau q.val := (one_le_div hD).2 (by nlinarith [q.property.1])
  have htau_nn : 0 ≤ half5Tau q.val := by linarith
  refine ⟨?_, by change 0 ≤ half5Tau q.val * (q.val.2 + 1) - 1; nlinarith [htau_ge, q.property.2]⟩
  change ‖half5Tau q.val • q.val.1‖ ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg htau_nn]
  have hmul : half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) = 2 * (q.val.2 + 1) :=
    div_mul_cancel₀ _ hD.ne'
  calc (half5Tau q.val * ‖q.val.1‖) ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2
      = half5Tau q.val * (half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) - 2 * (q.val.2 + 1)) + 1 := by ring
    _ = 1 := by rw [hmul, sub_self, mul_zero, zero_add]

def half5Ret : C(Half5, Hemi4) where
  toFun q := ⟨half5RetRaw q.val, half5Ret_mem q⟩
  continuous_toFun := by
    have hq1 : Continuous (fun q : Half5 => q.val.1) := continuous_fst.comp continuous_subtype_val
    have hq2 : Continuous (fun q : Half5 => q.val.2) := continuous_snd.comp continuous_subtype_val
    have hD_ne (q : Half5) : ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 ≠ 0 := by
      have hpos : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]
      exact hpos.ne'
    have htau : Continuous (fun q : Half5 => half5Tau q.val) :=
      (continuous_const.mul (hq2.add continuous_const)).div
        (((hq1.norm.pow 2).add ((hq2.add continuous_const).pow 2))) hD_ne
    exact ((htau.smul hq1).prodMk ((htau.mul (hq2.add continuous_const)).sub continuous_const)).subtype_mk half5Ret_mem

theorem half5Ret_fixes {q : Half5} (hq : q.val ∈ Hemi4) : (half5Ret q).val = q.val := by
  have htau1 : half5Tau q.val = 1 := by
    unfold half5Tau; rw [show ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 = 2 * (q.val.2 + 1) by linarith [hq.1]]
    exact div_self (by linarith [hq.2])
  exact Prod.ext (by change half5Tau q.val • q.val.1 = q.val.1; rw [htau1, one_smul])
    (by change half5Tau q.val * (q.val.2 + 1) - 1 = q.val.2; rw [htau1]; ring)

private theorem half5Deform_mem (p : unitInterval × Half5) :
    (1 - (p.1 : ℝ)) • (half5Ret p.2).val + (p.1 : ℝ) • p.2.val ∈ Half5 :=
  convex_half5 (hemi4_sub_half5 (half5Ret p.2).property) p.2.property
    (sub_nonneg.2 p.1.property.2) p.1.property.1 (sub_add_cancel 1 (p.1 : ℝ))

def half5Deform : C(unitInterval × Half5, Half5) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (half5Ret p.2).val + (p.1 : ℝ) • p.2.val, half5Deform_mem p⟩
  continuous_toFun := by
    have hs : Continuous (fun p : unitInterval × Half5 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hs).smul (continuous_subtype_val.comp (half5Ret.continuous.comp continuous_snd))).add
      (hs.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk half5Deform_mem

theorem half5Deform_zero (q : Half5) : (half5Deform (0, q)).val = (half5Ret q).val := by
  change (1 - (0 : ℝ)) • (half5Ret q).val + (0 : ℝ) • q.val = (half5Ret q).val; simp

theorem half5Deform_one (q : Half5) : half5Deform (1, q) = q :=
  Subtype.ext (by change (1 - (1 : ℝ)) • (half5Ret q).val + (1 : ℝ) • q.val = q.val; simp)

theorem half5Deform_fixes (s : unitInterval) {q : Half5} (hq : q.val ∈ Hemi4) :
    half5Deform (s, q) = q :=
  Subtype.ext (by
    change (1 - (s : ℝ)) • (half5Ret q).val + (s : ℝ) • q.val = q.val
    rw [half5Ret_fixes hq, ← add_smul, sub_add_cancel, one_smul])

end Poincare4D.H2N

-- === BEGIN dev/probe/H2PPocketChart_probe.lean ===
/-! Coordinate chart embedding of the boundary half-5-ball pocket inside an open
resident neighborhood `interior A ∩ band R lo hi` on side `s` of `W U`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section ChartPocket
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
def otherSide (s : H1.Handle.Side) : H1.Handle.Side := H1.Handle.Side.casesOn s .top .bottom
def vdist (U : Opens P) (s : H1.Handle.Side) (x : W U) : ℝ :=
  H1.Handle.Side.casesOn s (level U x) (1 - level U x)
theorem vdist_nonneg (s : H1.Handle.Side) (x : W U) : 0 ≤ vdist U s x := by
  cases s with | bottom => exact x.val.2.property.1 | top => exact sub_nonneg.2 x.val.2.property.2
theorem vdist_smooth (s : H1.Handle.Side) : ContMDiff nativeModel 𝓘(ℝ) ∞ (vdist U s) := by
  cases s with | bottom => exact level_smooth | top => exact contMDiff_const.sub level_smooth
theorem opens_coe_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (V : Opens M) :
    ContMDiff I I ∞ (Subtype.val : V → M) := fun v =>
  contMDiffAt_iff_target.2 ⟨continuous_subtype_val.continuousAt,
    (contMDiffOn_extChartAt (I := I) (x := v)).contMDiffAt
      (extChartAt_source I v ▸ (chartAt H v).open_source.mem_nhds (mem_chart_source H v))⟩
theorem horiz_smooth : ContMDiff nativeModel 𝓘(ℝ, Euclidean4) ∞ (fun x : W U => x.val.1) :=
  contMDiff_fst.comp (opens_coe_smooth (CappedBoundary.cappedOpen U))
theorem bottom_smooth_map (p : P) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) nativeModel ∞ (fun q : P => bottom (U : Set P) q) p :=
  contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
    (bottom (U : Set P)).continuous.continuousAt (contMDiffAt_id.prodMk contMDiffAt_const)
theorem top_smooth_map (u : U) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) nativeModel ∞ (fun q : U => top (U : Set P) q) u :=
  contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
    ((top (U : Set P)).continuous.comp continuous_id).continuousAt
    ((opens_coe_smooth U u).prodMk contMDiffAt_const)
theorem not_critical_of_curve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {m : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f m)
    {γ : ℝ → M} (hγ0 : γ 0 = m) (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ 0)
    {d : ℝ} (hd : HasDerivAt (f ∘ γ) d 0) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt I f m := by
  subst hγ0; intro hcrit
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := I) (I'' := 𝓘(ℝ)) (0 : ℝ)
    (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [show mfderiv I 𝓘(ℝ) f (γ 0) = 0 from hcrit, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hcomp
  have h0 := ContinuousLinearMap.congr_fun hcomp ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_eq_zero_iff _ (NormedSpace.fromTangentSpace _).symm.injective] at h0
  rw [hd.hasFDerivAt.fderiv] at h0
  exact hne (by simpa using h0)
private theorem norm_sq_smooth : ContDiff ℝ ∞ (fun v : Euclidean4 => ‖v‖ ^ 2) := by
  rw [show (fun v : Euclidean4 => ‖v‖ ^ 2) = fun v => ∑ i : Fin 4, (v i) ^ 2 from
    funext fun v => by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
structure RawChartPocket (R : OriginalRealization U) (A : Set (W U)) (s : H1.Handle.Side) (lo hi : ℕ) where
  p₀ : P
  c₀ : Euclidean4
  r : ℝ
  hr : 0 < r
  V_E : Set Euclidean4
  hVE_open : IsOpen V_E
  v_sub : V_E ⊆ (chartAt Euclidean4 p₀).target
  v_symm_U : s = .top → ∀ y ∈ V_E, (chartAt Euclidean4 p₀).symm y ∈ (U : Set P)
  G : Set (W U)
  hG_open : IsOpen G
  g_src : ∀ x ∈ G, x.val.1 ∈ (chartAt Euclidean4 p₀).source
  g_top_VE : s = .top → ∀ x ∈ G, (chartAt Euclidean4 p₀) x.val.1 ∈ V_E ∧ x.val.1 ∈ (U : Set P)
  g_vdist : ∀ x ∈ G, vdist U s x < 1 / 2
  u : W U → ℝ
  u_def : ∀ x, u x = (r ^ 2)⁻¹ * (‖(chartAt Euclidean4 p₀) x.val.1 - c₀‖ ^ 2 + (vdist U s x) ^ 2)
  hu_sm : ContMDiffOn nativeModel 𝓘(ℝ) ∞ u G
  closedBall4 : Set (W U)
  cb4_def : closedBall4 = {x ∈ G | u x ≤ 4}
  hCB4_comp : IsCompact closedBall4
  hCB4_OG : closedBall4 ⊆ interior A ∩ H1.band R lo hi
  closedPocket : Set (W U)
  openPocket : Set (W U)
  hemiPocket : Set (W U)
  cp_def : closedPocket = {x ∈ G | u x ≤ 1}
  op_def : openPocket = {x ∈ G | u x < 1}
  hp_def : hemiPocket = {x ∈ G | u x = 1}
  closed_isCompact : IsCompact closedPocket
  open_isOpen : IsOpen openPocket
  hemi_isCompact : IsCompact hemiPocket
  off_otherSide : Disjoint closedPocket (sideSet U (otherSide s))
  embHomeo : Half5 ≃ₜ closedPocket
  emb_hemi_iff : ∀ q : Half5, (embHomeo q).val ∈ hemiPocket ↔ q.val ∈ Hemi4
  emb_open_iff : ∀ q : Half5, (embHomeo q).val ∈ openPocket ↔ q.val ∈ Half5Open
  emb_side_iff : ∀ q : Half5, (embHomeo q).val ∈ sideSet U s ↔ q.val.2 = 0

theorem exists_rawChartPocket (R : OriginalRealization U) {A : Set (W U)}
    (s : H1.Handle.Side) {lo hi : ℕ}
    (hz₀ : (interior A ∩ H1.band R lo hi ∩ sideSet U s).Nonempty) :
    Nonempty (RawChartPocket R A s lo hi) := by
  classical
  obtain ⟨z₀, ⟨hz₀_int, hz₀_band⟩, hz₀_side⟩ := hz₀
  let OpenGood : Set (W U) := interior A ∩ H1.band R lo hi
  have hOG_open : IsOpen OpenGood := isOpen_interior.inter
    ((isOpen_lt continuous_const (H1.function_continuous R)).inter (isOpen_lt (H1.function_continuous R) continuous_const))
  let p₀ : P := z₀.val.1; let e := chartAt Euclidean4 p₀; let c₀ : Euclidean4 := e p₀
  let S_P : Set P := H1.Handle.Side.casesOn s e.source (e.source ∩ (U : Set P))
  have hSP_open : IsOpen S_P := by
    cases s with | bottom => exact e.open_source | top => exact e.open_source.inter U.isOpen
  have hp₀_SP : p₀ ∈ S_P := by
    cases s
    · exact mem_chart_source Euclidean4 p₀
    · obtain ⟨u', hu'⟩ := hz₀_side
      exact ⟨mem_chart_source Euclidean4 p₀, (show p₀ = u'.val by change z₀.val.1 = u'.val; rw [← hu']; rfl) ▸ u'.property⟩
  let V_E : Set Euclidean4 := e.target ∩ e.symm ⁻¹' S_P
  have hVE_open : IsOpen V_E := e.continuousOn_symm.isOpen_inter_preimage e.open_target hSP_open
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hVE_open c₀
    ⟨e.map_source (mem_chart_source _ _), by change e.symm (e p₀) ∈ S_P; rw [e.left_inv (mem_chart_source _ _)]; exact hp₀_SP⟩
  let r₁ : ℝ := min (1 / 8) (δ₁ / 2)
  have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hB₁_VE : Metric.closedBall c₀ r₁ ⊆ V_E := fun y hy =>
    hball₁ (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) ((min_le_right _ _).trans_lt (by linarith)))
  let Dom₁ := Metric.closedBall c₀ r₁ × Icc (0 : ℝ) (1 / 2)
  let liftW : Dom₁ → W U := fun q =>
    if hs : s = .bottom then
      ⟨(e.symm q.1.val, ⟨q.2.val, q.2.property.1, q.2.property.2.trans (by norm_num)⟩),
        Or.inl (q.2.property.2.trans_lt (by norm_num))⟩
    else
      ⟨(e.symm q.1.val, ⟨1 - q.2.val, by linarith [q.2.property.2], by linarith [q.2.property.1]⟩),
        Or.inr (by cases s with | bottom => exact absurd rfl hs | top => exact (hB₁_VE q.1.property).2.2)⟩
  have hlift_cont : Continuous liftW := by
    have he_cont : Continuous (fun q : Dom₁ => e.symm q.1.val) :=
      e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => (hB₁_VE q.1.property).1
    have ht_cont : Continuous (fun q : Dom₁ => q.2.val) := continuous_subtype_val.comp continuous_snd
    cases s
    · exact (he_cont.prodMk (ht_cont.subtype_mk fun q => ⟨q.2.property.1, q.2.property.2.trans (by norm_num)⟩)).subtype_mk
        fun q => Or.inl (q.2.property.2.trans_lt (by norm_num))
    · exact (he_cont.prodMk ((continuous_const.sub ht_cont).subtype_mk
        fun q => ⟨by linarith [q.2.property.2], by linarith [q.2.property.1]⟩)).subtype_mk
        (fun q => Or.inr (hB₁_VE q.1.property).2.2)
  let q₀ : Dom₁ := (⟨c₀, Metric.mem_closedBall_self hr₁.le⟩, ⟨0, left_mem_Icc.2 (by norm_num)⟩)
  have hlift_q₀ : liftW q₀ = z₀ := by
    cases s
    · obtain ⟨p', hp'⟩ := hz₀_side; have hp : p₀ = p' := by change z₀.val.1 = p'; rw [← hp']; rfl
      rw [← hp']; exact Subtype.ext (Prod.ext (by change e.symm c₀ = p'; rw [← hp]; exact e.left_inv (mem_chart_source _ _)) rfl)
    · obtain ⟨u', hu'⟩ := hz₀_side; have hp : p₀ = u'.val := by change z₀.val.1 = u'.val; rw [← hu']; rfl
      rw [← hu']; exact Subtype.ext (Prod.ext (by change e.symm c₀ = u'.val; rw [← hp]; exact e.left_inv (mem_chart_source _ _))
        (Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)))
  obtain ⟨δ₂, hδ₂, hnhds⟩ := Metric.isOpen_iff.1 (hOG_open.preimage hlift_cont) q₀
    (by change liftW q₀ ∈ OpenGood; rw [hlift_q₀]; exact ⟨hz₀_int, hz₀_band⟩)
  let r : ℝ := min (r₁ / 3) (min (δ₂ / 4) (1 / 16))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr_r₁ : 3 * r ≤ r₁ := by have := min_le_left (r₁ / 3) (min (δ₂ / 4) (1 / 16)); linarith
  have hr_δ₂ : 2 * r < δ₂ := by have := (min_le_right (r₁ / 3) _).trans (min_le_left (δ₂ / 4) (1 / 16)); linarith
  let G : Set (W U) := {x : W U | x.val.1 ∈ S_P ∧ vdist U s x < 1 / 2}
  have hG_open : IsOpen G := (hSP_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Iio.preimage (vdist_smooth s).continuous)
  let u : W U → ℝ := fun x => (r ^ 2)⁻¹ * (‖e x.val.1 - c₀‖ ^ 2 + (vdist U s x) ^ 2)
  have he_src : ∀ x ∈ G, x.val.1 ∈ e.source := fun x hx => by
    cases s with | bottom => exact hx.1 | top => exact hx.1.1
  have hu_sm : ContMDiffOn nativeModel 𝓘(ℝ) ∞ u G :=
    contMDiffOn_const.mul (((norm_sq_smooth.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart.comp horiz_smooth.contMDiffOn he_src).sub contMDiffOn_const))).add
      ((vdist_smooth s).contMDiffOn.pow 2))
  let B4_model : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 4 ∧ 0 ≤ q.2}
  have hB4_comp : IsCompact B4_model :=
    (isCompact_closedBall (0 : Euclidean4 × ℝ) 2).of_isClosed_subset
      ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
      fun q hq => mem_closedBall_zero_iff.2 (by
        rw [Prod.norm_def]
        exact max_le ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2]))
          (by rw [Real.norm_of_nonneg hq.2]; exact (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖])))
  have q_in_dom {q : Euclidean4 × ℝ} (hq : q ∈ B4_model) :
      c₀ + r • q.1 ∈ Metric.closedBall c₀ r₁ ∧ r * q.2 ∈ Icc (0 : ℝ) (1 / 2) := by
    have hq1 : ‖q.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2])
    have hq2 : q.2 ≤ 2 := (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖])
    have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ⟨mul_nonneg hr.le hq.2, by nlinarith⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  let uncoords : B4_model → W U := fun q =>
    liftW (⟨c₀ + r • q.val.1, (q_in_dom q.property).1⟩, ⟨r * q.val.2, (q_in_dom q.property).2⟩)
  have hunc_cont : Continuous uncoords := hlift_cont.comp
    (((continuous_const.add ((continuous_fst.comp continuous_subtype_val).const_smul r)).subtype_mk
        fun q => (q_in_dom q.property).1).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).subtype_mk fun q => (q_in_dom q.property).2))
  have hunc_OG (q : B4_model) : uncoords q ∈ OpenGood := by
    apply hnhds
    have hq1 : ‖q.val.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg q.val.2])
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    exact max_lt (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; linarith)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le q.property.2)]; linarith)
  have hunc_read (q : B4_model) :
      uncoords q ∈ G ∧ e (uncoords q).val.1 - c₀ = r • q.val.1 ∧
      vdist U s (uncoords q) = r * q.val.2 ∧ u (uncoords q) = ‖q.val.1‖ ^ 2 + q.val.2 ^ 2 := by
    have hVE := hB₁_VE (q_in_dom q.property).1
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have hv : vdist U s (uncoords q) = r * q.val.2 := by
      cases s with | bottom => rfl | top => change 1 - (1 - r * q.val.2) = r * q.val.2; ring
    have hx1 : (uncoords q).val.1 = e.symm (c₀ + r • q.val.1) := by cases s <;> rfl
    have he1 : e (uncoords q).val.1 - c₀ = r • q.val.1 := by rw [hx1, e.right_inv hVE.1, add_sub_cancel_left]
    refine ⟨⟨by rw [hx1]; exact hVE.2, by rw [hv]; linarith⟩, he1, hv, ?_⟩
    dsimp only [u]; rw [he1, hv, norm_smul, Real.norm_of_nonneg hr.le]
    have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'; field_simp [hsq]; ring
  let coords : W U → Euclidean4 × ℝ := fun x => (r⁻¹ • (e x.val.1 - c₀), r⁻¹ * vdist U s x)
  have hleft_unc {x : W U} (hxG : x ∈ G) (hux : u x ≤ 4) :
      ∃ hm : coords x ∈ B4_model, uncoords ⟨coords x, hm⟩ = x := by
    have hm : coords x ∈ B4_model := ⟨by
      change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 4
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
        _ ≤ 4 := hux, mul_nonneg (inv_nonneg.2 hr.le) (vdist_nonneg s x)⟩
    refine ⟨hm, Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
    · have hx1 : (uncoords ⟨coords x, hm⟩).val.1 = e.symm (c₀ + r • (r⁻¹ • (e x.val.1 - c₀))) := by cases s <;> rfl
      rw [hx1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, e.left_inv (he_src x hxG)]
    · cases s
      · change r * (r⁻¹ * level U x) = level U x; field_simp [hr.ne']
      · change 1 - r * (r⁻¹ * (1 - level U x)) = level U x; field_simp [hr.ne']; ring
  let closedBall4 : Set (W U) := {x ∈ G | u x ≤ 4}
  have hCB4_eq : closedBall4 = range uncoords := Set.ext fun x =>
    ⟨fun ⟨hxG, hux⟩ => by obtain ⟨hm, heq⟩ := hleft_unc hxG hux; exact ⟨⟨coords x, hm⟩, heq⟩,
     fun ⟨q, hq⟩ => hq ▸ ⟨(hunc_read q).1, (hunc_read q).2.2.2.trans_le q.property.1⟩⟩
  have hCB4_comp : IsCompact closedBall4 := by
    let : CompactSpace B4_model := isCompact_iff_compactSpace.mp hB4_comp
    rw [hCB4_eq]; exact isCompact_range hunc_cont
  let closedPocket : Set (W U) := {x ∈ G | u x ≤ 1}
  let openPocket : Set (W U) := {x ∈ G | u x < 1}
  let hemiPocket : Set (W U) := {x ∈ G | u x = 1}
  have hopen_isOpen : IsOpen openPocket := hu_sm.continuousOn.isOpen_inter_preimage hG_open isOpen_Iio
  let embRaw : Half5 → W U := fun q => uncoords ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
  have hemb_cont : Continuous embRaw := hunc_cont.comp
    (continuous_subtype_val.subtype_mk fun q => ⟨q.property.1.trans (by norm_num), q.property.2⟩)
  have hemb_inj : Injective embRaw := fun q₁ q₂ h => by
    have r1 := hunc_read ⟨q₁.val, ⟨q₁.property.1.trans (by norm_num), q₁.property.2⟩⟩
    have r2 := hunc_read ⟨q₂.val, ⟨q₂.property.1.trans (by norm_num), q₂.property.2⟩⟩
    exact Subtype.ext (Prod.ext ((smul_right_injective _ hr.ne')
      (r1.2.1.symm.trans ((congrArg (fun x : W U => e x.val.1 - c₀) h).trans r2.2.1)))
      (by have := r1.2.2.1.symm.trans ((congrArg (vdist U s) h).trans r2.2.2.1); nlinarith [hr]))
  have hemb_range : range embRaw = closedPocket := Set.ext fun x =>
    ⟨by rintro ⟨q, rfl⟩; have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
        exact ⟨rd.1, rd.2.2.2.trans_le q.property.1⟩,
     by rintro ⟨hxG, hux⟩; obtain ⟨hm, heq⟩ := hleft_unc hxG (hux.trans (by norm_num))
        refine ⟨⟨coords x, ?_, hm.2⟩, heq⟩
        change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
          _ ≤ 1 := hux⟩
  let : CompactSpace Half5 := isCompact_iff_compactSpace.mp (hB4_comp.of_isClosed_subset
    ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isClosed_le continuous_const continuous_snd)) fun q hq => ⟨hq.1.trans (by norm_num), hq.2⟩)
  let embHomeo : Half5 ≃ₜ closedPocket :=
    (hemb_cont.isClosedEmbedding hemb_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hemb_range)
  have hclosed_comp : IsCompact closedPocket := hemb_range ▸ isCompact_range hemb_cont
  have hhemi_comp : IsCompact hemiPocket := hclosed_comp.of_isClosed_subset
    (by rw [show hemiPocket = closedPocket ∩ openPocketᶜ from Set.ext fun x =>
          ⟨fun hx => ⟨⟨hx.1, hx.2.le⟩, fun h => hx.2.not_lt h.2⟩,
           fun ⟨⟨hxG, hle⟩, hn⟩ => ⟨hxG, le_antisymm hle (not_lt.1 fun hlt => hn ⟨hxG, hlt⟩)⟩⟩]
        exact hclosed_comp.isClosed.inter hopen_isOpen.isClosed_compl) fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨⟨p₀, c₀, r, hr, V_E, hVE_open, inter_subset_left, fun hs y hy => by subst hs; exact hy.2.2,
    G, hG_open, he_src,
    fun hs x hx => by subst hs; exact ⟨⟨e.map_source hx.1.1, by change e.symm (e x.val.1) ∈ _; rw [e.left_inv hx.1.1]; exact hx.1⟩, hx.1.2⟩,
    fun _ hx => hx.2, u, fun _ => rfl, hu_sm, closedBall4, rfl, hCB4_comp,
    by rw [hCB4_eq]; rintro _ ⟨q, rfl⟩; exact hunc_OG q,
    closedPocket, openPocket, hemiPocket, rfl, rfl, rfl, hclosed_comp, hopen_isOpen, hhemi_comp,
    disjoint_left.2 (fun x hx hs_oth => by
      have hvlt : vdist U s x < 1 / 2 := hx.1.2
      cases s
      · obtain ⟨u', hu'⟩ := hs_oth; have : level U x = 1 := by rw [← hu']; rfl
        change level U x < 1 / 2 at hvlt; linarith
      · obtain ⟨p', hp'⟩ := hs_oth; have : level U x = 0 := by rw [← hp']; rfl
        change 1 - level U x < 1 / 2 at hvlt; linarith),
    embHomeo,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      exact ⟨fun h => ⟨rd.2.2.2.symm.trans h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans h.1⟩⟩,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      exact ⟨fun h => ⟨rd.2.2.2.symm.trans_lt h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans_lt h.1⟩⟩,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      change embRaw q ∈ sideSet U s ↔ q.val.2 = 0
      cases s
      · exact ⟨fun ⟨p', hp'⟩ => (mul_eq_zero.1 (rd.2.2.1 ▸ show vdist U .bottom (embRaw q) = 0 by rw [← hp']; rfl)).resolve_left hr.ne',
               fun h0 => ⟨(embRaw q).val.1, Subtype.ext (Prod.ext rfl (Subtype.ext (by
                 change 0 = level U (embRaw q); have hv := rd.2.2.1; rw [h0, mul_zero] at hv; exact hv.symm)))⟩⟩
      · exact ⟨fun ⟨u', hu'⟩ => (mul_eq_zero.1 (rd.2.2.1 ▸ show vdist U .top (embRaw q) = 0 by rw [← hu']; exact sub_self 1)).resolve_left hr.ne',
               fun h0 => ⟨⟨(embRaw q).val.1, rd.1.1.2⟩, Subtype.ext (Prod.ext rfl (Subtype.ext (by
                 change 1 = level U (embRaw q); have hv := rd.2.2.1; rw [h0, mul_zero] at hv
                 change 1 - level U (embRaw q) = 0 at hv; linarith)))⟩⟩⟩⟩

end ChartPocket
end Poincare4D.H2N

-- === BEGIN dev/probe/H2PPocketNeat_probe.lean ===
/-! Smooth regular defining function (`NeatFrontier`) on `A \ openPocket` obtained by
blending the original defining function `N.ρ` with `N.c + (u - 1)` across `2 ≤ u ≤ 4`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section PocketNeat
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
structure PocketInTail (R : OriginalRealization U) (A : Set (W U)) (s : H1.Handle.Side) (lo hi : ℕ) where
  closedPocket : Set (W U)
  openPocket : Set (W U)
  hemiPocket : Set (W U)
  closed_isCompact : IsCompact closedPocket
  open_isOpen : IsOpen openPocket
  hemi_isCompact : IsCompact hemiPocket
  open_sub_closed : openPocket ⊆ closedPocket
  hemi_sub_closed : hemiPocket ⊆ closedPocket
  hemi_eq_diff : closedPocket \ openPocket = hemiPocket
  in_interior : closedPocket ⊆ interior A
  in_band : closedPocket ⊆ H1.band R lo hi
  off_otherSide : Disjoint closedPocket (sideSet U (otherSide s))
  embHomeo : Half5 ≃ₜ closedPocket
  emb_hemi_iff : ∀ q : Half5, (embHomeo q).val ∈ hemiPocket ↔ q.val ∈ Hemi4
  emb_open_iff : ∀ q : Half5, (embHomeo q).val ∈ openPocket ↔ q.val ∈ Half5Open
  emb_side_iff : ∀ q : Half5, (embHomeo q).val ∈ sideSet U s ↔ q.val.2 = 0
  neatNew : H1.NeatFrontier U (A \ openPocket)
  frontier_eq : frontier (A \ openPocket) = frontier A ∪ hemiPocket
  frontier_disjoint : Disjoint (frontier A) hemiPocket
theorem exists_pocketInTail (R : OriginalRealization U) {A : Set (W U)}
    (N : H1.NeatFrontier U A) (s : H1.Handle.Side) {lo hi : ℕ}
    (hz₀ : (interior A ∩ H1.band R lo hi ∩ sideSet U s).Nonempty) :
    Nonempty (PocketInTail R A s lo hi) := by
  classical
  obtain ⟨C⟩ := exists_rawChartPocket R s hz₀
  let e := chartAt Euclidean4 C.p₀
  have hu_cont : ContinuousOn C.u C.G := C.hu_sm.continuousOn
  have hmem_CB4 (x : W U) : x ∈ C.closedBall4 ↔ x ∈ C.G ∧ C.u x ≤ 4 := by rw [C.cb4_def]; rfl
  have hmem_CP (x : W U) : x ∈ C.closedPocket ↔ x ∈ C.G ∧ C.u x ≤ 1 := by rw [C.cp_def]; rfl
  have hmem_OP (x : W U) : x ∈ C.openPocket ↔ x ∈ C.G ∧ C.u x < 1 := by rw [C.op_def]; rfl
  have hmem_HP (x : W U) : x ∈ C.hemiPocket ↔ x ∈ C.G ∧ C.u x = 1 := by rw [C.hp_def]; rfl
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := (⊤ : ℕ∞))
    (isClosed_Ici (a := (4 : ℝ))) (isClosed_Iic (a := (2 : ℝ)))
    (disjoint_left.2 fun t ht4 ht2 => by change (4 : ℝ) ≤ t at ht4; change t ≤ 2 at ht2; linarith)
  have hχ_zero (t : ℝ) (ht : 4 ≤ t) : χ t = 0 := ((mem_nhdsSet_iff_forall.mp hχ0) t ht).self_of_nhds
  have hχ_one (t : ℝ) (ht : t ≤ 2) : χ t = 1 := ((mem_nhdsSet_iff_forall.mp hχ1) t ht).self_of_nhds
  let ρ' : W U → ℝ := fun x => if x ∈ C.G then (1 - χ (C.u x)) * N.ρ x + χ (C.u x) * (N.c + (C.u x - 1)) else N.ρ x
  have hρ'_off_CB4 (x : W U) (hx : x ∉ C.closedBall4) : ρ' x = N.ρ x := by
    dsimp only [ρ']; by_cases hxG : x ∈ C.G
    · rw [if_pos hxG, hχ_zero (C.u x) (not_le.1 fun hle => hx ((hmem_CB4 x).2 ⟨hxG, hle⟩)).le]; ring
    · exact if_neg hxG
  have hρ'_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ' := fun x => by
    by_cases hxG : x ∈ C.G
    · exact ((((contMDiffOn_const.sub (χ.contMDiff.comp_contMDiffOn C.hu_sm)).mul N.smooth.contMDiffOn).add
        ((χ.contMDiff.comp_contMDiffOn C.hu_sm).mul (contMDiffOn_const.add (C.hu_sm.sub contMDiffOn_const)))).contMDiffAt
        (C.hG_open.mem_nhds hxG)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (C.hG_open.mem_nhds hxG) fun y hy => by dsimp only [ρ']; exact if_pos hy)
    · exact N.smooth.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => hxG ((hmem_CB4 x).1 h).1) hρ'_off_CB4)
  have hN_int (y : W U) (hy : y ∈ C.closedBall4) : N.c < N.ρ y :=
    lt_of_le_of_ne ((Set.ext_iff.mp N.eq y).1 (interior_subset (C.hCB4_OG hy).1)) fun heq =>
      (show y ∈ frontier A by rw [H1.neatLevelTarget_holds U A N]; exact heq.symm).2 (C.hCB4_OG hy).1
  have hnew_eq : A \ C.openPocket = {x | N.c ≤ ρ' x} := Set.ext fun x =>
    ⟨fun ⟨hxA, hnop⟩ => by
      change N.c ≤ ρ' x; by_cases hxCB : x ∈ C.closedBall4
      · have hxG := ((hmem_CB4 x).1 hxCB).1; have hu1 : 1 ≤ C.u x := not_lt.1 fun hlt => hnop ((hmem_OP x).2 ⟨hxG, hlt⟩)
        dsimp only [ρ']; rw [if_pos hxG]; have h1 := mul_nonneg (sub_nonneg.2 (hχ (C.u x)).2) (hN_int x hxCB).le
        have h2 := mul_nonneg (hχ (C.u x)).1 (sub_nonneg.2 hu1); linarith
      · rw [hρ'_off_CB4 x hxCB]; exact (Set.ext_iff.mp N.eq x).1 hxA,
     fun hge => by
      change N.c ≤ ρ' x at hge; by_cases hxCB : x ∈ C.closedBall4
      · refine ⟨interior_subset (C.hCB4_OG hxCB).1, fun hop => ?_⟩
        have hu1 := ((hmem_OP x).1 hop).2; dsimp only [ρ'] at hge
        rw [if_pos ((hmem_CB4 x).1 hxCB).1, hχ_one (C.u x) (hu1.le.trans (by norm_num))] at hge; linarith
      · rw [hρ'_off_CB4 x hxCB] at hge
        exact ⟨(Set.ext_iff.mp N.eq x).2 hge, fun hop => by
          have hp' := (hmem_OP x).1 hop; exact hxCB ((hmem_CB4 x).2 ⟨hp'.1, hp'.2.le.trans (by norm_num)⟩)⟩⟩
  have hlevel_iff (x : W U) : ρ' x = N.c ↔ N.ρ x = N.c ∨ x ∈ C.hemiPocket :=
    ⟨fun heq => by
      by_cases hxCB : x ∈ C.closedBall4
      · have hxG := ((hmem_CB4 x).1 hxCB).1; right; refine (hmem_HP x).2 ⟨hxG, ?_⟩
        dsimp only [ρ'] at heq; rw [if_pos hxG] at heq
        by_cases hu2 : C.u x ≤ 2
        · rw [hχ_one (C.u x) hu2] at heq; linarith
        · have hu2' : 2 < C.u x := not_le.1 hu2; by_cases ht0 : χ (C.u x) = 0
          · rw [ht0] at heq; linarith [hN_int x hxCB]
          · have hpos1 := mul_nonneg (sub_nonneg.2 (hχ (C.u x)).2) (hN_int x hxCB).le
            have hpos2 := mul_pos (lt_of_le_of_ne (hχ (C.u x)).1 (Ne.symm ht0)) (show 0 < C.u x - 1 by linarith); linarith
      · left; rwa [hρ'_off_CB4 x hxCB] at heq,
     fun h => h.elim (fun hN0 => by rw [hρ'_off_CB4 x fun hc => (hN_int x hc).ne' hN0, hN0])
      (fun hhm => by
        have hp' := (hmem_HP x).1 hhm
        dsimp only [ρ']; rw [if_pos hp'.1, hχ_one (C.u x) (hp'.2.le.trans (by norm_num)), hp'.2]; ring)⟩
  let g : W U → ℝ := fun y => N.c + (C.u y - 1)
  have hρ'_eq_g (x : W U) (hx : x ∈ C.hemiPocket) : ρ' =ᶠ[𝓝 x] g := by
    have hp' := (hmem_HP x).1 hx
    refine Filter.eventually_of_mem ((hu_cont.isOpen_inter_preimage C.hG_open isOpen_Iio).mem_nhds
      ⟨hp'.1, by change C.u x < 2; rw [hp'.2]; norm_num⟩) fun y hy => ?_
    dsimp only [ρ', g]; rw [if_pos hy.1, hχ_one (C.u y) (le_of_lt hy.2)]; ring
  have hd_quad : HasDerivAt (fun τ : ℝ => N.c + (2 * τ + τ ^ 2)) 2 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).add ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add N.c using 1; ring
  have hbot_reg_hemi {p : P} (hp : bottom (U : Set P) p ∈ C.hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : P => ρ' (bottom (U : Set P) q)) p := by
    have hp' := (hmem_HP _).1 hp; cases hs : s
    · subst hs
      have hv0 : vdist U .bottom (bottom (U : Set P) p) = 0 := rfl; have hsq : C.r ^ 2 ≠ 0 := pow_ne_zero 2 C.hr.ne'
      have hnorm : ‖e p - C.c₀‖ ^ 2 = C.r ^ 2 := by
        have hu1 := hp'.2; rw [C.u_def, hv0] at hu1
        change (C.r ^ 2)⁻¹ * (‖e p - C.c₀‖ ^ 2 + 0 ^ 2) = 1 at hu1; nlinarith [mul_inv_cancel₀ hsq]
      let v := e p - C.c₀; have hp_src : p ∈ e.source := C.g_src _ hp'.1; have hpe_t := e.map_source hp_src
      let γP : ℝ → P := fun τ => if e p + τ • v ∈ e.target then e.symm (e p + τ • v) else p
      have hγP0 : γP 0 = p := by dsimp [γP]; rw [zero_smul, add_zero, if_pos hpe_t, e.left_inv hp_src]
      have hev_t : ∀ᶠ τ in 𝓝 (0 : ℝ), e p + τ • v ∈ e.target :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (e.open_target.mem_nhds (by simpa using hpe_t))
      have hγP_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γP 0 :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := C.p₀)).contMDiffAt
          (e.open_target.mem_nhds (by simpa using hpe_t))).comp 0
          ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)).congr_of_eventuallyEq
          (hev_t.mono fun τ hτ => by dsimp [γP]; exact if_pos hτ)
      have hbot_γ : ContinuousAt (fun τ : ℝ => bottom (U : Set P) (γP τ)) 0 :=
        ((bottom (U : Set P)).continuous.continuousAt).comp hγP_sm.continuousAt
      have hev_g := hbot_γ.eventually (show ∀ᶠ y in 𝓝 (bottom (U : Set P) (γP 0)), ρ' y = g y from hγP0.symm ▸ hρ'_eq_g _ hp)
      have hev_fn : ((fun q : P => ρ' (bottom (U : Set P) q)) ∘ γP) =ᶠ[𝓝 (0 : ℝ)] fun τ => N.c + (2 * τ + τ ^ 2) := by
        filter_upwards [hev_t, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (bottom (U : Set P) (γP τ)) = _; rw [hgτ]; dsimp only [g, γP]; rw [C.u_def, if_pos hτ]
        have hv_q : vdist U .bottom (bottom (U : Set P) (e.symm (e p + τ • v))) = 0 := rfl
        have hvec : e (bottom (U : Set P) (e.symm (e p + τ • v))).val.1 - C.c₀ = (1 + τ) • v := by
          change e (e.symm (e p + τ • v)) - C.c₀ = (1 + τ) • v; rw [e.right_inv hτ]; dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hmul : (C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) = (1 + τ) ^ 2 := by
          rw [zero_pow two_ne_zero, add_zero, mul_comm ((1 + τ) ^ 2), ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
        change N.c + ((C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) - 1) = _; rw [hmul]; ring
      exact not_critical_of_curve (hρ'_sm.contMDiffAt.comp p (bottom_smooth_map p)) hγP0 hγP_sm
        (hd_quad.congr_of_eventuallyEq hev_fn) (by norm_num)
    · subst hs; have hvlt := C.g_vdist _ hp'.1; change 1 - 0 < (1 : ℝ) / 2 at hvlt; linarith
  have htop_reg_hemi {u_pt : U} (hu_pt : top (U : Set P) u_pt ∈ C.hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : U => ρ' (top (U : Set P) q)) u_pt := by
    have hp' := (hmem_HP _).1 hu_pt
    cases hs : s
    · subst hs; have hvlt := C.g_vdist _ hp'.1; change (1 : ℝ) < 1 / 2 at hvlt; linarith
    · subst hs
      have hv0 : vdist U .top (top (U : Set P) u_pt) = 0 := sub_self 1
      have hsq : C.r ^ 2 ≠ 0 := pow_ne_zero 2 C.hr.ne'
      have hnorm : ‖e u_pt.val - C.c₀‖ ^ 2 = C.r ^ 2 := by
        have hu1 := hp'.2; rw [C.u_def, hv0] at hu1
        change (C.r ^ 2)⁻¹ * (‖e u_pt.val - C.c₀‖ ^ 2 + 0 ^ 2) = 1 at hu1; nlinarith [mul_inv_cancel₀ hsq]
      let v := e u_pt.val - C.c₀
      have hue_VE : e u_pt.val ∈ C.V_E := (C.g_top_VE rfl _ hp'.1).1
      have hu_src : u_pt.val ∈ e.source := C.g_src _ hp'.1
      let γU : ℝ → U := fun τ =>
        if h : e u_pt.val + τ • v ∈ C.V_E then ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ h⟩ else u_pt
      have h0_VE : e u_pt.val + (0 : ℝ) • v ∈ C.V_E := by simpa using hue_VE
      have hγU0 : γU 0 = u_pt := (dif_pos h0_VE).trans (Subtype.ext (by
        change e.symm (e u_pt.val + (0 : ℝ) • v) = u_pt.val; rw [zero_smul, add_zero, e.left_inv hu_src]))
      have hev_VE : ∀ᶠ τ in 𝓝 (0 : ℝ), e u_pt.val + τ • v ∈ C.V_E :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (C.hVE_open.mem_nhds (by simpa using hue_VE))
      have hγU_val_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ (fun τ => (γU τ).val) 0 :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := C.p₀)).contMDiffAt
          (e.open_target.mem_nhds (by simpa using C.v_sub hue_VE))).comp 0
          ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)).congr_of_eventuallyEq
          (hev_VE.mono fun τ hτ => by change (γU τ).val = e.symm (e u_pt.val + τ • v); rw [show γU τ = _ from dif_pos hτ])
      have hγU_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γU 0 :=
        contMDiffAt_to_opens (V := U) (IsInducing.subtypeVal.continuousAt_iff.2 hγU_val_sm.continuousAt) hγU_val_sm
      have htop_γ : ContinuousAt (fun τ : ℝ => top (U : Set P) (γU τ)) 0 :=
        ((top (U : Set P)).continuous.continuousAt).comp hγU_sm.continuousAt
      have hev_g := htop_γ.eventually (show ∀ᶠ y in 𝓝 (top (U : Set P) (γU 0)), ρ' y = g y from hγU0.symm ▸ hρ'_eq_g _ hu_pt)
      have hev_fn : ((fun q : U => ρ' (top (U : Set P) q)) ∘ γU) =ᶠ[𝓝 (0 : ℝ)] fun τ => N.c + (2 * τ + τ ^ 2) := by
        filter_upwards [hev_VE, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (top (U : Set P) (γU τ)) = _; rw [hgτ]; dsimp only [g, γU]; rw [C.u_def, dif_pos hτ]
        have hv_q : vdist U .top (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ hτ⟩) = 0 := sub_self 1
        have hvec : e (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ hτ⟩).val.1 - C.c₀ = (1 + τ) • v := by
          change e (e.symm (e u_pt.val + τ • v)) - C.c₀ = (1 + τ) • v
          rw [e.right_inv (C.v_sub hτ)]; dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hmul : (C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) = (1 + τ) ^ 2 := by
          rw [zero_pow two_ne_zero, add_zero, mul_comm ((1 + τ) ^ 2), ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
        change N.c + ((C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) - 1) = _; rw [hmul]; ring
      exact not_critical_of_curve (hρ'_sm.contMDiffAt.comp u_pt (top_smooth_map u_pt)) hγU0 hγU_sm
        (hd_quad.congr_of_eventuallyEq hev_fn) (by norm_num)
  have hamb_reg_hemi {x : W U} (hx : x ∈ C.hemiPocket) : ¬ Morse.IsCriticalPointAt nativeModel ρ' x := by
    have hp' := (hmem_HP x).1 hx
    by_cases hv0 : vdist U s x = 0
    · cases hs : s
      · subst hs; have hx_bot : bottom (U : Set P) x.val.1 = x := Subtype.ext (Prod.ext rfl (Subtype.ext hv0.symm))
        rw [← hx_bot] at hx ⊢
        intro hcrit; apply hbot_reg_hemi hx
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ fun q : P => bottom (U : Set P) q) x.val.1 = 0
        rw [mfderiv_comp (I := 𝓘(ℝ, Euclidean4)) (I' := nativeModel) (I'' := 𝓘(ℝ)) x.val.1
          (hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((bottom_smooth_map x.val.1).mdifferentiableAt (by simp)),
          show mfderiv nativeModel 𝓘(ℝ) ρ' (bottom (U : Set P) x.val.1) = 0 from hcrit, ContinuousLinearMap.zero_comp]
      · subst hs; have hlev1 : level U x = 1 := by change 1 - level U x = 0 at hv0; linarith
        let u_pt : U := ⟨x.val.1, (C.g_top_VE rfl x hp'.1).2⟩
        have hx_top : top (U : Set P) u_pt = x := Subtype.ext (Prod.ext rfl (Subtype.ext hlev1.symm))
        rw [← hx_top] at hx ⊢
        intro hcrit; apply htop_reg_hemi hx
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ fun q : U => top (U : Set P) q) u_pt = 0
        rw [mfderiv_comp (I := 𝓘(ℝ, Euclidean4)) (I' := nativeModel) (I'' := 𝓘(ℝ)) u_pt
          (hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((top_smooth_map u_pt).mdifferentiableAt (by simp)),
          show mfderiv nativeModel 𝓘(ℝ) ρ' (top (U : Set P) u_pt) = 0 from hcrit, ContinuousLinearMap.zero_comp]
    · have hv_pos : 0 < vdist U s x := lt_of_le_of_ne (vdist_nonneg s x) (Ne.symm hv0)
      have hv_lt : vdist U s x < 1 / 2 := C.g_vdist x hp'.1
      have ha₀ : level U x ∈ Ioo (0 : ℝ) 1 := by
        cases s
        · exact ⟨hv_pos, hv_lt.trans (by norm_num)⟩
        · change 0 < 1 - level U x at hv_pos; change 1 - level U x < 1 / 2 at hv_lt; exact ⟨by linarith, by linarith⟩
      let a₀ := level U x; let δ := min (a₀ / 2) ((1 - a₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith [ha₀.1]) (by linarith [ha₀.2])
      let hfun : ℝ → ℝ := fun τ => a₀ + δ * τ / (1 + τ ^ 2)
      have hh_in (τ : ℝ) : hfun τ ∈ Ioo (0 : ℝ) 1 := by
        have habs : |τ| ≤ (1 + τ ^ 2) / 2 := by nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
        have hd_pos : 0 < 1 + τ ^ 2 := by positivity
        have hdiv : |δ * τ / (1 + τ ^ 2)| ≤ δ / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; nlinarith
        rw [abs_le] at hdiv
        have h1 : δ ≤ a₀ / 2 := min_le_left _ _; have h2 : δ ≤ (1 - a₀) / 2 := min_le_right _ _
        exact ⟨by dsimp [hfun]; linarith, by dsimp [hfun]; linarith⟩
      have hh_sm : ContDiff ℝ ∞ hfun := contDiff_const.add ((contDiff_const.mul contDiff_id).div
        (contDiff_const.add (contDiff_id.pow 2)) fun τ => by positivity)
      let hI : ℝ → unitInterval := fun τ => ⟨hfun τ, (hh_in τ).1.le, (hh_in τ).2.le⟩
      have hhI_sm : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ hI :=
        contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hh_sm.continuous.subtype_mk fun τ => ⟨(hh_in τ).1.le, (hh_in τ).2.le⟩, hh_sm.contMDiff⟩
      let γW : ℝ → W U := fun τ => ⟨(x.val.1, hI τ), Or.inl (hh_in τ).2⟩
      have hγW0 : γW 0 = x := Subtype.ext (Prod.ext rfl (Subtype.ext (by change a₀ + δ * 0 / (1 + 0 ^ 2) = level U x; dsimp [a₀]; ring)))
      have hγW_sm : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γW 0 :=
        contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
          (((continuous_const.prodMk hhI_sm.continuous).subtype_mk fun τ => Or.inl (hh_in τ).2).continuousAt)
          (contMDiffAt_const.prodMk (hhI_sm 0))
      have hh_deriv : HasDerivAt hfun δ 0 := by
        have hd1 : HasDerivAt (fun τ : ℝ => δ * τ) δ 0 := by convert (hasDerivAt_id (0 : ℝ)).const_mul δ using 1; ring
        have hd2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) 0 0 := by convert ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1 using 1; ring
        convert (hd1.div hd2 (by norm_num)).const_add a₀ using 1; ring
      have hev_g : (ρ' ∘ γW) =ᶠ[𝓝 (0 : ℝ)] (g ∘ γW) :=
        hγW_sm.continuousAt.eventually (show ∀ᶠ y in 𝓝 (γW 0), ρ' y = g y from hγW0.symm ▸ hρ'_eq_g x hx)
      let σ : ℝ := H1.Handle.Side.casesOn s 1 (-1)
      have hσ_ne : σ ≠ 0 := by cases s <;> norm_num [σ]
      have hv_deriv : HasDerivAt (fun τ => vdist U s (γW τ)) (σ * δ) 0 := by
        cases s with
        | bottom => change HasDerivAt hfun (1 * δ) 0; convert hh_deriv using 1; ring
        | top => change HasDerivAt (fun τ => 1 - hfun τ) (-1 * δ) 0; convert hh_deriv.const_sub 1 using 1; ring
      have hg_eq : (g ∘ γW) = fun τ => N.c + ((C.r ^ 2)⁻¹ * (‖e x.val.1 - C.c₀‖ ^ 2 + (vdist U s (γW τ)) ^ 2) - 1) :=
        funext fun τ => by dsimp [g]; rw [C.u_def]; rfl
      have hd_g : HasDerivAt (g ∘ γW) ((C.r ^ 2)⁻¹ * (2 * vdist U s x * (σ * δ))) 0 := by
        rw [hg_eq]
        have hd_sq : HasDerivAt (fun τ => (vdist U s (γW τ)) ^ 2) (2 * vdist U s (γW 0) * (σ * δ)) 0 := by
          convert hv_deriv.pow 2 using 1; push_cast; ring
        rw [hγW0] at hd_sq
        convert (((hd_sq.const_add (‖e x.val.1 - C.c₀‖ ^ 2)).const_mul (C.r ^ 2)⁻¹).sub_const 1).const_add N.c using 1; ring
      exact not_critical_of_curve hρ'_sm.contMDiffAt hγW0 hγW_sm (hd_g.congr_of_eventuallyEq hev_g)
        (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 C.hr.ne'))
          (mul_ne_zero (mul_ne_zero two_ne_zero hv_pos.ne') (mul_ne_zero hσ_ne hδ.ne')))
  let neatNew : H1.NeatFrontier U (A \ C.openPocket) :=
    { ρ := ρ', c := N.c, smooth := hρ'_sm, eq := hnew_eq
      regular := fun x hx => (hlevel_iff x).1 hx |>.elim
        (fun hN0 hc => N.regular x hN0 ((H1I1.critical_congr nativeModel (Filter.eventually_of_mem
          (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int x h).ne' hN0) hρ'_off_CB4)).1 hc)) hamb_reg_hemi
      bottom_regular := fun p hp => (hlevel_iff _).1 hp |>.elim
        (fun hN0 hc => N.bottom_regular p hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4)
          (((bottom (U : Set P)).continuous.tendsto p).eventually
            (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int _ h).ne' hN0)
              hρ'_off_CB4))).1 hc)) hbot_reg_hemi
      top_regular := fun u_pt hu_pt => (hlevel_iff _).1 hu_pt |>.elim
        (fun hN0 hc => N.top_regular u_pt hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4)
          (((top (U : Set P)).continuous.tendsto u_pt).eventually
            (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int _ h).ne' hN0)
              hρ'_off_CB4))).1 hc)) htop_reg_hemi }
  have hcp_cb4 : C.closedPocket ⊆ C.closedBall4 := fun x hx => by
    have h := (hmem_CP x).1 hx; exact (hmem_CB4 x).2 ⟨h.1, h.2.trans (by norm_num)⟩
  refine ⟨⟨C.closedPocket, C.openPocket, C.hemiPocket, C.closed_isCompact, C.open_isOpen, C.hemi_isCompact,
    fun x hx => by have h := (hmem_OP x).1 hx; exact (hmem_CP x).2 ⟨h.1, h.2.le⟩,
    fun x hx => by have h := (hmem_HP x).1 hx; exact (hmem_CP x).2 ⟨h.1, h.2.le⟩,
    Set.ext fun x => ⟨fun ⟨hcp, hnop⟩ => by
      have hc := (hmem_CP x).1 hcp
      exact (hmem_HP x).2 ⟨hc.1, le_antisymm hc.2 (not_lt.1 fun hlt => hnop ((hmem_OP x).2 ⟨hc.1, hlt⟩))⟩,
      fun hhp => by
      have hh := (hmem_HP x).1 hhp
      exact ⟨(hmem_CP x).2 ⟨hh.1, hh.2.le⟩, fun hop => hh.2.not_lt ((hmem_OP x).1 hop).2⟩⟩,
    fun x hx => (C.hCB4_OG (hcp_cb4 hx)).1, fun x hx => (C.hCB4_OG (hcp_cb4 hx)).2,
    C.off_otherSide, C.embHomeo, C.emb_hemi_iff, C.emb_open_iff, C.emb_side_iff, neatNew,
    by rw [H1.neatLevelTarget_holds U _ neatNew, H1.neatLevelTarget_holds U A N]; exact Set.ext hlevel_iff,
    disjoint_left.2 fun x hxA hhm => hxA.2 (C.hCB4_OG (hcp_cb4 (by
      have hh := (hmem_HP x).1 hhm; exact (hmem_CP x).2 ⟨hh.1, hh.2.le⟩))).1⟩⟩

end PocketNeat
end Poincare4D.H2N

-- === BEGIN dev/probe/H2PPocketRetract_probe.lean ===

/-! Strong deformation retraction of `A` onto `A \ P.openPocket`, homotopy equivalence
`↥(A \ P.openPocket) ≃ₕ A`, and preservation of `Inv5` and `Inv1` under pocket carving. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section PocketRetract
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def hemiPocketHomeo {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    ( K : PocketInTail R A s lo hi) : Hemi4 ≃ₜ K.hemiPocket := by
  let : CompactSpace Ball4 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euclidean4) 1)
  let : CompactSpace Hemi4 := hemi4Homeo.symm.compactSpace
  let f : Hemi4 → W U := fun q => (K.embHomeo ⟨q.val, hemi4_sub_half5 q.property⟩).val
  have hf_cont : Continuous f := continuous_subtype_val.comp
    (K.embHomeo.continuous.comp ((continuous_subtype_val.comp continuous_id).subtype_mk _))
  have hf_inj : Injective f := fun q₁ q₂ h => Subtype.ext
    (congrArg (Subtype.val : Half5 → Euclidean4 × ℝ) (K.embHomeo.injective (Subtype.ext h)))
  have hf_range : range f = K.hemiPocket := Set.ext fun x =>
    ⟨by rintro ⟨q, rfl⟩; exact (K.emb_hemi_iff ⟨q.val, hemi4_sub_half5 q.property⟩).2 q.property,
     fun hx => by
       let q := K.embHomeo.symm ⟨x, K.hemi_sub_closed hx⟩
       have hqx : (K.embHomeo q).val = x := congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x, K.hemi_sub_closed hx⟩)
       have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hx)
       exact ⟨⟨q.val, hqH⟩, hqx⟩⟩
  exact (hf_cont.isClosedEmbedding hf_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hf_range)

theorem hemiPocket_contractible {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : ContractibleSpace K.hemiPocket := by
  let : ContractibleSpace Hemi4 := hemi4_contractible
  exact (hemiPocketHomeo K).symm.contractibleSpace

private def cpRetRaw {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) : W U :=
  (K.embHomeo ⟨(half5Ret (K.embHomeo.symm z)).val, hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property⟩).val

private theorem cpRet_mem {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) : cpRetRaw K z ∈ A \ K.openPocket := by
  let rq := half5Ret (K.embHomeo.symm z)
  let w := K.embHomeo ⟨rq.val, hemi4_sub_half5 rq.property⟩
  have hw_hemi : w.val ∈ K.hemiPocket := (K.emb_hemi_iff _).2 rq.property
  have hw_diff : w.val ∈ K.closedPocket \ K.openPocket := K.hemi_eq_diff.symm ▸ hw_hemi
  exact ⟨interior_subset (K.in_interior w.property), hw_diff.2⟩

private def cpRet {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(K.closedPocket, ↥(A \ K.openPocket)) where
  toFun z := ⟨cpRetRaw K z, cpRet_mem K z⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (K.embHomeo.continuous.comp
      ((continuous_subtype_val.comp (half5Ret.continuous.comp K.embHomeo.symm.continuous)).subtype_mk
        fun z => hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property))).subtype_mk (cpRet_mem K)

private theorem cpRet_fixes {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (z : K.closedPocket) (hz : z.val ∉ K.openPocket) :
    (cpRet K z).val = z.val := by
  have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨z.property, hz⟩
  let q := K.embHomeo.symm z
  have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
  have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
  change (K.embHomeo ⟨(half5Ret q).val, _⟩).val = z.val
  have heq : (⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ : Half5) = q :=
    Subtype.ext (half5Ret_fixes hqH)
  rw [heq]; exact hqz

def retAA' {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(A, ↥(A \ K.openPocket)) := by
  classical
  let A' := A \ K.openPocket
  let rfun : A → A' := fun x =>
    if hx : x.val ∈ K.closedPocket then cpRet K ⟨x.val, hx⟩
    else ⟨x.val, x.property, fun hop => hx (K.open_sub_closed hop)⟩
  let SA' : Set A := {x : A | x.val ∈ A'}
  let SCP : Set A := {x : A | x.val ∈ K.closedPocket}
  have hSA' : IsClosed SA' := (hA.inter K.open_isOpen.isClosed_compl).preimage continuous_subtype_val
  have hSCP : IsClosed SCP := K.closed_isCompact.isClosed.preimage continuous_subtype_val
  have hcover : ∀ x : A, x ∈ SA' ∪ SCP := fun x =>
    by_cases (fun h : x.val ∈ K.openPocket => Or.inr (K.open_sub_closed h))
      (fun h => Or.inl ⟨x.property, h⟩)
  have hrA' : Continuous (SA'.domRestrict rfun) := by
    have hc : Continuous (fun z : SA' => (⟨z.val.val, z.property⟩ : A')) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hc.congr fun z => Subtype.ext (by
      change z.val.val = (rfun z.val).val; dsimp only [rfun]
      by_cases hx : z.val.val ∈ K.closedPocket
      · rw [dite_eq_left hx]; exact (cpRet_fixes K ⟨z.val.val, hx⟩ z.property.2).symm
      · rw [dite_eq_right hx])
  have hrCP : Continuous (SCP.domRestrict rfun) := by
    have hc : Continuous (fun z : SCP => cpRet K ⟨z.val.val, z.property⟩) :=
      (cpRet K).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hc.congr fun z => by
      have hz : z.val.val ∈ K.closedPocket := z.property
      change cpRet K ⟨z.val.val, hz⟩ = rfun z.val; dsimp only [rfun]; rw [dite_eq_left hz]
  exact ⟨rfun, continuous_of_closed_cover hSA' hSCP hcover hrA' hrCP⟩

theorem retAA'_fixes {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) (hx : x.val ∈ A \ K.openPocket) :
    (retAA' hA K x).val = x.val := by
  classical
  change (if h : x.val ∈ K.closedPocket then cpRet K ⟨x.val, h⟩ else _).val = x.val
  by_cases h : x.val ∈ K.closedPocket
  · rw [dite_eq_left h]; exact cpRet_fixes K ⟨x.val, h⟩ hx.2
  · rw [dite_eq_right h]

theorem retAA'_leftInv {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : LeftInverse (retAA' hA K) (inc (A \ K.openPocket) A sdiff_subset) :=
  fun x => Subtype.ext (retAA'_fixes hA K _ x.property)

private def cpDef {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(unitInterval × K.closedPocket, A) where
  toFun p :=
    let w := K.embHomeo (half5Deform (p.1, K.embHomeo.symm p.2))
    ⟨w.val, interior_subset (K.in_interior w.property)⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (K.embHomeo.continuous.comp
      (half5Deform.continuous.comp (continuous_fst.prodMk
        (K.embHomeo.symm.continuous.comp continuous_snd))))).subtype_mk _

def defAA' {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : C(unitInterval × A, A) := by
  classical
  let A' := A \ K.openPocket
  let dfun : unitInterval × A → A := fun p =>
    if hx : p.2.val ∈ K.closedPocket then cpDef K (p.1, ⟨p.2.val, hx⟩) else p.2
  let SA' : Set (unitInterval × A) := {p | p.2.val ∈ A'}
  let SCP : Set (unitInterval × A) := {p | p.2.val ∈ K.closedPocket}
  have hSA' : IsClosed SA' := (hA.inter K.open_isOpen.isClosed_compl).preimage (continuous_subtype_val.comp continuous_snd)
  have hSCP : IsClosed SCP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp continuous_snd)
  have hcover : ∀ p : unitInterval × A, p ∈ SA' ∪ SCP := fun p =>
    by_cases (fun h : p.2.val ∈ K.openPocket => Or.inr (K.open_sub_closed h))
      (fun h => Or.inl ⟨p.2.property, h⟩)
  have hdA' : Continuous (SA'.domRestrict dfun) := by
    refine (continuous_snd.comp continuous_subtype_val).congr fun p => Subtype.ext ?_
    change p.val.2.val = (dfun p.val).val; dsimp only [dfun]
    by_cases hx : p.val.2.val ∈ K.closedPocket
    · rw [dite_eq_left hx]
      let z : K.closedPocket := ⟨p.val.2.val, hx⟩
      have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hx, p.property.2⟩
      let q := K.embHomeo.symm z
      have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
      change z.val = (K.embHomeo (half5Deform (p.val.1, q))).val
      rw [half5Deform_fixes p.val.1 hqH]; exact hqz.symm
    · rw [dite_eq_right hx]
  have hdCP : Continuous (SCP.domRestrict dfun) := by
    have hc : Continuous (fun p : SCP => cpDef K (p.val.1, ⟨p.val.2.val, p.property⟩)) :=
      (cpDef K).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    exact hc.congr fun p => by
      have hz : p.val.2.val ∈ K.closedPocket := p.property
      change cpDef K (p.val.1, ⟨p.val.2.val, hz⟩) = dfun p.val; dsimp only [dfun]; rw [dite_eq_left hz]
  exact ⟨dfun, continuous_of_closed_cover hSA' hSCP hcover hdA' hdCP⟩

theorem defAA'_zero {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) :
    defAA' hA K (0, x) = inc (A \ K.openPocket) A sdiff_subset (retAA' hA K x) := by
  classical
  apply Subtype.ext
  change (if hx : x.val ∈ K.closedPocket then cpDef K (0, ⟨x.val, hx⟩) else x).val =
    (if hx : x.val ∈ K.closedPocket then cpRet K ⟨x.val, hx⟩ else _).val
  by_cases hx : x.val ∈ K.closedPocket
  · rw [dite_eq_left hx, dite_eq_left hx]
    let q := K.embHomeo.symm ⟨x.val, hx⟩
    change (K.embHomeo (half5Deform (0, q))).val = (K.embHomeo ⟨(half5Ret q).val, _⟩).val
    exact congrArg (fun u : Half5 => (K.embHomeo u).val) (Subtype.ext (half5Deform_zero q))
  · rw [dite_eq_right hx, dite_eq_right hx]

theorem defAA'_one {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (x : A) : defAA' hA K (1, x) = x := by
  classical
  apply Subtype.ext
  change (if hx : x.val ∈ K.closedPocket then cpDef K (1, ⟨x.val, hx⟩) else x).val = x.val
  by_cases hx : x.val ∈ K.closedPocket
  · rw [dite_eq_left hx]
    change (K.embHomeo (half5Deform (1, K.embHomeo.symm ⟨x.val, hx⟩))).val = x.val
    rw [half5Deform_one]; exact congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x.val, hx⟩)
  · rw [dite_eq_right hx]

theorem defAA'_fixes {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (t : unitInterval) (x : A) (hx : x.val ∈ A \ K.openPocket) :
    defAA' hA K (t, x) = x := by
  classical
  apply Subtype.ext
  change (if h : x.val ∈ K.closedPocket then cpDef K (t, ⟨x.val, h⟩) else x).val = x.val
  by_cases h : x.val ∈ K.closedPocket
  · rw [dite_eq_left h]
    let z : K.closedPocket := ⟨x.val, h⟩
    have hzH : z.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨h, hx.2⟩
    let q := K.embHomeo.symm z
    have hqz : (K.embHomeo q).val = z.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply z)
    have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqz.symm ▸ hzH)
    change (K.embHomeo (half5Deform (t, q))).val = x.val
    rw [half5Deform_fixes t hqH]; exact hqz
  · rw [dite_eq_right h]

def pocketHomotopyEquiv {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) : ↥(A \ K.openPocket) ≃ₕ A where
  toFun := inc (A \ K.openPocket) A sdiff_subset
  invFun := retAA' hA K
  left_inv := (show (retAA' hA K).comp (inc (A \ K.openPocket) A sdiff_subset) = .id _ from
    ContinuousMap.ext (retAA'_leftInv hA K)) ▸ ContinuousMap.Homotopic.refl _
  right_inv := ⟨{ toFun := defAA' hA K, map_zero_left := defAA'_zero hA K, map_one_left := defAA'_one hA K }⟩

theorem pocket_inv5 {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h5 : H1.Inv5 A) : H1.Inv5 (A \ K.openPocket) := by
  intro x
  let A' := A \ K.openPocket
  have hxU : x.val ∈ frontier A ∪ K.hemiPocket := K.frontier_eq ▸ x.property
  have hsubA : frontier A ⊆ frontier A' := K.frontier_eq.symm ▸ subset_union_left
  have hsubH : K.hemiPocket ⊆ frontier A' := K.frontier_eq.symm ▸ subset_union_right
  rcases hxU with hxA | hxH
  · have hCl : IsClopen {z : frontier A' | z.val ∈ frontier A} :=
      ⟨isClosed_frontier.preimage continuous_subtype_val, by
        rw [show {z : frontier A' | z.val ∈ frontier A} = {z | z.val ∉ K.hemiPocket} from Set.ext fun z =>
          ⟨fun a b => disjoint_left.1 K.frontier_disjoint a b,
           fun hn => (show z.val ∈ frontier A ∪ K.hemiPocket by rw [← K.frontier_eq]; exact z.property).resolve_right hn⟩]
        exact K.hemi_isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
    have hbij := clopenSub_pi1_bijective hsubA hCl ⟨x.val, hxA⟩
    have := h5 ⟨x.val, hxA⟩
    have hsub : Subsingleton (FundamentalGroup (frontier A') (inc (frontier A) (frontier A') hsubA ⟨x.val, hxA⟩)) :=
      ⟨fun u v => by obtain ⟨a, rfl⟩ := hbij.2 u; obtain ⟨b, rfl⟩ := hbij.2 v; exact congrArg _ (Subsingleton.elim a b)⟩
    exact (show inc (frontier A) (frontier A') hsubA ⟨x.val, hxA⟩ = x from Subtype.ext rfl) ▸ hsub
  · have hCl : IsClopen {z : frontier A' | z.val ∈ K.hemiPocket} :=
      ⟨K.hemi_isCompact.isClosed.preimage continuous_subtype_val, by
        rw [show {z : frontier A' | z.val ∈ K.hemiPocket} = {z | z.val ∉ frontier A} from Set.ext fun z =>
          ⟨fun b a => disjoint_left.1 K.frontier_disjoint a b,
           fun hn => (show z.val ∈ frontier A ∪ K.hemiPocket by rw [← K.frontier_eq]; exact z.property).resolve_left hn⟩]
        exact isClosed_frontier.isOpen_compl.preimage continuous_subtype_val⟩
    have hbij := clopenSub_pi1_bijective hsubH hCl ⟨x.val, hxH⟩
    let : ContractibleSpace K.hemiPocket := hemiPocket_contractible K
    have hsub : Subsingleton (FundamentalGroup (frontier A') (inc K.hemiPocket (frontier A') hsubH ⟨x.val, hxH⟩)) :=
      ⟨fun u v => by obtain ⟨a, rfl⟩ := hbij.2 u; obtain ⟨b, rfl⟩ := hbij.2 v; exact congrArg _ (Subsingleton.elim a b)⟩
    exact (show inc K.hemiPocket (frontier A') hsubH ⟨x.val, hxH⟩ = x from Subtype.ext rfl) ▸ hsub

theorem pocket_inv1 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h1 : H1.Inv1 A) : H1.Inv1 (A \ K.openPocket) := by
  intro x hcomp
  let xA : A := inc (A \ K.openPocket) A sdiff_subset x
  let CA : Set A := connectedComponent xA
  have hret_sub : retAA' hA K '' CA ⊆ connectedComponent x := by
    have hconn : IsConnected (retAA' hA K '' CA) := isConnected_connectedComponent.image _ (retAA' hA K).continuous.continuousOn
    have hx_mem : x ∈ retAA' hA K '' CA := ⟨xA, mem_connectedComponent, retAA'_leftInv hA K x⟩
    exact hconn.isPreconnected.subset_connectedComponent hx_mem
  have hamb_closed : IsClosed ((Subtype.val : A → W U) '' CA) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hamb_sub : (Subtype.val : A → W U) '' CA ⊆
      ((Subtype.val : ↥(A \ K.openPocket) → W U) '' connectedComponent x) ∪ K.closedPocket := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hcp : y.val ∈ K.closedPocket
    · exact Or.inr hcp
    · have hy' : y.val ∈ A \ K.openPocket := ⟨y.property, fun hop => hcp (K.open_sub_closed hop)⟩
      exact Or.inl ⟨retAA' hA K y, hret_sub ⟨y, hy, rfl⟩, retAA'_fixes hA K y hy'⟩
  have hamb_comp : IsCompact ((Subtype.val : A → W U) '' CA) :=
    ((hcomp.image continuous_subtype_val).union K.closed_isCompact).of_isClosed_subset hamb_closed hamb_sub
  exact h1 xA (Topology.IsInducing.subtypeVal.isCompact_iff.2 hamb_comp)

end PocketRetract
end Poincare4D.H2N

-- === BEGIN dev/probe/H2PPocketEnds_probe.lean ===
/-! Path-detour lemma across the hemisphere boundary `K.hemiPocket` and preservation
of `Inv2` (end components) and `Inv3` (relative `π₁`) under pocket carving. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section PocketEnds
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
theorem detour_joined {R : OriginalRealization U} {A S : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (hPC : IsPathConnected (S ∩ K.hemiPocket))
    (x y : ↥(S \ K.openPocket))
    (hJ : Joined (inc (S \ K.openPocket) S sdiff_subset x) (inc (S \ K.openPocket) S sdiff_subset y)) :
    Joined x y := by
  classical
  let S' := S \ K.openPocket; obtain ⟨γ⟩ := hJ
  let Tset : Set unitInterval := {t : unitInterval | (γ t).val ∈ K.closedPocket}
  by_cases hT : Tset.Nonempty
  · have hT_comp : IsCompact Tset := isCompact_univ.of_isClosed_subset
      (K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp γ.continuous)) (subset_univ _)
    let Rset : Set ℝ := (Subtype.val : unitInterval → ℝ) '' Tset
    have hR_comp : IsCompact Rset := hT_comp.image continuous_subtype_val
    have hR_ne : Rset.Nonempty := hT.image _
    let a := sInf Rset; let b := sSup Rset
    have ha_mem : a ∈ Rset := hR_comp.sInf_mem hR_ne
    have hb_mem : b ∈ Rset := hR_comp.sSup_mem hR_ne
    obtain ⟨ta, hta_cp, hta_val⟩ := ha_mem; obtain ⟨tb, htb_cp, htb_val⟩ := hb_mem
    have hU_open : IsOpen {t : unitInterval | (γ t).val ∈ K.openPocket} :=
      K.open_isOpen.preimage (continuous_subtype_val.comp γ.continuous)
    have hta_nop : (γ ta).val ∉ K.openPocket := fun hop => by
      have h0 : (0 : ℝ) < a := lt_of_le_of_ne (by rw [← hta_val]; exact ta.property.1) fun h0eq => by
        have hta0 : ta = 0 := Subtype.ext (hta_val.trans h0eq.symm)
        rw [hta0] at hop; rw [show (γ 0).val = x.val from congrArg (Subtype.val : S → W U) γ.source] at hop
        exact x.property.2 hop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open ta hop
      let a' := max (0 : ℝ) (a - δ / 2)
      have ha'_lt : a' < a := max_lt h0 (by linarith)
      let ta' : unitInterval := ⟨a', le_max_left _ _, ha'_lt.le.trans (by rw [← hta_val]; exact ta.property.2)⟩
      have hdist : dist ta' ta < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, hta_val, abs_of_neg (sub_neg.2 ha'_lt)]
        have : a - δ / 2 ≤ a' := le_max_right _ _; linarith
      have hmem' : a' ∈ Rset := ⟨ta', K.open_sub_closed (hball hdist), rfl⟩
      exact not_le_of_gt ha'_lt (csInf_le hR_comp.bddBelow hmem')
    have htb_nop : (γ tb).val ∉ K.openPocket := fun hop => by
      have h1 : b < (1 : ℝ) := lt_of_le_of_ne (by rw [← htb_val]; exact tb.property.2) fun h1eq => by
        have htb1 : tb = 1 := Subtype.ext (htb_val.trans h1eq)
        rw [htb1] at hop; rw [show (γ 1).val = y.val from congrArg (Subtype.val : S → W U) γ.target] at hop
        exact y.property.2 hop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU_open tb hop
      let b' := min (1 : ℝ) (b + δ / 2)
      have hb'_gt : b < b' := lt_min h1 (by linarith)
      let tb' : unitInterval := ⟨b', (by rw [← htb_val]; exact tb.property.1 : 0 ≤ b).trans hb'_gt.le, min_le_left _ _⟩
      have hdist : dist tb' tb < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, htb_val, abs_of_pos (sub_pos.2 hb'_gt)]
        have : b' ≤ b + δ / 2 := min_le_right _ _; linarith
      have hmem' : b' ∈ Rset := ⟨tb', K.open_sub_closed (hball hdist), rfl⟩
      exact not_le_of_gt hb'_gt (le_csSup hR_comp.bddAbove hmem')
    have hza_hemi : (γ ta).val ∈ S ∩ K.hemiPocket := ⟨(γ ta).property, K.hemi_eq_diff ▸ ⟨hta_cp, hta_nop⟩⟩
    have hzb_hemi : (γ tb).val ∈ S ∩ K.hemiPocket := ⟨(γ tb).property, K.hemi_eq_diff ▸ ⟨htb_cp, htb_nop⟩⟩
    let za : S' := ⟨(γ ta).val, (γ ta).property, hta_nop⟩
    let zb : S' := ⟨(γ tb).val, (γ tb).property, htb_nop⟩
    have ha0_le : 0 ≤ a := by rw [← hta_val]; exact ta.property.1
    have ha1_le : a ≤ 1 := by rw [← hta_val]; exact ta.property.2
    have hb0_le : 0 ≤ b := by rw [← htb_val]; exact tb.property.1
    have hb1_le : b ≤ 1 := by rw [← htb_val]; exact tb.property.2
    have hJ1 : Joined x za := by
      let tpre : unitInterval → unitInterval := fun u => ⟨(u : ℝ) * a,
        mul_nonneg u.property.1 ha0_le, (mul_le_of_le_one_left ha0_le u.property.2).trans ha1_le⟩
      have htpre_cont : Continuous tpre := (continuous_subtype_val.mul continuous_const).subtype_mk fun u =>
        ⟨mul_nonneg u.property.1 ha0_le, (mul_le_of_le_one_left ha0_le u.property.2).trans ha1_le⟩
      have hmem_pre (u : unitInterval) : (γ (tpre u)).val ∈ S' := by
        refine ⟨(γ (tpre u)).property, fun hop => ?_⟩
        by_cases hu1 : (u : ℝ) = 1
        · have heq : tpre u = ta := Subtype.ext (by change (u : ℝ) * a = ta.val; rw [hu1, one_mul, hta_val])
          rw [heq] at hop; exact hta_nop hop
        · have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
          by_cases ha0 : a = 0
          · have heq : tpre u = ta := Subtype.ext (by change (u : ℝ) * a = ta.val; rw [hta_val, ha0, mul_zero])
            rw [heq] at hop; exact hta_nop hop
          · have ha_pos : 0 < a := lt_of_le_of_ne ha0_le (Ne.symm ha0)
            have hlt : (tpre u : ℝ) < a := mul_lt_of_lt_one_left ha_pos hu_lt
            exact not_le_of_gt hlt (csInf_le hR_comp.bddBelow ⟨tpre u, K.open_sub_closed hop, rfl⟩)
      exact ⟨{ toFun := fun u => ⟨(γ (tpre u)).val, hmem_pre u⟩
               continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp htpre_cont)).subtype_mk _
               source' := Subtype.ext (by
                 have h0 : tpre 0 = 0 := Subtype.ext (by change (0 : ℝ) * a = 0; ring)
                 change (γ (tpre 0)).val = x.val; rw [h0]; exact congrArg (Subtype.val : S → W U) γ.source)
               target' := Subtype.ext (by
                 have h1 : tpre 1 = ta := Subtype.ext (by change (1 : ℝ) * a = ta.val; rw [one_mul, hta_val])
                 change (γ (tpre 1)).val = (γ ta).val; rw [h1]) }⟩
    have hJ2 : Joined za zb := by
      obtain ⟨δ, hδ⟩ := hPC.joinedIn _ hza_hemi _ hzb_hemi
      exact ⟨{ toFun := fun u => ⟨δ u, (hδ u).1, (K.hemi_eq_diff.symm ▸ (hδ u).2).2⟩
               continuous_toFun := δ.continuous.subtype_mk _
               source' := Subtype.ext δ.source
               target' := Subtype.ext δ.target }⟩
    have hJ3 : Joined zb y := by
      let tsuf : unitInterval → unitInterval := fun u => ⟨(1 - (u : ℝ)) * b + (u : ℝ),
        add_nonneg (mul_nonneg (sub_nonneg.2 u.property.2) hb0_le) u.property.1,
        by nlinarith [u.property.1, u.property.2, hb1_le]⟩
      have htsuf_cont : Continuous tsuf :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val).subtype_mk fun u =>
          ⟨add_nonneg (mul_nonneg (sub_nonneg.2 u.property.2) hb0_le) u.property.1,
           by change (1 - (u : ℝ)) * b + (u : ℝ) ≤ 1; nlinarith [u.property.1, u.property.2, hb1_le]⟩
      have hmem_suf (u : unitInterval) : (γ (tsuf u)).val ∈ S' := by
        refine ⟨(γ (tsuf u)).property, fun hop => ?_⟩
        by_cases hu0 : (u : ℝ) = 0
        · have heq : tsuf u = tb := Subtype.ext (by change (1 - (u : ℝ)) * b + (u : ℝ) = tb.val; rw [hu0, htb_val]; ring)
          rw [heq] at hop; exact htb_nop hop
        · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
          by_cases hb1 : b = 1
          · have heq : tsuf u = tb := Subtype.ext (by change (1 - (u : ℝ)) * b + (u : ℝ) = tb.val; rw [htb_val, hb1]; ring)
            rw [heq] at hop; exact htb_nop hop
          · have hb_lt : b < 1 := lt_of_le_of_ne hb1_le hb1
            have hgt : b < (tsuf u : ℝ) := by change b < (1 - (u : ℝ)) * b + (u : ℝ); nlinarith
            exact not_le_of_gt hgt (le_csSup hR_comp.bddAbove ⟨tsuf u, K.open_sub_closed hop, rfl⟩)
      exact ⟨{ toFun := fun u => ⟨(γ (tsuf u)).val, hmem_suf u⟩
               continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp htsuf_cont)).subtype_mk _
               source' := Subtype.ext (by
                 have h0 : tsuf 0 = tb := Subtype.ext (by change (1 - (0 : ℝ)) * b + (0 : ℝ) = tb.val; rw [htb_val]; ring)
                 change (γ (tsuf 0)).val = (γ tb).val; rw [h0])
               target' := Subtype.ext (by
                 have h1 : tsuf 1 = 1 := Subtype.ext (by change (1 - (1 : ℝ)) * b + (1 : ℝ) = 1; ring)
                 change (γ (tsuf 1)).val = y.val; rw [h1]; exact congrArg (Subtype.val : S → W U) γ.target) }⟩
    exact (hJ1.trans hJ2).trans hJ3
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    have hmem (u : unitInterval) : (γ u).val ∈ S' :=
      ⟨(γ u).property, fun hop => Set.eq_empty_iff_forall_notMem.1 hT u (K.open_sub_closed hop)⟩
    exact ⟨{ toFun := fun u => ⟨(γ u).val, hmem u⟩
             continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
             source' := Subtype.ext (congrArg (Subtype.val : S → W U) γ.source)
             target' := Subtype.ext (congrArg (Subtype.val : S → W U) γ.target) }⟩

private theorem hemi_inter_side_pathConnected {R : OriginalRealization U} {A : Set (W U)}
    {s : H1.Handle.Side} {lo hi : ℕ} (K : PocketInTail R A s lo hi) :
    IsPathConnected ((A ∩ sideSet U s) ∩ K.hemiPocket) := by
  let : PathConnectedSpace EqSphere3 := eqSphere3_pathConnected
  let f : EqSphere3 → W U := fun y =>
    (K.embHomeo ⟨(y.val, 0), ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num,
      le_rfl⟩⟩).val
  have hf_cont : Continuous f := continuous_subtype_val.comp
    (K.embHomeo.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have himg : f '' univ = (A ∩ sideSet U s) ∩ K.hemiPocket := Set.ext fun x => by
    simp only [image_univ, mem_range, mem_inter_iff]
    constructor
    · rintro ⟨y, rfl⟩
      let q : Half5 := ⟨(y.val, 0), ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num, le_rfl⟩⟩
      have hH : (K.embHomeo q).val ∈ K.hemiPocket := (K.emb_hemi_iff q).2
        ⟨by change ‖y.val‖ ^ 2 + (0 : ℝ) ^ 2 = 1; rw [show ‖y.val‖ = 1 from y.property]; norm_num, le_rfl⟩
      exact ⟨⟨interior_subset (K.in_interior (K.embHomeo q).property), (K.emb_side_iff q).2 rfl⟩, hH⟩
    · rintro ⟨⟨_, hxS⟩, hxH⟩
      let q := K.embHomeo.symm ⟨x, K.hemi_sub_closed hxH⟩
      have hqx : (K.embHomeo q).val = x := congrArg Subtype.val (K.embHomeo.apply_symm_apply ⟨x, K.hemi_sub_closed hxH⟩)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hxH)
      have hq0 : q.val.2 = 0 := (K.emb_side_iff q).1 (hqx.symm ▸ hxS)
      have hnorm1 : ‖q.val.1‖ = 1 := by
        have hsq : ‖q.val.1‖ ^ 2 = 1 := by have := hqH.1; rw [hq0] at this; linarith
        nlinarith [norm_nonneg q.val.1]
      refine ⟨⟨q.val.1, hnorm1⟩, ?_⟩
      let q' : Half5 := ⟨(q.val.1, 0), ⟨by change ‖q.val.1‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1; rw [hnorm1]; norm_num, le_rfl⟩⟩
      change (K.embHomeo q').val = x
      rw [show q' = q from Subtype.ext (Prod.ext rfl hq0.symm)]; exact hqx
  rw [← himg]; exact isPathConnected_univ.image hf_cont

private def endSub_homeo {X : Type*} [TopologicalSpace X] (A V : Set X) :
    {w : A | w.val ∈ V} ≃ₜ ↥(A ∩ V) where
  toFun u := ⟨u.val.val, u.val.property, u.property⟩
  invFun v := ⟨⟨v.val, v.property.1⟩, v.property.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)

theorem pocket_inv2 {R : OriginalRealization U} {A : Set (W U)} {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h2 : H1.Inv2 A) : H1.Inv2 (A \ K.openPocket) := by
  let A' := A \ K.openPocket
  have hHA_eq : A ∩ K.hemiPocket = K.hemiPocket :=
    inter_eq_self_of_subset_right (K.hemi_sub_closed.trans (K.in_interior.trans interior_subset))
  let : ContractibleSpace K.hemiPocket := hemiPocket_contractible K
  have hPCA : IsPathConnected (A ∩ K.hemiPocket) := by
    rw [hHA_eq]; exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  let : ContractibleSpace Half5 := half5_contractible
  have hCP_pc : PathConnectedSpace K.closedPocket := K.embHomeo.surjective.pathConnectedSpace K.embHomeo.continuous
  have sameSide : H1.EndComponents (sideSet U s) A → H1.EndComponents (sideSet U s) A' := by
    rintro ⟨hsurj, hinj⟩; refine ⟨fun y => ?_, fun x₁ x₂ hJ => ?_⟩
    · obtain ⟨x₀, hx₀J⟩ := hsurj (inc A' A sdiff_subset y)
      by_cases hop : x₀.val.val ∈ K.openPocket
      · let e0 : Euclidean4 := toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0)
        have he0 : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [e0]
        let qeq : Half5 := ⟨(e0, 0), ⟨by change ‖e0‖ ^ 2 + 0 ^ 2 ≤ 1; linarith, le_rfl⟩⟩
        let z := (K.embHomeo qeq).val
        have hzH : z ∈ K.hemiPocket := (K.emb_hemi_iff qeq).2 ⟨by change ‖e0‖ ^ 2 + 0 ^ 2 = 1; linarith, le_rfl⟩
        have hzS : z ∈ sideSet U s := (K.emb_side_iff qeq).2 rfl
        let zA' : A' := ⟨z, interior_subset (K.in_interior (K.embHomeo qeq).property), (K.hemi_eq_diff.symm ▸ hzH).2⟩
        obtain ⟨γcp⟩ := PathConnectedSpace.joined (K.embHomeo qeq) ⟨x₀.val.val, K.open_sub_closed hop⟩
        have hJz : Joined (inc A' A sdiff_subset zA') x₀.val :=
          ⟨γcp.map ((inc K.closedPocket A (K.in_interior.trans interior_subset)).continuous)⟩
        exact ⟨⟨zA', hzS⟩, detour_joined K hPCA zA' y (hJz.trans hx₀J)⟩
      · let x₀' : A' := ⟨x₀.val.val, x₀.val.property, hop⟩
        exact ⟨⟨x₀', x₀.property⟩, detour_joined K hPCA x₀' y hx₀J⟩
    · obtain ⟨γ₀⟩ := hinj ⟨inc A' A sdiff_subset x₁.val, x₁.property⟩ ⟨inc A' A sdiff_subset x₂.val, x₂.property⟩
        (by obtain ⟨γ⟩ := hJ; exact ⟨γ.map (inc A' A sdiff_subset).continuous⟩)
      let e1 := endSub_homeo A (sideSet U s)
      have heq_set : (A ∩ sideSet U s) \ K.openPocket = A' ∩ sideSet U s :=
        Set.ext fun z => ⟨fun ⟨⟨ha, hs⟩, hn⟩ => ⟨⟨ha, hn⟩, hs⟩, fun ⟨⟨ha, hn⟩, hs⟩ => ⟨⟨ha, hs⟩, hn⟩⟩
      let u₁ : ↥((A ∩ sideSet U s) \ K.openPocket) := ⟨x₁.val.val, ⟨x₁.val.property.1, x₁.property⟩, x₁.val.property.2⟩
      let u₂ : ↥((A ∩ sideSet U s) \ K.openPocket) := ⟨x₂.val.val, ⟨x₂.val.property.1, x₂.property⟩, x₂.val.property.2⟩
      obtain ⟨δ⟩ := detour_joined K (hemi_inter_side_pathConnected K) u₁ u₂ ⟨γ₀.map e1.continuous⟩
      exact ⟨{ toFun := fun t => ⟨⟨(δ t).val, (δ t).property.1.1, (δ t).property.2⟩, (δ t).property.1.2⟩
               continuous_toFun := (((continuous_subtype_val.comp δ.continuous).subtype_mk _).subtype_mk _)
               source' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥((A ∩ sideSet U s) \ K.openPocket) → W U) δ.source))
               target' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥((A ∩ sideSet U s) \ K.openPocket) → W U) δ.target)) }⟩
  have oppSide : H1.EndComponents (sideSet U (otherSide s)) A → H1.EndComponents (sideSet U (otherSide s)) A' := by
    rintro ⟨hsurj, hinj⟩; refine ⟨fun y => ?_, fun x₁ x₂ hJ => ?_⟩
    · obtain ⟨x₀, hx₀J⟩ := hsurj (inc A' A sdiff_subset y)
      have hnop : x₀.val.val ∉ K.openPocket := fun hop =>
        disjoint_left.1 K.off_otherSide (K.open_sub_closed hop) x₀.property
      let x₀' : A' := ⟨x₀.val.val, x₀.val.property, hnop⟩
      exact ⟨⟨x₀', x₀.property⟩, detour_joined K hPCA x₀' y hx₀J⟩
    · obtain ⟨γ₀⟩ := hinj ⟨inc A' A sdiff_subset x₁.val, x₁.property⟩ ⟨inc A' A sdiff_subset x₂.val, x₂.property⟩
        (by obtain ⟨γ⟩ := hJ; exact ⟨γ.map (inc A' A sdiff_subset).continuous⟩)
      exact ⟨{ toFun := fun t => ⟨⟨(γ₀ t).val.val, (γ₀ t).val.property,
                 fun hop => disjoint_left.1 K.off_otherSide (K.open_sub_closed hop) (γ₀ t).property⟩, (γ₀ t).property⟩
               continuous_toFun := ((((continuous_subtype_val.comp continuous_subtype_val).comp γ₀.continuous).subtype_mk _).subtype_mk _)
               source' := Subtype.ext (Subtype.ext (congrArg (fun v => v.val.val) γ₀.source))
               target' := Subtype.ext (Subtype.ext (congrArg (fun v => v.val.val) γ₀.target)) }⟩
  cases s
  · exact ⟨sameSide h2.1, oppSide h2.2⟩
  · exact ⟨oppSide h2.1, sameSide h2.2⟩

private def negateIoo (ε : ℝ) : Ioo (-ε) ε ≃ₜ Ioo (-ε) ε where
  toFun t := ⟨-(t : ℝ), ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  invFun t := ⟨-(t : ℝ), ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  left_inv t := Subtype.ext (neg_neg _); right_inv t := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private def emptyCutBandLocal {X : Type} [TopologicalSpace X] (A : Set X) : B1X.CutBand A (∅ : Set X) where
  ε := 1; pos := one_pos; region := ∅; open_region := isOpen_empty
  chart := { toFun := fun x => x.1.property.elim, invFun := fun x => x.property.elim
             left_inv := fun x => x.1.property.elim, right_inv := fun x => x.property.elim
             continuous_toFun := continuous_iff_continuousAt.2 fun x => x.1.property.elim
             continuous_invFun := continuous_iff_continuousAt.2 fun x => x.property.elim }
  zero := fun x _ => x.property.elim; side := fun x => x.1.property.elim

theorem pocket_inv3 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A)
    (hF_comp : IsCompact (frontier A)) {s : H1.Handle.Side} {lo hi : ℕ}
    (K : PocketInTail R A s lo hi) (h2 : H1.Inv2 A) (h5 : H1.Inv5 A) : H1.Inv3 (A \ K.openPocket) := by
  let A' := A \ K.openPocket
  have hA'_closed : IsClosed A' := hA.inter K.open_isOpen.isClosed_compl
  have hEq := H1.neatLevelTarget_holds U A' K.neatNew
  obtain ⟨ε, hε, G, hG, _, eG, hzG, hlG⟩ :=
    B1X.neat_level_open_product K.neatNew (hEq ▸ K.frontier_eq ▸ (hF_comp.union K.hemi_isCompact)) isOpen_univ (subset_univ _)
  let tG := (Homeomorph.setCongr hEq).prodCongr (negateIoo ε)
  let B : B1X.CutBand A' (frontier A') :=
    { ε := ε, pos := hε, region := G, open_region := hG, chart := tG.trans eG
      zero := fun x h0 => by
        change (eG ((Homeomorph.setCongr hEq) x, negateIoo ε ⟨0, h0⟩)).val = x.val
        rw [show negateIoo ε ⟨0, h0⟩ = ⟨0, h0⟩ from Subtype.ext neg_zero]; exact hzG _ h0
      side := fun p => by
        change (eG (tG p)).val ∈ A' ↔ (p.2 : ℝ) ≤ 0; rw [K.neatNew.eq]
        change K.neatNew.c ≤ K.neatNew.ρ (eG (tG p)).val ↔ (p.2 : ℝ) ≤ 0; rw [hlG]
        change K.neatNew.c ≤ K.neatNew.c + (-(p.2 : ℝ)) ↔ (p.2 : ℝ) ≤ 0
        exact ⟨fun h => by linarith, fun h => by linarith⟩ }
  let : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (W U) :=
    (CappedBoundary.cappedOpen U).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let : SimplyConnectedSpace (W U) := R.simply_connected
  have hA'_sc : ∀ z : A', Subsingleton (FundamentalGroup A' z) :=
    B1X.subsingleton_shell_of_bands hA'_closed (fun _ hx => Or.inl hx) B (emptyCutBandLocal A')
      (by simp [emptyCutBandLocal]) (pocket_inv5 K h5) (fun x => x.property.elim) (fun _ => inferInstance)
  have hthin := B1X.thin_paths_of_based_groups hA'_sc
  have h2' := pocket_inv2 K h2
  have relOf (V : Set (W U)) (hEC : H1.EndComponents V A') :
      RelativePi1Zero (A' ∩ V) A' inter_subset_left := fun x y γ => by
    obtain ⟨δ₀⟩ := hEC.2 ⟨inc _ A' inter_subset_left x, x.property.2⟩
      ⟨inc _ A' inter_subset_left y, y.property.2⟩ ⟨γ⟩
    let δ : Path x y :=
      { toFun := fun t => ⟨(δ₀ t).val.val, (δ₀ t).val.property, (δ₀ t).property⟩
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).comp δ₀.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun u => u.val.val) δ₀.source)
        target' := Subtype.ext (congrArg (fun u => u.val.val) δ₀.target) }
    exact ⟨δ, Quotient.exact ((hthin _ _).elim (Path.Homotopic.Quotient.mk γ)
      (Path.Homotopic.Quotient.mk (δ.map (inc _ A' inter_subset_left).continuous)))⟩
  exact ⟨relOf _ h2'.1, relOf _ h2'.2⟩

end PocketEnds
end Poincare4D.H2N

-- === BEGIN dev/probe/H2PPocketHomology_probe.lean ===

/-! Preservation of `Inv4` (vanishing of alternating relative `H_2`) under carving a
boundary half-5-ball pocket on the opposite physical end. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section PocketHomology
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem bottomFace_eq_level : range (bottom (U : Set P)) = {x : W U | level U x = 0} :=
  Set.ext fun x => ⟨by rintro ⟨p, rfl⟩; rfl,
    fun hx => ⟨x.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩⟩

private theorem topFace_eq_level : range (top (U : Set P)) = {x : W U | level U x = 1} :=
  Set.ext fun x => ⟨by rintro ⟨u, rfl⟩; rfl, fun hx =>
    ⟨⟨x.val.1, x.property.resolve_left fun h => not_lt_of_ge hx.ge h⟩,
     Subtype.ext (Prod.ext rfl (Subtype.ext hx.symm))⟩⟩

private theorem minusEnd_closed (b : Bool) :
    IsClosed (if b then range (top (U : Set P)) else range (bottom (U : Set P))) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bottomFace_eq_level]
    exact isClosed_eq level_smooth.continuous continuous_const
  · simp only [↓reduceIte, topFace_eq_level]
    exact isClosed_eq level_smooth.continuous continuous_const

theorem pocket_inv4 {R : OriginalRealization U} {A : Set (W U)} (hA : IsClosed A)
    {n lo hi : ℕ} {s : H1.Handle.Side}
    (hs : s = if n % 2 = 1 then .bottom else .top)
    (K : PocketInTail R A s lo hi) (h4 : H1.Inv4 n A) : H1.Inv4 n (A \ K.openPocket) := by
  classical
  let A' := A \ K.openPocket
  let V : Set (W U) := if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))
  have hV_closed : IsClosed V := by
    by_cases hp : n % 2 = 1
    · simpa [V, hp] using minusEnd_closed true
    · simpa [V, hp] using minusEnd_closed false
  have hV_side : V = sideSet U (otherSide s) := by
    by_cases hp : n % 2 = 1 <;> simp [hs, V, otherSide, hp] <;> rfl
  have hCP_off_V : Disjoint K.closedPocket V := hV_side ▸ K.off_otherSide
  let FA : Set (W U) := frontier A ∪ (A ∩ V)
  have hFA_closed : IsClosed FA := isClosed_frontier.union (hA.inter hV_closed)
  have hFA_disj_CP : Disjoint FA K.closedPocket := disjoint_union_left.2
    ⟨disjoint_left.2 fun x hxF hxC => hxF.2 (K.in_interior hxC),
     disjoint_left.2 fun x hxAV hxC => disjoint_left.1 hCP_off_V hxC hxAV.2⟩
  have hFA'_eq : frontier A' ∪ (A' ∩ V) = FA ∪ K.hemiPocket := by
    have hAV_eq : A' ∩ V = A ∩ V := Set.ext fun x =>
      ⟨fun ⟨⟨ha, _⟩, hv⟩ => ⟨ha, hv⟩,
       fun ⟨ha, hv⟩ => ⟨⟨ha, fun hop => disjoint_left.1 hCP_off_V (K.open_sub_closed hop) hv⟩, hv⟩⟩
    rw [K.frontier_eq, hAV_eq, union_right_comm]
  let FA_sub : Set A := {x : A | x.val ∈ FA}
  let FB_sub : Set A := {x : A | x.val ∈ FA ∪ K.closedPocket}
  let FA'_sub : Set A' := {x : A' | x.val ∈ frontier A' ∪ (A' ∩ V)}
  let j : C(A', A) := inc A' A sdiff_subset
  have hj : MapsTo j FA'_sub FB_sub := fun x hx => by
    change x.val ∈ FA ∪ K.closedPocket
    exact (show x.val ∈ FA ∪ K.hemiPocket by rw [← hFA'_eq]; exact hx).elim Or.inl fun hh => Or.inr (K.hemi_sub_closed hh)
  -- Step 1: Homotopy equivalence `FA'_sub ≃ₕ FB_sub` (disjoint union of `FA` and `K.hemiPocket` / `K.closedPocket`)
  let S_FA : Set FB_sub := {y | y.val.val ∈ FA}
  let S_CP : Set FB_sub := {y | y.val.val ∈ K.closedPocket}
  have hS_FA : IsClosed S_FA := hFA_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hS_CP : IsClosed S_CP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hS_cov : ∀ y : FB_sub, y ∈ S_FA ∪ S_CP := fun y => y.property
  let cpToFA' (z : K.closedPocket) : W U :=
    (K.embHomeo ⟨(half5Ret (K.embHomeo.symm z)).val, hemi4_sub_half5 (half5Ret (K.embHomeo.symm z)).property⟩).val
  have hcpToFA'_mem (z : K.closedPocket) :
      ∃ ha' : cpToFA' z ∈ A', cpToFA' z ∈ frontier A' ∪ (A' ∩ V) := by
    let rq := half5Ret (K.embHomeo.symm z)
    let w := K.embHomeo ⟨rq.val, hemi4_sub_half5 rq.property⟩
    have hwH : w.val ∈ K.hemiPocket := (K.emb_hemi_iff _).2 rq.property
    have hwD : w.val ∈ K.closedPocket \ K.openPocket := K.hemi_eq_diff.symm ▸ hwH
    exact ⟨⟨interior_subset (K.in_interior w.property), hwD.2⟩, by rw [hFA'_eq]; exact Or.inr hwH⟩
  let rfun : FB_sub → FA'_sub := fun y =>
    if hy : y.val.val ∈ K.closedPocket then
      ⟨⟨cpToFA' ⟨y.val.val, hy⟩, (hcpToFA'_mem ⟨y.val.val, hy⟩).1⟩, (hcpToFA'_mem ⟨y.val.val, hy⟩).2⟩
    else
      have hyFA : y.val.val ∈ FA := y.property.resolve_right hy
      ⟨⟨y.val.val, y.val.property, fun hop => hy (K.open_sub_closed hop)⟩,
        by change y.val.val ∈ frontier A' ∪ (A' ∩ V); rw [hFA'_eq]; exact Or.inl hyFA⟩
  have hr_FA : Continuous (S_FA.domRestrict rfun) := by
    have hc : Continuous (fun z : S_FA =>
        (⟨⟨z.val.val.val, z.val.val.property, fun hop => disjoint_left.1 hFA_disj_CP z.property (K.open_sub_closed hop)⟩,
          by change z.val.val.val ∈ frontier A' ∪ (A' ∩ V); rw [hFA'_eq]; exact Or.inl z.property⟩ : FA'_sub)) :=
      (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _)
    exact hc.congr fun z => Subtype.ext (Subtype.ext (by
      have hnc : z.val.val.val ∉ K.closedPocket := disjoint_left.1 hFA_disj_CP z.property
      change z.val.val.val = (rfun z.val).val.val; dsimp only [rfun]; rw [dite_eq_right hnc]))
  have hr_CP : Continuous (S_CP.domRestrict rfun) := by
    have hc : Continuous (fun z : S_CP => cpToFA' ⟨z.val.val.val, z.property⟩) :=
      continuous_subtype_val.comp (K.embHomeo.continuous.comp
        ((continuous_subtype_val.comp (half5Ret.continuous.comp
          (K.embHomeo.symm.continuous.comp ((continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun z => z.property)))).subtype_mk
          fun z => hemi4_sub_half5 _))
    have hc' : Continuous (fun z : S_CP =>
        (⟨⟨cpToFA' ⟨z.val.val.val, z.property⟩, (hcpToFA'_mem _).1⟩, (hcpToFA'_mem _).2⟩ : FA'_sub)) :=
      (hc.subtype_mk _).subtype_mk _
    exact hc'.congr fun z => Subtype.ext (Subtype.ext (by
      have hcp : z.val.val.val ∈ K.closedPocket := z.property
      change cpToFA' ⟨z.val.val.val, hcp⟩ = (rfun z.val).val.val; dsimp only [rfun]; rw [dite_eq_left hcp]))
  let r_sub : C(FB_sub, FA'_sub) := ⟨rfun, continuous_of_closed_cover hS_FA hS_CP hS_cov hr_FA hr_CP⟩
  have hr_left (x : FA'_sub) : r_sub (singularPairRestriction j hj x) = x := by
    apply Subtype.ext; apply Subtype.ext
    change (rfun (singularPairRestriction j hj x)).val.val = x.val.val; dsimp only [rfun]
    by_cases hx : x.val.val ∈ K.closedPocket
    · rw [dite_eq_left hx]
      have hxH : x.val.val ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hx, x.val.property.2⟩
      let q := K.embHomeo.symm ⟨x.val.val, hx⟩
      have hqx : (K.embHomeo q).val = x.val.val := congrArg Subtype.val (K.embHomeo.apply_symm_apply _)
      have hqH : q.val ∈ Hemi4 := (K.emb_hemi_iff q).1 (hqx.symm ▸ hxH)
      change (K.embHomeo ⟨(half5Ret q).val, _⟩).val = x.val.val
      have heq : (⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ : Half5) = q :=
        Subtype.ext (half5Ret_fixes hqH)
      rw [heq]; exact hqx
    · rw [dite_eq_right hx]
  let T_FA : Set (unitInterval × FB_sub) := {p | p.2.val.val ∈ FA}
  let T_CP : Set (unitInterval × FB_sub) := {p | p.2.val.val ∈ K.closedPocket}
  have hT_FA : IsClosed T_FA := hFA_closed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hT_CP : IsClosed T_CP := K.closed_isCompact.isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  let cpDefVal (t : unitInterval) (z : K.closedPocket) : W U :=
    (K.embHomeo (half5Deform (t, K.embHomeo.symm z))).val
  have hcpDef_mem (t : unitInterval) (z : K.closedPocket) :
      ∃ ha : cpDefVal t z ∈ A, cpDefVal t z ∈ FA ∪ K.closedPocket := by
    let w := K.embHomeo (half5Deform (t, K.embHomeo.symm z))
    exact ⟨interior_subset (K.in_interior w.property), Or.inr w.property⟩
  let dfun : unitInterval × FB_sub → FB_sub := fun p =>
    if hy : p.2.val.val ∈ K.closedPocket then
      ⟨⟨cpDefVal p.1 ⟨p.2.val.val, hy⟩, (hcpDef_mem p.1 ⟨p.2.val.val, hy⟩).1⟩,
       (hcpDef_mem p.1 ⟨p.2.val.val, hy⟩).2⟩
    else p.2
  have hd_FA : Continuous (T_FA.domRestrict dfun) :=
    (continuous_snd.comp continuous_subtype_val).congr fun p => Subtype.ext (Subtype.ext (by
      have hnc : p.val.2.val.val ∉ K.closedPocket := disjoint_left.1 hFA_disj_CP p.property
      change p.val.2.val.val = (dfun p.val).val.val; dsimp only [dfun]; rw [dite_eq_right hnc]))
  have hd_CP : Continuous (T_CP.domRestrict dfun) := by
    have hc : Continuous (fun p : T_CP => cpDefVal p.val.1 ⟨p.val.2.val.val, p.property⟩) :=
      continuous_subtype_val.comp (K.embHomeo.continuous.comp
        (half5Deform.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (K.embHomeo.symm.continuous.comp ((continuous_subtype_val.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk fun p => p.property)))))
    have hc' : Continuous (fun p : T_CP =>
        (⟨⟨cpDefVal p.val.1 ⟨p.val.2.val.val, p.property⟩, (hcpDef_mem _ _).1⟩, (hcpDef_mem _ _).2⟩ : FB_sub)) :=
      (hc.subtype_mk _).subtype_mk _
    exact hc'.congr fun p => Subtype.ext (Subtype.ext (by
      have hcp : p.val.2.val.val ∈ K.closedPocket := p.property
      change cpDefVal p.val.1 ⟨p.val.2.val.val, hcp⟩ = (dfun p.val).val.val; dsimp only [dfun]; rw [dite_eq_left hcp]))
  let d_sub : C(unitInterval × FB_sub, FB_sub) :=
    ⟨dfun, continuous_of_closed_cover hT_FA hT_CP (fun p => p.2.property) hd_FA hd_CP⟩
  let e_sub : FA'_sub ≃ₕ FB_sub :=
    { toFun := singularPairRestriction j hj
      invFun := r_sub
      left_inv := (show r_sub.comp (singularPairRestriction j hj) = .id _ from
        ContinuousMap.ext hr_left) ▸ ContinuousMap.Homotopic.refl _
      right_inv := ⟨{
        toFun := d_sub
        map_zero_left := fun y => Subtype.ext (Subtype.ext (by
          change (dfun (0, y)).val.val = (rfun y).val.val; dsimp only [dfun, rfun]
          by_cases hy : y.val.val ∈ K.closedPocket
          · rw [dite_eq_left hy, dite_eq_left hy]
            let q := K.embHomeo.symm ⟨y.val.val, hy⟩
            exact congrArg (fun u : Half5 => (K.embHomeo u).val)
              (show (half5Deform (0, q) : Half5) = ⟨(half5Ret q).val, hemi4_sub_half5 (half5Ret q).property⟩ from
                Subtype.ext (half5Deform_zero q))
          · rw [dite_eq_right hy, dite_eq_right hy]))
        map_one_left := fun y => Subtype.ext (Subtype.ext (by
          change (dfun (1, y)).val.val = y.val.val; dsimp only [dfun]
          by_cases hy : y.val.val ∈ K.closedPocket
          · rw [dite_eq_left hy]
            change (K.embHomeo (half5Deform (1, K.embHomeo.symm ⟨y.val.val, hy⟩))).val = y.val.val
            rw [half5Deform_one]; exact congrArg Subtype.val (K.embHomeo.apply_symm_apply _)
          · rw [dite_eq_right hy])) }⟩ }
  have hrel_bij : Bijective (integralRelativeHomologyMap 2 j hj) :=
    integralRelativeHomologyMap_bijective_of_absolute_and_subspace j hj
      (fun k => (integralSingularHomologyHomotopyEquiv k (pocketHomotopyEquiv hA K)).bijective)
      (fun k => (integralSingularHomologyHomotopyEquiv k e_sub).bijective) 2
  -- Step 2: Open excision on `FB_sub = S_FA ⊔ S_CP` proves `Surjective (H_1(FA_sub) → H_1(FB_sub))`
  have hS_FA_open : IsOpen S_FA := by
    rw [show S_FA = S_CPᶜ from Set.ext fun y =>
      ⟨fun a b => disjoint_left.1 hFA_disj_CP a b, fun hn => y.property.resolve_right hn⟩]
    exact hS_CP.isOpen_compl
  have hS_CP_open : IsOpen S_CP := by
    rw [show S_CP = S_FAᶜ from Set.ext fun y =>
      ⟨fun b a => disjoint_left.1 hFA_disj_CP a b, fun hn => y.property.resolve_left hn⟩]
    exact hS_FA.isOpen_compl
  have hexc := integralRelativeOpenExcisionIso 1 S_FA S_CP hS_FA_open hS_CP_open (eq_univ_of_forall hS_cov)
  let eCP : K.closedPocket ≃ₜ S_CP :=
    { toFun := fun z => ⟨⟨⟨z.val, interior_subset (K.in_interior z.property)⟩, Or.inr z.property⟩, z.property⟩
      invFun := fun y => ⟨y.val.val.val, y.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  let : ContractibleSpace Half5 := half5_contractible
  let : ContractibleSpace K.closedPocket := K.embHomeo.symm.contractibleSpace
  let : ContractibleSpace S_CP := eCP.symm.contractibleSpace
  let : Subsingleton (integralSingularHomology 1 S_CP) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) S_CP
  have hinter_emp : subspaceIntersection S_FA S_CP = (∅ : Set S_CP) :=
    Set.ext fun y => ⟨fun ha => disjoint_left.1 hFA_disj_CP ha y.property, False.elim⟩
  let : Subsingleton (integralRelativeHomology 1 (subspaceIntersection S_FA S_CP)) := by
    rw [hinter_emp]
    exact (integralAbsoluteToRelativeEmptyEquiv 1 S_CP).symm.injective.subsingleton
  have hrel_SFA : Subsingleton (integralRelativeHomology 1 S_FA) :=
    hexc.toLinearEquiv.symm.injective.subsingleton
  have hinc_SFA_surj : Surjective (integralSingularHomologyMap 1 (singularSubspaceInclusion S_FA)) := fun z => by
    have hex := LinearMap.exact_iff.mp (integralRelative_exact_absolute 1 S_FA)
    have hmem : z ∈ LinearMap.range (integralSingularHomologyMap 1 (singularSubspaceInclusion S_FA)) := by
      rw [← hex]; exact LinearMap.mem_ker.mpr (hrel_SFA.elim _ 0)
    exact LinearMap.mem_range.mp hmem
  let eFA : FA_sub ≃ₜ S_FA :=
    { toFun := fun x => ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
      invFun := fun y => ⟨y.val.val, y.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hid : MapsTo (ContinuousMap.id A) FA_sub FB_sub := fun _ hx => Or.inl hx
  have hpair_eq : singularPairRestriction (ContinuousMap.id A) hid =
      (singularSubspaceInclusion S_FA).comp ⟨eFA, eFA.continuous⟩ := rfl
  have hH1_surj : Surjective (integralSingularHomologyMap 1 (singularPairRestriction (ContinuousMap.id A) hid)) := by
    rw [hpair_eq, integralSingularHomologyMap_comp]
    exact hinc_SFA_surj.comp (integralSingularHomologyHomotopyEquiv 1 eFA.toHomotopyEquiv).surjective
  -- Step 3: Exact sequence chase on `(A, FA_sub) → (A, FB_sub)` kills `H_2(A, FB_sub)`
  let : Subsingleton (integralRelativeHomology 2 FB_sub) := by
    have hall0 (x : integralRelativeHomology 2 FB_sub) : x = 0 := by
      let y := integralRelativeConnecting 1 FB_sub x
      have hex_sub_FB := LinearMap.exact_iff.mp (integralRelative_exact_subspace 1 FB_sub)
      have hy_im : integralSingularHomologyMap 1 (singularSubspaceInclusion FB_sub) y = 0 :=
        LinearMap.mem_ker.mp (hex_sub_FB.symm ▸ LinearMap.mem_range.mpr ⟨x, rfl⟩)
      obtain ⟨y₀, hy₀⟩ := hH1_surj y
      have hcomp_inc : (singularSubspaceInclusion FB_sub).comp (singularPairRestriction (ContinuousMap.id A) hid) =
          singularSubspaceInclusion FA_sub := rfl
      have hy₀_ker : integralSingularHomologyMap 1 (singularSubspaceInclusion FA_sub) y₀ = 0 := by
        rw [← hcomp_inc, integralSingularHomologyMap_comp, LinearMap.comp_apply, hy₀, hy_im]
      have hex_sub_FA := LinearMap.exact_iff.mp (integralRelative_exact_subspace 1 FA_sub)
      obtain ⟨z₀, hz₀⟩ := LinearMap.mem_range.mp (hex_sub_FA ▸ LinearMap.mem_ker.mpr hy₀_ker)
      have hz₀0 : z₀ = 0 := h4.elim z₀ 0
      have hy0 : y = 0 := by rw [← hy₀, ← hz₀, hz₀0, map_zero, map_zero]
      have hex_rel_FB := LinearMap.exact_iff.mp (integralRelative_exact_relative 1 FB_sub)
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hex_rel_FB ▸ LinearMap.mem_ker.mpr hy0)
      have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural 2 (ContinuousMap.id A) hid) w
      simp only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply] at hnat
      have hwFA0 : integralAbsoluteToRelative 2 FA_sub w = 0 := h4.elim _ 0
      rw [← hw, hnat, hwFA0, map_zero]
    exact ⟨fun a b => (hall0 a).trans (hall0 b).symm⟩
  exact hrel_bij.1.subsingleton

end PocketHomology
end Poincare4D.H2N

-- === BEGIN dev/probe/H2PRefuteB1R2_probe.lean ===

/-! Compiled refutation of `yplus_pi1Data_on_jointR2`, `qplus_pi1Data_on_jointR2`,
and `b1_on_jointR2` on `jointLayoutR2 O B X` at index `0`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section RefuteB1
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def pocketSide (n : ℕ) : H1.Handle.Side :=
  if n % 2 = 1 then .bottom else .top

private theorem interior_sdiff_pocket {R : OriginalRealization U} {A : Set (W U)}
    {s : H1.Handle.Side} {lo hi : ℕ} (K : PocketInTail R A s lo hi) :
    interior (A \ K.openPocket) = interior A \ K.closedPocket := by
  ext x; constructor
  · intro hx
    refine ⟨interior_mono sdiff_subset hx, fun hcp => ?_⟩
    have hhm : x ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hcp, (interior_subset hx).2⟩
    exact (show x ∈ frontier (A \ K.openPocket) from K.frontier_eq.symm ▸ Or.inr hhm).2 hx
  · intro ⟨hInt, hncp⟩
    exact interior_maximal (s := interior A ∩ K.closedPocketᶜ)
      (fun y hy => ⟨interior_subset hy.1, fun hop => hy.2 (K.open_sub_closed hop)⟩)
      (isOpen_interior.inter K.closed_isCompact.isClosed.isOpen_compl) ⟨hInt, hncp⟩

private theorem prov_step_lt {R : OriginalRealization U} {T : ℕ → Set (W U)}
    (B : H1.BandProvenance R T) (k : ℕ) : B.lo k < B.lo (k + 1) ∧ B.hi k < B.hi (k + 1) :=
  ⟨(B.lo_lt k).trans ((B.lt_hi k).trans (B.hi_lt k)),
   (B.hi_lt k).trans ((B.lo_lt (k + 1)).trans (B.lt_hi (k + 1)))⟩

private theorem resident_in_widened_band (O0 : AnchoredOutput seed) {n : ℕ} (hn : 0 < n) :
    let R := H1.Handle.H1F.anchoredOriginalRealization seed
    (interior (O0.ends.raw.tail (3 * n)) ∩
      H1.band R (O0.provenance.lo (3 * n)) (O0.provenance.hi (3 * n + 2)) ∩
      sideSet U (pocketSide n)).Nonempty := by
  let R := H1.Handle.H1F.anchoredOriginalRealization seed
  have hpos1 : 0 < 3 * n + 1 := by omega
  obtain ⟨z₀, hz₀_fr, hz₀_side⟩ := positive_frontier_meets_side O0 (pocketSide n) hpos1
  have hz₀_mem : z₀ ∈ O0.ends.raw.tail (3 * n + 1) := (O0.ends.raw.closed _).frontier_subset hz₀_fr
  have hz₀_int : z₀ ∈ interior (O0.ends.raw.tail (3 * n)) := O0.ends.raw.nested (3 * n) hz₀_mem
  have habove : R.inputs.level (O0.provenance.lo (3 * n)) < R.function z₀ :=
    (H1.level_strictMono R (prov_step_lt O0.provenance (3 * n)).1).trans (O0.provenance.above hpos1 hz₀_mem)
  have hz₀_cl : z₀ ∈ closure (O0.ends.raw.tail (3 * n + 1))ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz₀_fr; exact hz₀_fr.2
  have hbelow : R.function z₀ < R.inputs.level (O0.provenance.hi (3 * n + 2)) :=
    ((H1.mem_exhaustion R _ z₀).1 (O0.provenance.closure_compl_subset hpos1 hz₀_cl)).trans_lt
      (H1.level_strictMono R (prov_step_lt O0.provenance (3 * n + 1)).2)
  exact ⟨z₀, ⟨hz₀_int, habove, hbelow⟩, hz₀_side⟩

private theorem not_pi1Data_pushed_pocket (O : AnchoredOutput seed) {Z : RelTriad U}
    {S CP : Set (W U)} (hS_whole : S ⊆ whole O 0) (hCP_sub : CP ⊆ S)
    (hCP_closed : IsClosed CP) (hrest_closed : IsClosed (S \ CP)) (hCP_ne : CP.Nonempty)
    (hcar : Z.carrier = (rawMotionAt O 0).finish '' smoothImage O 0 hS_whole)
    (hlow : Disjoint ((fun z : whole O 0 => (rawMotionAt O 0).finish (smoothTrack O 0 (1, z))) ''
      {z : whole O 0 | z.val ∈ CP}) Z.lower) : ¬ Pi1Data Z := by
  intro hpi
  let w := canonicalWindows O
  let trk : whole O 0 → W U := fun z => smoothTrack O 0 (1, z)
  let push1 : whole O 0 → W U := fun z => (rawMotionAt O 0).finish (trk z)
  have hpush1_cont : Continuous push1 := (finish_continuous (rawMotionAt O 0)).comp
    ((smoothTrack O 0).continuous.comp (continuous_const.prodMk continuous_id))
  have hpush1_inj : Injective push1 := ((rawMotionAt O 0).injective 1).comp (smoothTrack_embedding O 0 1).injective
  let : CompactSpace (whole O 0) := isCompact_iff_compactSpace.mp (tail_shell_compact O (w.first 0) (w.finish 0))
  let S1 : Set (whole O 0) := {z | z.val ∈ CP}
  let S2 : Set (whole O 0) := {z | z.val ∈ S \ CP}
  let C := push1 '' S1; let R_set := push1 '' S2
  have hC_comp : IsCompact C :=
    (isCompact_univ.of_isClosed_subset (hCP_closed.preimage continuous_subtype_val) (subset_univ _)).image hpush1_cont
  have hR_comp : IsCompact R_set :=
    (isCompact_univ.of_isClosed_subset (hrest_closed.preimage continuous_subtype_val) (subset_univ _)).image hpush1_cont
  have hcov : Z.carrier = C ∪ R_set := by
    rw [hcar]; ext u; constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      by_cases hc : z.val ∈ CP
      · exact Or.inl ⟨⟨z.val, hS_whole z.property⟩, hc, rfl⟩
      · exact Or.inr ⟨⟨z.val, hS_whole z.property⟩, ⟨z.property, hc⟩, rfl⟩
    · rintro (⟨z, hz1, rfl⟩ | ⟨z, hz2, rfl⟩)
      · exact ⟨trk z, ⟨⟨z.val, hCP_sub hz1⟩, rfl⟩, rfl⟩
      · exact ⟨trk z, ⟨⟨z.val, hz2.1⟩, rfl⟩, rfl⟩
  have hd_CR : Disjoint C R_set := disjoint_left.2 fun _ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
    hz₂.2 (hpush1_inj (heq₁.trans heq₂.symm) ▸ hz₁)
  obtain ⟨x₀, hx₀⟩ := hCP_ne
  let z₀ : whole O 0 := ⟨x₀, hS_whole (hCP_sub hx₀)⟩
  have hx₀C : push1 z₀ ∈ C := ⟨z₀, hx₀, rfl⟩
  have hCZ : C ⊆ Z.carrier := fun x hx => by rw [hcov]; exact Or.inl hx
  obtain ⟨a, haJ⟩ := hpi.lower_meets ⟨push1 z₀, hCZ hx₀C⟩
  have hCl : IsClopen {z : Z.carrier | z.val ∈ C} :=
    ⟨hC_comp.isClosed.preimage continuous_subtype_val, by
      rw [show {z : Z.carrier | z.val ∈ C} = {z | z.val ∉ R_set} from Set.ext fun z =>
        ⟨fun hc hr => disjoint_left.1 hd_CR hc hr,
         fun hnr => (show z.val ∈ C ∪ R_set by rw [← hcov]; exact z.property).resolve_right hnr⟩]
      exact hR_comp.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
  obtain ⟨ha_in_C, _⟩ := clopenSub_joined hCZ hCl ⟨push1 z₀, hx₀C⟩ (inc Z.lower Z.carrier Z.lower_in a) haJ
  exact disjoint_left.1 hlow ha_in_C a.property

/-- From any `O0 : AnchoredOutput seed`, carving smooth boundary half-5-ball pockets on
alternating physical ends produces a valid `O : AnchoredOutput seed` on which BOTH
`Pi1Data ((jointLayoutR2 O B X).Yplus 0)` and `Pi1Data ((jointLayoutR2 O B X).Qplus 0)`
fail simultaneously (and hence `B1TargetR2` fails) for all `B, X`. -/
theorem refute_b1_and_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U),
      ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) ∧
      ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) ∧
      ¬ (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  classical
  let R := H1.Handle.H1F.anchoredOriginalRealization seed
  let lo1 (n : ℕ) : ℕ := O0.provenance.lo (3 * n)
  let src1 (n : ℕ) : ℕ := O0.provenance.src (3 * n)
  let hi1 (n : ℕ) : ℕ := O0.provenance.hi (3 * n + 2)
  let K (m : ℕ) : PocketInTail R (O0.ends.raw.tail (3 * (m + 1))) (pocketSide (m + 1)) (lo1 (m + 1)) (hi1 (m + 1)) :=
    Classical.choice (exists_pocketInTail R (O0.neat (3 * (m + 1)) (by omega)) (pocketSide (m + 1))
      (resident_in_widened_band O0 (Nat.succ_pos m)))
  let newTail (n : ℕ) : Set (W U) :=
    Nat.casesOn n univ (fun m => O0.ends.raw.tail (3 * (m + 1)) \ (K m).openPocket)
  let prov : H1.BandProvenance R newTail :=
    { src := src1, lo := lo1, hi := hi1
      lo_lt := fun n => O0.provenance.lo_lt (3 * n)
      lt_hi := fun n => (O0.provenance.lt_hi (3 * n)).trans
        ((prov_step_lt O0.provenance (3 * n)).2.trans (prov_step_lt O0.provenance (3 * n + 1)).2)
      hi_lt := fun n => by
        change O0.provenance.hi (3 * n + 2) < O0.provenance.lo (3 * (n + 1))
        rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]; exact O0.provenance.hi_lt (3 * n + 2)
      outside := fun n hn => by
        cases n with
        | zero => exact absurd hn (lt_irrefl 0)
        | succ m =>
          have hop_band : (K m).openPocket ⊆ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) :=
            (K m).open_sub_closed.trans (K m).in_band
          have h1 : (O0.ends.raw.tail (3 * (m + 1)) \ (K m).openPocket) \ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) =
              O0.ends.raw.tail (3 * (m + 1)) \ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) :=
            Set.ext fun x => ⟨fun ⟨⟨ha, _⟩, hb⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨ha, fun ho => hb (hop_band ho)⟩, hb⟩⟩
          exact h1.trans (H1.diff_eq_of_diff_eq (O0.provenance.outside (3 * (m + 1)) (by omega))
            (H1.band_mono R le_rfl (((prov_step_lt O0.provenance (3 * (m + 1))).2.trans
              (prov_step_lt O0.provenance (3 * (m + 1) + 1)).2).le))) }
  let T : H1.ProtectedTails R :=
    { tail := newTail, zero := rfl
      closed := fun n => Nat.casesOn n isClosed_univ fun m =>
        (O0.ends.raw.closed _).inter (K m).open_isOpen.isClosed_compl
      provenance := prov
      neat := fun n hn => by cases n with | zero => exact absurd hn (lt_irrefl 0) | succ m => exact (K m).neatNew }
  have hCum : T.Cumulative 5 := fun n hn => by
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ m =>
      have hOld : H1.InvUpTo 5 (m + 1) (O0.ends.raw.tail (3 * (m + 1))) :=
        (O0.toStage_cumulative (3 * (m + 1)) (by omega)).congr_parity (by omega)
      have hA_cl := O0.ends.raw.closed (3 * (m + 1))
      refine ⟨fun _ => pocket_inv1 hA_cl (K m) (hOld.1 (by omega)),
              fun _ => pocket_inv2 (K m) (hOld.2.1 (by omega)),
              fun _ => pocket_inv3 hA_cl (O0.ends.raw.frontier_compact _) (K m)
                (hOld.2.1 (by omega)) (hOld.2.2.2.2 (by omega)),
              fun _ => pocket_inv4 hA_cl rfl (K m) (hOld.2.2.2.1 (by omega)),
              fun _ => pocket_inv5 (K m) (hOld.2.2.2.2 (by omega))⟩
  let O : AnchoredOutput seed := T.toOutput hCum fun n hn =>
    Classical.choice (H1.neatPieceTarget_of_level (H1.neatLevelTarget_holds U) _ (T.neat n hn))
  refine ⟨O, fun B X => ?_⟩
  let w := canonicalWindows O; have hsel := canonical_selection O
  have hw0 : w.first 0 = 0 := first_zero_of_e1R2 hsel
  let m := w.middle 0; let f := w.finish 0
  have h0m : 0 < m := hw0 ▸ (hsel.1.2.2.1 0).1
  have hmf : m < f := (hsel.1.2.2.1 0).2.1
  have hf_par : f % 2 = 1 := by change w.finish 0 % 2 = 1; rw [e1a_consecutive O 0]; exact first_parity_of_e1R2 hsel 1
  have hm_par : m % 2 = 0 := by obtain ⟨k, hk⟩ := (hsel.1.2.2.1 0).2.2; have hk' : f - m = 2 * k + 1 := hk; omega
  let m' := m - 1; let f' := f - 1
  have hm_eq : m' + 1 = m := by omega
  have hf_eq : f' + 1 = f := by omega
  let Km := K m'; let Kf := K f'
  let Am := O0.ends.raw.tail (3 * (m' + 1)); let Af := O0.ends.raw.tail (3 * (f' + 1))
  have hTm : O.ends.raw.tail m = Am \ Km.openPocket := by change newTail m = _; rw [← hm_eq]
  have hTf : O.ends.raw.tail f = Af \ Kf.openPocket := by change newTail f = _; rw [← hf_eq]
  have hKm_ne : Km.closedPocket.Nonempty := ⟨(Km.embHomeo ⟨(0, 0), by simp [Half5]⟩).val, (Km.embHomeo _).property⟩
  have hKf_ne : Kf.closedPocket.Nonempty := ⟨(Kf.embHomeo ⟨(0, 0), by simp [Half5]⟩).val, (Kf.embHomeo _).property⟩
  have hY0_sub : Km.closedPocket ⊆ w.Y 0 := fun x hx => by
    change x ∈ O.ends.raw.tail (w.first 0) \ interior (O.ends.raw.tail m)
    rw [hw0, O.ends.raw.zero, hTm, interior_sdiff_pocket Km]
    exact ⟨mem_univ x, fun h => h.2 hx⟩
  have hY0_rest_closed : IsClosed (w.Y 0 \ Km.closedPocket) := by
    rw [show w.Y 0 \ Km.closedPocket = (interior Am)ᶜ from Set.ext fun x => by
      change (x ∈ O.ends.raw.tail (w.first 0) \ interior (O.ends.raw.tail m) ∧ x ∉ Km.closedPocket) ↔ x ∉ interior Am
      rw [hw0, O.ends.raw.zero, hTm, interior_sdiff_pocket Km]
      exact ⟨fun ⟨⟨_, hn⟩, hnc⟩ hI => hn ⟨hI, hnc⟩, fun hnI => ⟨⟨mem_univ x, fun h => hnI h.1⟩, fun hc => hnI (Km.in_interior hc)⟩⟩]
    exact isOpen_interior.isClosed_compl
  have hKf_in_intTm : Kf.closedPocket ⊆ interior (O.ends.raw.tail m) := by
    rw [hTm, interior_sdiff_pocket Km]
    have hAf_Am : Af ⊆ interior Am :=
      (tail_antitone (O := O0) (show 3 * (m' + 1) + 1 ≤ 3 * (f' + 1) by omega)).trans (O0.ends.raw.nested _)
    have hband_disj : Disjoint Km.closedPocket Kf.closedPocket := by
      apply disjoint_left.2; intro x hxm hxf
      have hlo_mono : ∀ a b, a ≤ b → O0.provenance.lo a ≤ O0.provenance.lo b := fun a b hab => by
        induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (prov_step_lt O0.provenance _).1.le
      have hlt_idx : hi1 (m' + 1) < lo1 (f' + 1) :=
        lt_of_lt_of_le (prov.hi_lt (m' + 1)) (hlo_mono (3 * (m' + 2)) (3 * (f' + 1)) (by omega))
      exact not_lt_of_ge (H1.level_strictMono R hlt_idx).le ((Kf.in_band hxf).1.trans (Km.in_band hxm).2)
    exact fun x hx => ⟨hAf_Am (interior_subset (Kf.in_interior hx)), fun hm => disjoint_left.1 hband_disj hm hx⟩
  have hQ0_sub : Kf.closedPocket ⊆ w.Q 0 := fun x hx => by
    change x ∈ O.ends.raw.tail m \ interior (O.ends.raw.tail f)
    rw [hTf, interior_sdiff_pocket Kf]; exact ⟨interior_subset (hKf_in_intTm hx), fun h => h.2 hx⟩
  have hQ0_rest_closed : IsClosed (w.Q 0 \ Kf.closedPocket) := by
    rw [show w.Q 0 \ Kf.closedPocket = O.ends.raw.tail m \ interior Af from Set.ext fun x => by
      change (x ∈ O.ends.raw.tail m \ interior (O.ends.raw.tail f) ∧ x ∉ Kf.closedPocket) ↔
        x ∈ O.ends.raw.tail m ∧ x ∉ interior Af
      rw [hTf, interior_sdiff_pocket Kf]
      exact ⟨fun ⟨⟨htm, hn⟩, hnc⟩ => ⟨htm, fun hI => hn ⟨hI, hnc⟩⟩,
             fun ⟨htm, hnI⟩ => ⟨⟨htm, fun h => hnI h.1⟩, fun hc => hnI (Kf.in_interior hc)⟩⟩]
    exact (O.ends.raw.closed m).inter isOpen_interior.isClosed_compl
  have hlowEnd0 : yLowerEnd O 0 = false := by unfold yLowerEnd lowerSide; rw [hw0]; decide
  have hnY : ¬ Pi1Data (yChamber O 0) :=
    not_pi1Data_pushed_pocket O (forward_Y_in_whole 0 (hsel.1.2.2.1 0).2.1.le) hY0_sub
      Km.closed_isCompact.isClosed hY0_rest_closed hKm_ne rfl <| disjoint_left.2 <| by
        rintro _ ⟨z, hzKm, rfl⟩ ⟨y, hyL, hy_eq⟩
        have hy_trk : y = smoothTrack O 0 (1, z) := (rawMotionAt O 0).injective 1 hy_eq
        subst hy_trk
        rcases hyL with ⟨w_fr, _⟩ | ⟨hcap, _⟩
        · have hfr0 : w_fr.val ∈ frontier (O.ends.raw.tail (w.first 0)) := w_fr.property
          rw [hw0, O.ends.raw.zero, frontier_univ] at hfr0; exact hfr0
        · have hr0 : ridgeDepth O 0 (yLowerEnd O 0) (smoothTrack O 0 (1, z)) = 0 := hcap.2
          rw [hlowEnd0] at hr0
          have hz0 : level U z.val = 0 := (smoothSqueeze_strict (squeezeScale_pos O 0)).injective
            ((smoothTrack_finish_level O 0 z).symm.trans ((sub_eq_zero.1 hr0).trans
              (smoothSqueeze_endpoints (squeezeScale_pos O 0) (squeezeScale_le O 0)).1.symm))
          have hdisj_m : Disjoint Km.closedPocket (sideSet U .bottom) :=
            (show otherSide (pocketSide (m' + 1)) = .bottom by unfold pocketSide; rw [hm_eq, hm_par]; rfl) ▸ Km.off_otherSide
          exact disjoint_left.1 hdisj_m hzKm ⟨z.val.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext hz0.symm))⟩
  have hnQ : ¬ Pi1Data (qChamber O 0) :=
    not_pi1Data_pushed_pocket O (forward_Q_in_whole 0 (hsel.1.2.2.1 0).1.le) hQ0_sub
      Kf.closed_isCompact.isClosed hQ0_rest_closed hKf_ne rfl <| disjoint_left.2 <| by
        rintro _ ⟨z, hzKf, rfl⟩ ⟨y, hyL, hy_eq⟩
        have hy_trk : y = smoothTrack O 0 (1, z) := (rawMotionAt O 0).injective 1 hy_eq
        subst hy_trk
        rcases hyL with ⟨w_fr, hw_eq⟩ | ⟨hcap, _⟩
        · have hwz : (⟨w_fr.val, originalCut_in_whole O 0 .middle w_fr.property⟩ : whole O 0) = z :=
            (smoothTrack_embedding O 0 1).injective hw_eq
          exact (show z.val ∈ frontier (O.ends.raw.tail m) from congrArg Subtype.val hwz ▸ w_fr.property).2
            (hKf_in_intTm hzKf)
        · have hr0 : ridgeDepth O 0 (!yLowerEnd O 0) (smoothTrack O 0 (1, z)) = 0 := hcap.2
          rw [hlowEnd0, Bool.not_false] at hr0
          have hlev : level U (smoothTrack O 0 (1, z)) = 1 - squeezeScale O 0 / 2 := by
            change 1 - squeezeScale O 0 / 2 - level U (smoothTrack O 0 (1, z)) = 0 at hr0; linarith
          have hz1 : level U z.val = 1 := (smoothSqueeze_strict (squeezeScale_pos O 0)).injective
            ((smoothTrack_finish_level O 0 z).symm.trans (hlev.trans
              (smoothSqueeze_endpoints (squeezeScale_pos O 0) (squeezeScale_le O 0)).2.symm))
          have hzU : z.val.val.1 ∈ (U : Set P) := z.val.property.resolve_left fun h => not_lt_of_ge hz1.ge h
          have hdisj_f : Disjoint Kf.closedPocket (sideSet U .top) :=
            (show otherSide (pocketSide (f' + 1)) = .top by unfold pocketSide; rw [hf_eq, hf_par]; rfl) ▸ Kf.off_otherSide
          exact disjoint_left.1 hdisj_f hzKf ⟨⟨z.val.val.1, hzU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext hz1.symm))⟩
  have hnYplus : ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) :=
    fun h => hnY ((yplus_pi1Data_iff_chamber O B X 0).1 h)
  have hnQplus : ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) :=
    fun h => hnQ ((qplus_pi1Data_iff_chamber O B X 0).1 h)
  exact ⟨hnYplus, hnQplus, fun ⟨I, hB1⟩ => hnYplus ((B1X.b1_iff_marked_groups I).1 hB1 0).2.1⟩

theorem refute_yplus_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U), ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).1⟩

theorem refute_qplus_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U), ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).2.1⟩

theorem refute_b1_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U),
      ¬ (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).2.2⟩

theorem not_yplus_pi1Data_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Yplus i)) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_yplus_pi1Data_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O) 0)

theorem not_qplus_pi1Data_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Qplus i)) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_qplus_pi1Data_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O) 0)

theorem not_b1_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
        ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_b1_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O))

end RefuteB1
end Poincare4D.H2N
