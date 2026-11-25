import H2PChamberPi1R2
import H1I1Defining
import B1XCutBands

/-! Unit boundary half-5-ball pocket geometry (`Half5`, `Hemi4`, `EqSphere3`,
rational strong deformation retraction onto `Hemi4`) and smooth chart embedding
into `W U` producing a `NeatFrontier` on `A \ openPocket`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X DifferentialGeometry.Topology

/-! ## 1. Unit boundary half-5-ball in `Euclidean4 × ℝ` -/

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

def hemi4Homeo : Hemi4 ≃ₜ Ball4 where
  toFun q := ⟨q.val.1, mem_closedBall_zero_iff.2
    ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [q.property.1, sq_nonneg q.val.2]))⟩
  invFun u := ⟨(u.val, Real.sqrt (1 - ‖u.val‖ ^ 2)),
    ⟨by rw [Real.sq_sqrt (by have := (sq_le_sq₀ (norm_nonneg u.val) zero_le_one).2 (mem_closedBall_zero_iff.1 u.property); linarith)]; ring,
     Real.sqrt_nonneg _⟩⟩
  left_inv q := Subtype.ext (Prod.ext rfl (by
    dsimp; rw [show 1 - ‖q.val.1‖ ^ 2 = q.val.2 ^ 2 by linarith [q.property.1], Real.sqrt_sq q.property.2]))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))).subtype_mk _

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
  exact ⟨{
    toFun := fun s => ⟨‖w s‖⁻¹ • w s, by
      change ‖‖w s‖⁻¹ • w s‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw_nz s))]⟩
    continuous_toFun := (((hw_cont.norm.inv₀ fun s => norm_ne_zero_iff.2 (hw_nz s)).smul hw_cont)).subtype_mk _
    source' := Subtype.ext (by dsimp [w]; simp [show ‖u.val‖ = 1 from u.property])
    target' := Subtype.ext (by dsimp [w]; simp [show ‖v.val‖ = 1 from v.property]) }⟩

theorem eqSphere3_pathConnected : PathConnectedSpace EqSphere3 := by
  let e₀ : EqSphere3 := ⟨toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0), by
    have hsq : ‖(toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0) : Euclidean4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
    nlinarith [norm_nonneg (toLp 2 (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0) : Euclidean4)]⟩
  let e₁ : EqSphere3 := ⟨toLp 2 (fun i : Fin 4 => if i = 1 then (1 : ℝ) else 0), by
    have hsq : ‖(toLp 2 (fun i : Fin 4 => if i = 1 then (1 : ℝ) else 0) : Euclidean4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
    nlinarith [norm_nonneg (toLp 2 (fun i : Fin 4 => if i = 1 then (1 : ℝ) else 0) : Euclidean4)]⟩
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

def half5Ret : C(Half5, Hemi4) where
  toFun q :=
    have hD : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]
    have htau_ge : 1 ≤ half5Tau q.val := (one_le_div hD).2 (by nlinarith [q.property.1])
    have htau_nn : 0 ≤ half5Tau q.val := by linarith
    ⟨(half5Tau q.val • q.val.1, half5Tau q.val * (q.val.2 + 1) - 1),
      ⟨by change ‖half5Tau q.val • q.val.1‖ ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2 = 1
          rw [norm_smul, Real.norm_of_nonneg htau_nn]
          have hmul : half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) = 2 * (q.val.2 + 1) :=
            div_mul_cancel₀ _ hD.ne'
          calc (half5Tau q.val * ‖q.val.1‖) ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2
              = half5Tau q.val * (half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) - 2 * (q.val.2 + 1)) + 1 := by ring
            _ = 1 := by rw [hmul, sub_self, mul_zero, zero_add],
       by nlinarith [htau_ge, q.property.2]⟩⟩
  continuous_toFun := by
    have hq1 : Continuous (fun q : Half5 => q.val.1) := continuous_fst.comp continuous_subtype_val
    have hq2 : Continuous (fun q : Half5 => q.val.2) := continuous_snd.comp continuous_subtype_val
    have htau : Continuous (fun q : Half5 => half5Tau q.val) :=
      (continuous_const.mul (hq2.add continuous_const)).div
        (((hq1.norm.pow 2).add ((hq2.add continuous_const).pow 2)))
        fun q => by have : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]; exact this.ne'
    exact ((htau.smul hq1).prodMk ((htau.mul (hq2.add continuous_const)).sub continuous_const)).subtype_mk _

theorem half5Ret_fixes {q : Half5} (hq : q.val ∈ Hemi4) : (half5Ret q).val = q.val := by
  have hD : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, hq.2]
  have htau1 : half5Tau q.val = 1 := by
    unfold half5Tau; rw [show ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 = 2 * (q.val.2 + 1) by linarith [hq.1]]
    exact div_self (by linarith [hq.2])
  exact Prod.ext (by change half5Tau q.val • q.val.1 = q.val.1; rw [htau1, one_smul])
    (by change half5Tau q.val * (q.val.2 + 1) - 1 = q.val.2; rw [htau1]; ring)

def half5Deform : C(unitInterval × Half5, Half5) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (half5Ret p.2).val + (p.1 : ℝ) • p.2.val,
    convex_half5 (hemi4_sub_half5 (half5Ret p.2).property) p.2.property
      (sub_nonneg.2 p.1.property.2) p.1.property.1 (sub_add_cancel 1 (p.1 : ℝ))⟩
  continuous_toFun := by
    have hs : Continuous (fun p : unitInterval × Half5 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((((continuous_const.sub hs).smul (continuous_subtype_val.comp (half5Ret.continuous.comp continuous_snd))).add
      (hs.smul (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

theorem half5Deform_zero (q : Half5) : (half5Deform (0, q)).val = (half5Ret q).val := by
  change (1 - (0 : ℝ)) • (half5Ret q).val + (0 : ℝ) • q.val = (half5Ret q).val; simp

theorem half5Deform_one (q : Half5) : half5Deform (1, q) = q :=
  Subtype.ext (by change (1 - (1 : ℝ)) • (half5Ret q).val + (1 : ℝ) • q.val = q.val; simp)

theorem half5Deform_fixes (s : unitInterval) {q : Half5} (hq : q.val ∈ Hemi4) :
    half5Deform (s, q) = q :=
  Subtype.ext (by
    change (1 - (s : ℝ)) • (half5Ret q).val + (s : ℝ) • q.val = q.val
    rw [half5Ret_fixes hq, ← add_smul, sub_add_cancel, one_smul])

/-! ## 2. Smooth pocket embedding in `W U` and `NeatFrontier` -/

section AmbientPocket
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def otherSide (s : H1.Handle.Side) : H1.Handle.Side :=
  H1.Handle.Side.casesOn s .top .bottom

def vdist (U : Opens P) (s : H1.Handle.Side) (x : W U) : ℝ :=
  H1.Handle.Side.casesOn s (level U x) (1 - level U x)

private theorem vdist_nonneg (s : H1.Handle.Side) (x : W U) : 0 ≤ vdist U s x := by
  cases s
  · exact x.val.2.property.1
  · exact sub_nonneg.2 x.val.2.property.2

private theorem vdist_smooth (s : H1.Handle.Side) : ContMDiff nativeModel 𝓘(ℝ) ∞ (vdist U s) := by
  cases s
  · exact level_smooth
  · exact contMDiff_const.sub level_smooth

private theorem opens_coe_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (V : Opens M) :
    ContMDiff I I ∞ (Subtype.val : V → M) := fun v =>
  contMDiffAt_iff_target.2 ⟨continuous_subtype_val.continuousAt,
    (contMDiffOn_extChartAt (I := I) (x := v)).contMDiffAt
      (extChartAt_source I v ▸ (chartAt H v).open_source.mem_nhds (mem_chart_source H v))⟩

private theorem horiz_smooth : ContMDiff nativeModel 𝓘(ℝ, Euclidean4) ∞ (fun x : W U => x.val.1) :=
  contMDiff_fst.comp (opens_coe_smooth (CappedBoundary.cappedOpen U))

private theorem bottom_smooth_map : ContMDiff 𝓘(ℝ, Euclidean4) nativeModel ∞ (bottom (U : Set P)) := fun p =>
  contMDiffAt_to_opens (bottom (U : Set P)).continuous.continuousAt (contMDiffAt_id.prodMk contMDiffAt_const)

private theorem top_smooth_map : ContMDiff 𝓘(ℝ, Euclidean4) nativeModel ∞ (top (U : Set P)) := fun u =>
  contMDiffAt_to_opens (top (U : Set P)).continuous.continuousAt ((opens_coe_smooth U u).prodMk contMDiffAt_const)

private theorem not_critical_of_curve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {m : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f m)
    {γ : ℝ → M} (hγ0 : γ 0 = m) (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ 0)
    {d : ℝ} (hd : HasDerivAt (f ∘ γ) d 0) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt I f m := by
  intro hcrit
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := I) (I'' := 𝓘(ℝ)) (0 : ℝ)
    (hγ0.symm ▸ hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hγ0, show mfderiv I 𝓘(ℝ) f m = 0 from hcrit, ContinuousLinearMap.zero_comp] at hcomp
  exact hne (by rw [← hd.fderiv_apply_one, show fderiv ℝ (f ∘ γ) 0 = 0 from hcomp]; simp)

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

theorem exists_pocketInTail (R : OriginalRealization U) {A : Set (W U)} (hA : IsClosed A)
    (N : H1.NeatFrontier U A) (s : H1.Handle.Side) {lo hi : ℕ}
    (hz₀ : (interior A ∩ H1.band R lo hi ∩ sideSet U s).Nonempty) :
    Nonempty (PocketInTail R A s lo hi) := by
  classical
  obtain ⟨z₀, ⟨hz₀_int, hz₀_band⟩, hz₀_side⟩ := hz₀
  let OpenGood : Set (W U) := interior A ∩ H1.band R lo hi
  have hOG_open : IsOpen OpenGood := isOpen_interior.inter
    ((isOpen_lt continuous_const (H1.function_continuous R)).inter (isOpen_lt (H1.function_continuous R) continuous_const))
  let p₀ : P := z₀.val.1
  let e := chartAt Euclidean4 p₀
  let c₀ : Euclidean4 := e p₀
  let S_P : Set P := H1.Handle.Side.casesOn s e.source (e.source ∩ (U : Set P))
  have hSP_open : IsOpen S_P := by cases s; exact e.open_source; exact e.open_source.inter U.isOpen
  have hp₀_SP : p₀ ∈ S_P := by
    cases s
    · exact mem_chart_source Euclidean4 p₀
    · obtain ⟨u', hu'⟩ := hz₀_side
      have hp : p₀ = u'.val := by rw [← hu']; rfl
      exact ⟨mem_chart_source Euclidean4 p₀, hp ▸ u'.property⟩
  let V_E : Set Euclidean4 := e.target ∩ e.symm ⁻¹' S_P
  have hVE_open : IsOpen V_E := e.continuousOn_symm.isOpen_inter_preimage e.open_target hSP_open
  have hc₀_VE : c₀ ∈ V_E := ⟨e.map_source (mem_chart_source _ _), by rw [e.left_inv (mem_chart_source _ _)]; exact hp₀_SP⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hVE_open c₀ hc₀_VE
  let r₁ : ℝ := min (1 / 8) (δ₁ / 2)
  have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hB₁_VE : Metric.closedBall c₀ r₁ ⊆ V_E := fun y hy =>
    hball₁ (lt_of_le_of_lt hy ((min_le_right _ _).trans_lt (by linarith)))
  let Dom₁ := Metric.closedBall c₀ r₁ × Icc (0 : ℝ) (1 / 2)
  let liftW : Dom₁ → W U :=
    H1.Handle.Side.casesOn (motive := fun s' =>
        (∀ y ∈ Metric.closedBall c₀ r₁, e.symm y ∈ H1.Handle.Side.casesOn s' e.source (e.source ∩ (U : Set P))) → Dom₁ → W U)
      s
      (fun _ q => ⟨(e.symm q.1.val, ⟨q.2.val, q.2.property.1, q.2.property.2.trans (by norm_num)⟩),
        Or.inl (q.2.property.2.trans_lt (by norm_num))⟩)
      (fun hU q => ⟨(e.symm q.1.val, ⟨1 - q.2.val, by linarith [q.2.property.2], by linarith [q.2.property.1]⟩),
        Or.inr (hU q.1.val q.1.property).2⟩)
      (fun y hy => (hB₁_VE hy).2)
  have hlift_cont : Continuous liftW := by
    have he_cont : Continuous (fun q : Dom₁ => e.symm q.1.val) :=
      e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => (hB₁_VE q.1.property).1
    have ht_cont : Continuous (fun q : Dom₁ => q.2.val) := continuous_subtype_val.comp continuous_snd
    cases s
    · exact (he_cont.prodMk (ht_cont.subtype_mk _)).subtype_mk _
    · exact (he_cont.prodMk ((continuous_const.sub ht_cont).subtype_mk _)).subtype_mk _
  let q₀ : Dom₁ := (⟨c₀, Metric.mem_closedBall_self hr₁.le⟩, ⟨0, left_mem_Icc.2 (by norm_num)⟩)
  have hlift_q₀ : liftW q₀ = z₀ := by
    cases s
    · obtain ⟨p', hp'⟩ := hz₀_side
      have hp : p₀ = p' := by rw [← hp']; rfl
      rw [← hp']; apply Subtype.ext; apply Prod.ext
      · change e.symm c₀ = p'; rw [← hp]; exact e.left_inv (mem_chart_source _ _)
      · exact Subtype.ext rfl
    · obtain ⟨u', hu'⟩ := hz₀_side
      have hp : p₀ = u'.val := by rw [← hu']; rfl
      rw [← hu']; apply Subtype.ext; apply Prod.ext
      · change e.symm c₀ = u'.val; rw [← hp]; exact e.left_inv (mem_chart_source _ _)
      · exact Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)
  obtain ⟨δ₂, hδ₂, hnhds⟩ := Metric.isOpen_iff.1 (hOG_open.preimage hlift_cont) q₀
    (by change liftW q₀ ∈ OpenGood; rw [hlift_q₀]; exact ⟨hz₀_int, hz₀_band⟩)
  let r : ℝ := min (r₁ / 3) (min (δ₂ / 4) (1 / 16))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr_r₁ : 3 * r ≤ r₁ := by have := min_le_left (r₁ / 3) (min (δ₂ / 4) (1 / 16)); linarith
  have hr_δ₂ : 2 * r < δ₂ := by
    have : r ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let G : Set (W U) := {x : W U | x.val.1 ∈ S_P ∧ vdist U s x < 1 / 2}
  have hG_open : IsOpen G := (hSP_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Iio.preimage (vdist_smooth s).continuous)
  let u : W U → ℝ := fun x => (r ^ 2)⁻¹ * (‖e x.val.1 - c₀‖ ^ 2 + (vdist U s x) ^ 2)
  have hu_sm : ContMDiffOn nativeModel 𝓘(ℝ) ∞ u G := by
    have he_src : ∀ x ∈ G, x.val.1 ∈ e.source := fun x hx => by cases s; exact hx.1; exact hx.1.1
    have he_sm : ContMDiffOn nativeModel 𝓘(ℝ, Euclidean4) ∞ (fun x : W U => e x.val.1 - c₀) G :=
      (contMDiffOn_chart.comp horiz_smooth.contMDiffOn he_src).sub contMDiffOn_const
    exact contMDiffOn_const.mul (((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn he_sm).add
      ((vdist_smooth s).contMDiffOn.pow 2))
  have hu_cont : ContinuousOn u G := hu_sm.continuousOn
  let B4_model : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 4 ∧ 0 ≤ q.2}
  have hB4_comp : IsCompact B4_model := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
      (isBounded_iff_forall_norm_le.2 ⟨2, fun q hq => ?_⟩)
    rw [Prod.norm_def]
    exact max_le ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2]))
      (by rw [Real.norm_of_nonneg hq.2]; exact (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖]))
  have q_in_dom {q : Euclidean4 × ℝ} (hq : q ∈ B4_model) :
      c₀ + r • q.1 ∈ Metric.closedBall c₀ r₁ ∧ r * q.2 ∈ Icc (0 : ℝ) (1 / 2) := by
    have hq1 : ‖q.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2])
    have hq2 : q.2 ≤ 2 := (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖])
    refine ⟨?_, ⟨mul_nonneg hr.le hq.2, by nlinarith⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  let uncoords : B4_model → W U := fun q =>
    liftW (⟨c₀ + r • q.val.1, (q_in_dom q.property).1⟩, ⟨r * q.val.2, (q_in_dom q.property).2⟩)
  have hunc_cont : Continuous uncoords := hlift_cont.comp
    (((continuous_const.add ((continuous_fst.comp continuous_subtype_val).const_smul r)).subtype_mk _).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
  have hunc_OG (q : B4_model) : uncoords q ∈ OpenGood := by
    apply hnhds
    have hq1 : ‖q.val.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg q.val.2])
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; linarith
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le q.property.2)]; linarith
  have hunc_read (q : B4_model) :
      uncoords q ∈ G ∧ e (uncoords q).val.1 - c₀ = r • q.val.1 ∧
      vdist U s (uncoords q) = r * q.val.2 ∧ u (uncoords q) = ‖q.val.1‖ ^ 2 + q.val.2 ^ 2 := by
    have hdom := q_in_dom q.property
    have hVE := hB₁_VE hdom.1
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    have hv : vdist U s (uncoords q) = r * q.val.2 := by
      cases s
      · rfl
      · change 1 - (1 - r * q.val.2) = r * q.val.2; ring
    have he1 : e (uncoords q).val.1 - c₀ = r • q.val.1 := by
      have hx1 : (uncoords q).val.1 = e.symm (c₀ + r • q.val.1) := by cases s <;> rfl
      rw [hx1, e.right_inv hVE.1, add_sub_cancel_left]
    refine ⟨⟨by have hx1 : (uncoords q).val.1 = e.symm (c₀ + r • q.val.1) := by cases s <;> rfl
                rw [hx1]; exact hVE.2, by rw [hv]; linarith⟩, he1, hv, ?_⟩
    dsimp only [u]; rw [he1, hv, norm_smul, Real.norm_of_nonneg hr.le]
    have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    field_simp [hsq]; ring
  let coords : W U → Euclidean4 × ℝ := fun x => (r⁻¹ • (e x.val.1 - c₀), r⁻¹ * vdist U s x)
  have hleft_unc {x : W U} (hxG : x ∈ G) (hux : u x ≤ 4) :
      coords x ∈ B4_model ∧ uncoords ⟨coords x, by
        refine ⟨?_, mul_nonneg (inv_nonneg.2 hr.le) (vdist_nonneg s x)⟩
        change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 4
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
          _ ≤ 4 := hux⟩ = x := by
    have hmem : coords x ∈ B4_model := ⟨by
      change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 4
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
        _ ≤ 4 := hux, mul_nonneg (inv_nonneg.2 hr.le) (vdist_nonneg s x)⟩
    refine ⟨hmem, ?_⟩
    have he_src : x.val.1 ∈ e.source := by cases s; exact hxG.1; exact hxG.1.1
    apply Subtype.ext; apply Prod.ext
    · have hx1 : (uncoords ⟨coords x, hmem⟩).val.1 = e.symm (c₀ + r • (r⁻¹ • (e x.val.1 - c₀))) := by cases s <;> rfl
      rw [hx1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, e.left_inv he_src]
    · apply Subtype.ext
      cases s
      · change r * (r⁻¹ * level U x) = level U x; field_simp [hr.ne']
      · change 1 - r * (r⁻¹ * (1 - level U x)) = level U x; field_simp [hr.ne']; ring
  let closedBall4 : Set (W U) := {x ∈ G | u x ≤ 4}
  have hCB4_eq : closedBall4 = range uncoords := by
    ext x; constructor
    · rintro ⟨hxG, hux⟩; exact ⟨⟨coords x, (hleft_unc hxG hux).1⟩, (hleft_unc hxG hux).2⟩
    · rintro ⟨q, rfl⟩; exact ⟨(hunc_read q).1, by rw [(hunc_read q).2.2.2]; exact q.property.1⟩
  have hCB4_comp : IsCompact closedBall4 := by
    let : CompactSpace B4_model := isCompact_iff_compactSpace.mp hB4_comp
    rw [hCB4_eq]; exact isCompact_range hunc_cont
  have hCB4_OG : closedBall4 ⊆ OpenGood := by
    rw [hCB4_eq]; rintro _ ⟨q, rfl⟩; exact hunc_OG q
  let closedPocket : Set (W U) := {x ∈ G | u x ≤ 1}
  let openPocket : Set (W U) := {x ∈ G | u x < 1}
  let hemiPocket : Set (W U) := {x ∈ G | u x = 1}
  have hopen_isOpen : IsOpen openPocket := hu_cont.isOpen_inter_preimage hG_open isOpen_Iio
  let embRaw : Half5 → W U := fun q => uncoords ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
  have hemb_cont : Continuous embRaw := hunc_cont.comp ((continuous_subtype_val).subtype_mk _)
  have hemb_inj : Injective embRaw := fun q₁ q₂ h => by
    have r1 := hunc_read ⟨q₁.val, ⟨q₁.property.1.trans (by norm_num), q₁.property.2⟩⟩
    have r2 := hunc_read ⟨q₂.val, ⟨q₂.property.1.trans (by norm_num), q₂.property.2⟩⟩
    change e (embRaw q₁).val.1 - c₀ = r • q₁.val.1 at r1
    apply Subtype.ext; apply Prod.ext
    · have h1 : r • q₁.val.1 = r • q₂.val.1 := r1.2.1.symm.trans ((congrArg (fun x : W U => e x.val.1 - c₀) h).trans r2.2.1)
      exact (smul_right_injective _ hr.ne') h1
    · have h2 : r * q₁.val.2 = r * q₂.val.2 := r1.2.2.1.symm.trans ((congrArg (vdist U s) h).trans r2.2.2.1)
      nlinarith [hr]
  have hemb_range : range embRaw = closedPocket := by
    ext x; constructor
    · rintro ⟨q, rfl⟩
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      exact ⟨rd.1, rd.2.2.2.trans_le q.property.1⟩
    · rintro ⟨hxG, hux⟩
      obtain ⟨hm, heq⟩ := hleft_unc hxG (hux.trans (by norm_num))
      refine ⟨⟨coords x, ?_, hm.2⟩, heq⟩
      change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
        _ ≤ 1 := hux
  have hH5_comp : IsCompact Half5 := hB4_comp.of_isClosed_subset
    ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isClosed_le continuous_const continuous_snd))
    fun q hq => ⟨hq.1.trans (by norm_num), hq.2⟩
  let : CompactSpace Half5 := isCompact_iff_compactSpace.mp hH5_comp
  let embHomeo : Half5 ≃ₜ closedPocket :=
    (hemb_cont.isClosedEmbedding hemb_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hemb_range)
  have hclosed_comp : IsCompact closedPocket := hemb_range ▸ isCompact_range hemb_cont
  have hhemi_comp : IsCompact hemiPocket := by
    refine hclosed_comp.of_isClosed_subset ?_ (fun x hx => ⟨hx.1, hx.2.le⟩)
    have heq : hemiPocket = closedPocket ∩ {x ∈ G | u x < 1}ᶜ := by
      ext x; exact ⟨fun hx => ⟨⟨hx.1, hx.2.le⟩, fun h => hx.2.not_lt h.2⟩,
        fun ⟨⟨hxG, hle⟩, hn⟩ => ⟨hxG, le_antisymm hle (not_lt.1 fun hlt => hn ⟨hxG, hlt⟩)⟩⟩
    rw [heq]; exact hclosed_comp.isClosed.inter hopen_isOpen.isClosed_compl
  have hclosed_sub_CB4 : closedPocket ⊆ closedBall4 := fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hclosed_OG : closedPocket ⊆ OpenGood := hclosed_sub_CB4.trans hCB4_OG
  have hoff_other : Disjoint closedPocket (sideSet U (otherSide s)) := by
    apply disjoint_left.2; intro x hx hs_oth
    have hvlt : vdist U s x < 1 / 2 := hx.1.2
    cases s
    · obtain ⟨u', hu'⟩ := hs_oth
      have : level U x = 1 := by rw [← hu']; rfl
      change level U x < 1 / 2 at hvlt; linarith
    · obtain ⟨p', hp'⟩ := hs_oth
      have : level U x = 0 := by rw [← hp']; rfl
      change 1 - level U x < 1 / 2 at hvlt; linarith
  -- Construct `neatNew : H1.NeatFrontier U (A \ openPocket)`
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := (⊤ : ℕ∞))
    (isClosed_Ici (a := (4 : ℝ))) (isClosed_Iic (a := (2 : ℝ)))
    (disjoint_left.2 fun t ht4 ht2 => by change (4 : ℝ) ≤ t at ht4; change t ≤ 2 at ht2; linarith)
  have hχ_zero : ∀ t : ℝ, 4 ≤ t → χ t = 0 := fun t ht =>
    mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hχ0) t ht)
  have hχ_one : ∀ t : ℝ, t ≤ 2 → χ t = 1 := fun t ht =>
    mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hχ1) t ht)
  let ρ' : W U → ℝ := fun x =>
    if x ∈ G then (1 - χ (u x)) * N.ρ x + χ (u x) * (N.c + (u x - 1)) else N.ρ x
  have hρ'_off_CB4 : ∀ x ∉ closedBall4, ρ' x = N.ρ x := fun x hx => by
    dsimp only [ρ']
    by_cases hxG : x ∈ G
    · rw [dite_eq_left (h := hxG)]
      have hgt : 4 < u x := not_le.1 fun hle => hx ⟨hxG, hle⟩
      rw [hχ_zero (u x) hgt.le]; ring
    · exact dite_eq_right (h := hxG)
  have hρ'_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ' := fun x => by
    by_cases hxG : x ∈ G
    · have hsmG : ContMDiffOn nativeModel 𝓘(ℝ) ∞
          (fun y => (1 - χ (u y)) * N.ρ y + χ (u y) * (N.c + (u y - 1))) G :=
        ((contMDiffOn_const.sub (χ.contMDiff.comp_contMDiffOn hu_sm)).mul N.smooth.contMDiffOn).add
          ((χ.contMDiff.comp_contMDiffOn hu_sm).mul (contMDiffOn_const.add (hu_sm.sub contMDiffOn_const)))
      exact (hsmG.contMDiffAt (hG_open.mem_nhds hxG)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hG_open.mem_nhds hxG) fun y hy => by dsimp only [ρ']; exact if_pos hy)
    · have hxN : x ∉ closedBall4 := fun h => hxG h.1
      exact N.smooth.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hCB4_comp.isClosed.isOpen_compl.mem_nhds hxN) fun y hy => hρ'_off_CB4 y hy)
  have hN_int : ∀ y ∈ closedBall4, N.c < N.ρ y := fun y hy => by
    have hInt := (hCB4_OG hy).1
    have hyA : y ∈ A := interior_subset hInt
    rw [N.eq] at hyA
    exact lt_of_le_of_ne hyA fun heq =>
      (show y ∈ frontier A by rw [H1.neatLevelTarget_holds U A N]; exact heq.symm).2 hInt
  have hnew_eq : A \ openPocket = {x | N.c ≤ ρ' x} := by
    ext x; constructor
    · rintro ⟨hxA, hnop⟩
      by_cases hxCB : x ∈ closedBall4
      · have hNc : N.c < N.ρ x := hN_int x hxCB
        have hu1 : 1 ≤ u x := not_lt.1 fun hlt => hnop ⟨hxCB.1, hlt⟩
        have hb := hχ (u x)
        dsimp only [ρ']; rw [if_pos hxCB.1]
        nlinarith [hb.1, hb.2]
      · rw [hρ'_off_CB4 x hxCB]; exact (Set.ext_iff.mp N.eq x).1 hxA
    · intro hge
      by_cases hxCB : x ∈ closedBall4
      · refine ⟨interior_subset (hCB4_OG hxCB).1, fun hop => ?_⟩
        have hu1 : u x < 1 := hop.2
        have h1 : χ (u x) = 1 := hχ_one (u x) (hu1.le.trans (by norm_num))
        dsimp only [ρ'] at hge; rw [if_pos hxCB.1, h1] at hge; linarith
      · rw [hρ'_off_CB4 x hxCB] at hge
        exact ⟨(Set.ext_iff.mp N.eq x).2 hge, fun hop => hxCB ⟨hop.1, hop.2.le.trans (by norm_num)⟩⟩
  have hlevel_iff : ∀ x, ρ' x = N.c ↔ N.ρ x = N.c ∨ x ∈ hemiPocket := fun x => by
    constructor
    · intro heq
      by_cases hxCB : x ∈ closedBall4
      · right; refine ⟨hxCB.1, ?_⟩
        have hNc : N.c < N.ρ x := hN_int x hxCB
        have hb := hχ (u x)
        dsimp only [ρ'] at heq; rw [if_pos hxCB.1] at heq
        by_cases hu1 : u x ≤ 2
        · rw [hχ_one (u x) hu1] at heq; linarith
        · push_neg at hu1; nlinarith [hb.1, hb.2]
      · left; rwa [hρ'_off_CB4 x hxCB] at heq
    · rintro (hN0 | hhm)
      · have hxCB : x ∉ closedBall4 := fun h => (hN_int x h).ne' hN0
        rw [hρ'_off_CB4 x hxCB, hN0]
      · dsimp only [ρ']; rw [if_pos hhm.1, hχ_one (u x) (hhm.2.le.trans (by norm_num)), hhm.2]; ring
  let g : W U → ℝ := fun y => N.c + (u y - 1)
  have hρ'_eq_g : ∀ x ∈ hemiPocket, ρ' =ᶠ[𝓝 x] g := fun x hx => by
    let G₂ : Set (W U) := {y ∈ G | u y < 2}
    have hG₂ : IsOpen G₂ := hu_cont.isOpen_inter_preimage hG_open isOpen_Iio
    have hxG₂ : x ∈ G₂ := ⟨hx.1, by rw [hx.2]; norm_num⟩
    refine Filter.eventually_of_mem (hG₂.mem_nhds hxG₂) fun y hy => ?_
    dsimp only [ρ', g]; rw [if_pos hy.1, hχ_one (u y) hy.2.le]; ring
  have hbot_reg_hemi {p : P} (hp : bottom (U : Set P) p ∈ hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : P => ρ' (bottom (U : Set P) q)) p := by
    cases s
    · have hsm_p : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (fun q : P => ρ' (bottom (U : Set P) q)) p :=
        hρ'_sm.contMDiffAt.comp p (bottom_smooth_map p)
      have hv0 : vdist U .bottom (bottom (U : Set P) p) = 0 := rfl
      have hnorm : ‖e p - c₀‖ ^ 2 = r ^ 2 := by
        have hu1 : u (bottom (U : Set P) p) = 1 := hp.2
        dsimp only [u] at hu1; rw [hv0] at hu1
        have hsq : (r ^ 2) ≠ 0 := pow_ne_zero 2 hr.ne'
        nlinarith [mul_inv_cancel₀ hsq]
      let v := e p - c₀
      have hpe_t : e p ∈ e.target := e.map_source hp.1.1
      let γP : ℝ → P := fun τ => if e p + τ • v ∈ e.target then e.symm (e p + τ • v) else p
      have hγP0 : γP 0 = p := by dsimp [γP]; rw [zero_smul, add_zero, if_pos hpe_t, e.left_inv hp.1.1]
      have hlin_cont : Continuous (fun τ : ℝ => e p + τ • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev_t : ∀ᶠ τ in 𝓝 (0 : ℝ), e p + τ • v ∈ e.target :=
        hlin_cont.continuousAt.eventually (e.open_target.mem_nhds (by simpa using hpe_t))
      have hγP_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γP 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ (fun τ : ℝ => e.symm (e p + τ • v)) 0 :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := p₀)).contMDiffAt
            (e.open_target.mem_nhds (by simpa using hpe_t))).comp 0
            ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)
        exact h1.congr_of_eventuallyEq (hev_t.mono fun τ hτ => by dsimp [γP]; exact if_pos hτ)
      have hev_fn : ((fun q : P => ρ' (bottom (U : Set P) q)) ∘ γP) =ᶠ[𝓝 (0 : ℝ)]
          fun τ => N.c + (2 * τ + τ ^ 2) := by
        have hev_g : ∀ᶠ τ in 𝓝 (0 : ℝ), ρ' (bottom (U : Set P) (γP τ)) = g (bottom (U : Set P) (γP τ)) :=
          (bottom (U : Set P)).continuous.continuousAt.comp hγP_sm.continuousAt |>.eventually
            (by rw [Function.comp_apply, hγP0]; exact hρ'_eq_g _ hp)
        filter_upwards [hev_t, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (bottom (U : Set P) (γP τ)) = _
        rw [hgτ]; dsimp only [g, u, γP]; rw [if_pos hτ, e.right_inv hτ]
        have hv_q : vdist U .bottom (bottom (U : Set P) (e.symm (e p + τ • v))) = 0 := rfl
        have hvec : e p + τ • v - c₀ = (1 + τ) • v := by dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
        field_simp [hsq]; ring
      have hd : HasDerivAt ((fun q : P => ρ' (bottom (U : Set P) q)) ∘ γP) 2 0 := by
        have hd0 : HasDerivAt (fun τ : ℝ => N.c + (2 * τ + τ ^ 2)) 2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.add ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add N.c
        exact hd0.congr_of_eventuallyEq hev_fn
      exact not_critical_of_curve hsm_p hγP0 hγP_sm hd (by norm_num)
    · have : (1 : ℝ) < 1 / 2 := hp.1.2; linarith
  have htop_reg_hemi {u_pt : U} (hu_pt : top (U : Set P) u_pt ∈ hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : U => ρ' (top (U : Set P) q)) u_pt := by
    cases s
    · have : (1 : ℝ) < 1 / 2 := hu_pt.1.2; linarith
    · have hsm_u : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (fun q : U => ρ' (top (U : Set P) q)) u_pt :=
        hρ'_sm.contMDiffAt.comp u_pt (top_smooth_map u_pt)
      have hv0 : vdist U .top (top (U : Set P) u_pt) = 0 := sub_self 1
      have hnorm : ‖e u_pt.val - c₀‖ ^ 2 = r ^ 2 := by
        have hu1 : u (top (U : Set P) u_pt) = 1 := hu_pt.2
        dsimp only [u] at hu1; rw [hv0] at hu1
        have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
        nlinarith [mul_inv_cancel₀ hsq]
      let v := e u_pt.val - c₀
      have hue_VE : e u_pt.val ∈ V_E :=
        ⟨e.map_source hu_pt.1.1.1, by rw [e.left_inv hu_pt.1.1.1]; exact hu_pt.1.1⟩
      let γU : ℝ → U := fun τ =>
        if h : e u_pt.val + τ • v ∈ V_E then ⟨e.symm (e u_pt.val + τ • v), h.2.2⟩ else u_pt
      have hγU0 : γU 0 = u_pt := by
        apply Subtype.ext; dsimp only [γU]
        have h0 : e u_pt.val + (0 : ℝ) • v ∈ V_E := by simpa using hue_VE
        rw [dite_eq_left h0, zero_smul, add_zero, e.left_inv hu_pt.1.1.1]
      have hlin_cont : Continuous (fun τ : ℝ => e u_pt.val + τ • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev_VE : ∀ᶠ τ in 𝓝 (0 : ℝ), e u_pt.val + τ • v ∈ V_E :=
        hlin_cont.continuousAt.eventually (hVE_open.mem_nhds (by simpa using hue_VE))
      have hγU_val_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ (fun τ => (γU τ).val) 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ (fun τ : ℝ => e.symm (e u_pt.val + τ • v)) 0 :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := p₀)).contMDiffAt
            (e.open_target.mem_nhds (by simpa using hue_VE.1))).comp 0
            ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)
        exact h1.congr_of_eventuallyEq (hev_VE.mono fun τ hτ => by
          dsimp only [γU]; rw [dite_eq_left hτ])
      have hγU_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γU 0 :=
        contMDiffAt_to_opens (continuous_induced_rng.2 hγU_val_sm.continuousAt) hγU_val_sm
      have hev_fn : ((fun q : U => ρ' (top (U : Set P) q)) ∘ γU) =ᶠ[𝓝 (0 : ℝ)]
          fun τ => N.c + (2 * τ + τ ^ 2) := by
        have hev_g : ∀ᶠ τ in 𝓝 (0 : ℝ), ρ' (top (U : Set P) (γU τ)) = g (top (U : Set P) (γU τ)) :=
          (top (U : Set P)).continuous.continuousAt.comp hγU_sm.continuousAt |>.eventually
            (by rw [Function.comp_apply, hγU0]; exact hρ'_eq_g _ hu_pt)
        filter_upwards [hev_VE, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (top (U : Set P) (γU τ)) = _
        rw [hgτ]; dsimp only [g, u, γU]; rw [dite_eq_left hτ]
        have hv_q : vdist U .top (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), hτ.2.2⟩) = 0 := sub_self 1
        have hvec : e (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), hτ.2.2⟩).val.1 - c₀ = (1 + τ) • v := by
          change e (e.symm (e u_pt.val + τ • v)) - c₀ = (1 + τ) • v
          rw [e.right_inv hτ.1]; dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
        field_simp [hsq]; ring
      have hd : HasDerivAt ((fun q : U => ρ' (top (U : Set P) q)) ∘ γU) 2 0 := by
        have hd0 : HasDerivAt (fun τ : ℝ => N.c + (2 * τ + τ ^ 2)) 2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.add ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add N.c
        exact hd0.congr_of_eventuallyEq hev_fn
      exact not_critical_of_curve hsm_u hγU0 hγU_sm hd (by norm_num)
  have hamb_reg_hemi {x : W U} (hx : x ∈ hemiPocket) : ¬ Morse.IsCriticalPointAt nativeModel ρ' x := by
    by_cases hv0 : vdist U s x = 0
    · cases s
      · have hlev0 : level U x = 0 := hv0
        have hx_bot : bottom (U : Set P) x.val.1 = x := Subtype.ext (Prod.ext rfl (Subtype.ext hlev0.symm))
        intro hcrit; apply hbot_reg_hemi (hx_bot.symm ▸ hx)
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ bottom (U : Set P)) x.val.1 = 0
        rw [mfderiv_comp x.val.1 (hx_bot.symm ▸ hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((bottom_smooth_map x.val.1).mdifferentiableAt (by simp)), hx_bot,
          show mfderiv nativeModel 𝓘(ℝ) ρ' x = 0 from hcrit, ContinuousLinearMap.zero_comp]
      · have hlev1 : level U x = 1 := by change 1 - level U x = 0 at hv0; linarith
        let u_pt : U := ⟨x.val.1, hx.1.1.2⟩
        have hx_top : top (U : Set P) u_pt = x := Subtype.ext (Prod.ext rfl (Subtype.ext hlev1.symm))
        intro hcrit; apply htop_reg_hemi (hx_top.symm ▸ hx)
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ top (U : Set P)) u_pt = 0
        rw [mfderiv_comp u_pt (hx_top.symm ▸ hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((top_smooth_map u_pt).mdifferentiableAt (by simp)), hx_top,
          show mfderiv nativeModel 𝓘(ℝ) ρ' x = 0 from hcrit, ContinuousLinearMap.zero_comp]
    · have hv_pos : 0 < vdist U s x := lt_of_le_of_ne (vdist_nonneg s x) (Ne.symm hv0)
      have hv_lt : vdist U s x < 1 / 2 := hx.1.2
      have ha₀ : level U x ∈ Ioo (0 : ℝ) 1 := by
        cases s
        · exact ⟨hv_pos, hv_lt.trans (by norm_num)⟩
        · change 0 < 1 - level U x at hv_pos; change 1 - level U x < 1 / 2 at hv_lt
          exact ⟨by linarith, by linarith⟩
      let a₀ := level U x
      let δ := min (a₀ / 2) ((1 - a₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith [ha₀.1]) (by linarith [ha₀.2])
      let hfun : ℝ → ℝ := fun τ => a₀ + δ * τ / (1 + τ ^ 2)
      have hh_in (τ : ℝ) : hfun τ ∈ Ioo (0 : ℝ) 1 := by
        have habs : |τ| ≤ (1 + τ ^ 2) / 2 := by nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
        have hd_pos : 0 < 1 + τ ^ 2 := by positivity
        have hdiv : |δ * τ / (1 + τ ^ 2)| ≤ δ / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
          nlinarith
        rw [abs_le] at hdiv
        have h1 : δ ≤ a₀ / 2 := min_le_left _ _
        have h2 : δ ≤ (1 - a₀) / 2 := min_le_right _ _
        exact ⟨by dsimp [hfun]; linarith, by dsimp [hfun]; linarith⟩
      have hh_sm : ContDiff ℝ ∞ hfun :=
        contDiff_const.add ((contDiff_const.mul contDiff_id).div
          (contDiff_const.add (contDiff_id.pow 2)) fun τ => by positivity)
      let hI : ℝ → unitInterval := fun τ => ⟨hfun τ, (hh_in τ).1.le, (hh_in τ).2.le⟩
      have hhI_sm : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ hI :=
        contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hh_sm.continuous.subtype_mk _, hh_sm.contMDiff⟩
      let γW : ℝ → W U := fun τ => ⟨(x.val.1, hI τ), Or.inl (hh_in τ).2⟩
      have hγW0 : γW 0 = x := Subtype.ext (Prod.ext rfl (Subtype.ext (by dsimp [hI, hfun]; ring)))
      have hγW_sm : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γW 0 :=
        contMDiffAt_to_opens ((continuous_const.prodMk hhI_sm.continuous).subtype_mk _).continuousAt
          (contMDiffAt_const.prodMk (hhI_sm 0))
      have hh_deriv : HasDerivAt hfun δ 0 := by
        have hd1 : HasDerivAt (fun τ : ℝ => δ * τ) δ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul δ
        have hd2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) 0 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).pow 2 |>.const_add 1
        simpa using (hd1.div hd2 (by norm_num)).const_add a₀
      have hev_g : (ρ' ∘ γW) =ᶠ[𝓝 (0 : ℝ)] (g ∘ γW) :=
        hγW_sm.continuousAt.eventually (by rw [hγW0]; exact hρ'_eq_g x hx)
      let σ : ℝ := H1.Handle.Side.casesOn s 1 (-1)
      have hσ_ne : σ ≠ 0 := by cases s <;> norm_num [σ]
      have hv_γ (τ : ℝ) : vdist U s (γW τ) = H1.Handle.Side.casesOn s (hfun τ) (1 - hfun τ) := by
        cases s <;> rfl
      have hv_deriv : HasDerivAt (fun τ => vdist U s (γW τ)) (σ * δ) 0 := by
        cases s
        · simpa [σ, hv_γ] using hh_deriv
        · simpa [σ, hv_γ] using hh_deriv.const_sub 1
      have hg_eq : (g ∘ γW) = fun τ =>
          N.c + ((r ^ 2)⁻¹ * (‖e x.val.1 - c₀‖ ^ 2 + (vdist U s (γW τ)) ^ 2) - 1) := rfl
      have hd_g : HasDerivAt (g ∘ γW) ((r ^ 2)⁻¹ * (2 * vdist U s x * (σ * δ))) 0 := by
        rw [hg_eq]
        have hd_sq : HasDerivAt (fun τ => (vdist U s (γW τ)) ^ 2) (2 * vdist U s (γW 0) * (σ * δ)) 0 := by
          simpa [pow_one] using hv_deriv.pow 2
        rw [hγW0] at hd_sq
        simpa [zero_add] using (((hd_sq.const_add (‖e x.val.1 - c₀‖ ^ 2)).const_mul (r ^ 2)⁻¹).sub_const 1).const_add N.c
      have hd_ne : (r ^ 2)⁻¹ * (2 * vdist U s x * (σ * δ)) ≠ 0 :=
        mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hr.ne'))
          (mul_ne_zero (mul_ne_zero two_ne_zero hv_pos.ne') (mul_ne_zero hσ_ne hδ.ne'))
      exact not_critical_of_curve hρ'_sm.contMDiffAt hγW0 hγW_sm (hd_g.congr_of_eventuallyEq hev_g.symm) hd_ne
  let neatNew : H1.NeatFrontier U (A \ openPocket) :=
    { ρ := ρ'
      c := N.c
      smooth := hρ'_sm
      eq := hnew_eq
      regular := fun x hx => by
        rcases (hlevel_iff x).1 hx with hN0 | hhm
        · have hxCB : x ∉ closedBall4 := fun h => (hN_int x h).ne' hN0
          exact fun hc => N.regular x hN0
            ((H1I1.critical_congr nativeModel (Filter.eventually_of_mem
              (hCB4_comp.isClosed.isOpen_compl.mem_nhds hxCB) fun y hy => hρ'_off_CB4 y hy)).1 hc)
        · exact hamb_reg_hemi hhm
      bottom_regular := fun p hp => by
        rcases (hlevel_iff _).1 hp with hN0 | hhm
        · have hxCB : bottom (U : Set P) p ∉ closedBall4 := fun h => (hN_int _ h).ne' hN0
          have hloc : (fun q : P => ρ' (bottom (U : Set P) q)) =ᶠ[𝓝 p] fun q => N.ρ (bottom (U : Set P) q) :=
            (Filter.eventually_of_mem (hCB4_comp.isClosed.isOpen_compl.mem_nhds hxCB)
              fun y hy => hρ'_off_CB4 y hy).comp_tendsto ((bottom (U : Set P)).continuous.tendsto p)
          exact fun hc => N.bottom_regular p hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4) hloc).1 hc)
        · exact hbot_reg_hemi hhm
      top_regular := fun u_pt hu_pt => by
        rcases (hlevel_iff _).1 hu_pt with hN0 | hhm
        · have hxCB : top (U : Set P) u_pt ∉ closedBall4 := fun h => (hN_int _ h).ne' hN0
          have hloc : (fun q : U => ρ' (top (U : Set P) q)) =ᶠ[𝓝 u_pt] fun q => N.ρ (top (U : Set P) q) :=
            (Filter.eventually_of_mem (hCB4_comp.isClosed.isOpen_compl.mem_nhds hxCB)
              fun y hy => hρ'_off_CB4 y hy).comp_tendsto ((top (U : Set P)).continuous.tendsto u_pt)
          exact fun hc => N.top_regular u_pt hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4) hloc).1 hc)
        · exact htop_reg_hemi hhm }
  have hfr_eq : frontier (A \ openPocket) = frontier A ∪ hemiPocket := by
    rw [H1.neatLevelTarget_holds U (A \ openPocket) neatNew, H1.neatLevelTarget_holds U A N]
    ext x; exact hlevel_iff x
  have hfr_disj : Disjoint (frontier A) hemiPocket :=
    disjoint_left.2 fun x hxA hhm => hxA.2 ((hclosed_OG ⟨hhm.1, hhm.2.le⟩).1)
  refine ⟨
    { closedPocket := closedPocket
      openPocket := openPocket
      hemiPocket := hemiPocket
      closed_isCompact := hclosed_comp
      open_isOpen := hopen_isOpen
      hemi_isCompact := hhemi_comp
      open_sub_closed := fun x hx => ⟨hx.1, hx.2.le⟩
      hemi_sub_closed := fun x hx => ⟨hx.1, hx.2.le⟩
      hemi_eq_diff := by
        ext x; exact ⟨fun ⟨⟨hxG, hle⟩, hn⟩ => ⟨hxG, le_antisymm hle (not_lt.1 fun hlt => hn ⟨hxG, hlt⟩)⟩,
          fun ⟨hxG, heq⟩ => ⟨⟨hxG, heq.le⟩, fun h => heq.not_lt h.2⟩⟩
      in_interior := fun x hx => (hclosed_OG hx).1
      in_band := fun x hx => (hclosed_OG hx).2
      off_otherSide := hoff_other
      embHomeo := embHomeo
      emb_hemi_iff := fun q => by
        have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
        change embRaw q ∈ hemiPocket ↔ q.val ∈ Hemi4
        exact ⟨fun h => ⟨rd.2.2.2.symm.trans h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans h.1⟩⟩
      emb_open_iff := fun q => by
        have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
        change embRaw q ∈ openPocket ↔ q.val ∈ Half5Open
        exact ⟨fun h => ⟨rd.2.2.2.symm.trans_lt h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans_lt h.1⟩⟩
      emb_side_iff := fun q => by
        have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
        change embRaw q ∈ sideSet U s ↔ q.val.2 = 0
        cases s
        · constructor
          · rintro ⟨p', hp'⟩
            have h0 : vdist U .bottom (embRaw q) = 0 := by rw [← hp']; rfl
            rw [rd.2.2.1] at h0; exact (mul_eq_zero.1 h0).resolve_left hr.ne'
          · intro h0
            refine ⟨(embRaw q).val.1, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
            change 0 = level U (embRaw q)
            have hv := rd.2.2.1; rw [h0, mul_zero] at hv; exact hv.symm
        · constructor
          · rintro ⟨u', hu'⟩
            have h0 : vdist U .top (embRaw q) = 0 := by rw [← hu']; exact sub_self 1
            rw [rd.2.2.1] at h0; exact (mul_eq_zero.1 h0).resolve_left hr.ne'
          · intro h0
            refine ⟨⟨(embRaw q).val.1, rd.1.1.2⟩, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
            change 1 = level U (embRaw q)
            have hv := rd.2.2.1; rw [h0, mul_zero] at hv
            change 1 - level U (embRaw q) = 0 at hv; linarith
      neatNew := neatNew
      frontier_eq := hfr_eq
      frontier_disjoint := hfr_disj }⟩

end AmbientPocket
end Poincare4D.H2N
