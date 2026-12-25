import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadAssembly5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! # N8: vertical collars and cap spread
The additional condition is on the original field, not on its trajectories after extension.
We reuse the actual cutoff construction from the frozen assembly rather than choosing an
arbitrary witness of the weaker ascent-field existence theorem.
-/

set_option autoImplicit false
noncomputable section
namespace N8Private
open private extBot extTop isOpen_extBot isOpen_extTop extInt_of_FExt_Ioo from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D
private abbrev bot := @extBot
private abbrev top := @extTop
private abbrev openBot := @isOpen_extBot
private abbrev openTop := @isOpen_extTop
private abbrev intOfHeight := @extInt_of_FExt_Ioo
end N8Private

namespace Poincare4DModern.Outer.BoundedSpreadAssembly
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

-- These are implementation lemmas of the frozen modules. Local access is deliberate:
-- no change to their visibility, definitions, or compiled interfaces is required.
open private exists_cap_ascent_field_5d
  chartVec_chartAt_self_cast_5d extInt_of_FExt_Ioo from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D
open private bsCurve_hasDerivAt_comp bsCurve_monotoneOn from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCobordism5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Exact verticality (in the common product tangent coordinates) on the interior collars.
This stronger, unit-speed version of positive vertical collinearity suffices for N8. -/
structure BoundedSpreadVerticalCollar5D (S : BoundedSpreadPure23Data5D hU D eU δ)
    extends BoundedSpreadPure23Collar5D S where
  X_vertical : ∀ w : CappedInterior U, w.1 ∈ V₀ ∪ V₁ →
    tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w) =
      EuclideanSpace.single (4 : Fin 5) (1 : ℝ)

/-- Glue using the existing partition-of-unity construction. Exact verticality makes the
cutoff invisible on the interior; on the caps the field is vertical. -/
theorem exists_verticalCollar_ascent_field_5d
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadVerticalCollar5D S) :
    letI := CappedExt.chartedSpace hU
    letI := CappedExt.isManifold hU
    ∃ X : SmoothVectorField 5 (CappedExt U),
      (∀ z, 0 ≤ X.lieDeriv (FExt S C.toBoundedSpreadPure23Collar5D) z) ∧
      (∀ z, 0 < X.lieDeriv (FExt S C.toBoundedSpreadPure23Collar5D) z ↔
        ¬ IsCriticalPt 5 (FExt S C.toBoundedSpreadPure23Collar5D) z) ∧
      (∀ z : CappedExt U, z.val.2 ≤ 0 ∨ 1 ≤ z.val.2 → X.lieDeriv (rExt S) z = 0) ∧
      (∀ w : CappedInterior U,
        tangentSpaceCastModel (𝓘(ℝ, Euc5)) (CappedExt.iotaInt U w)
          (X.toFun (CappedExt.iotaInt U w)) =
        tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w)) := by
  classical
  letI := CappedExt.chartedSpace hU
  letI := CappedExt.isManifold hU
  let C₀ := C.toBoundedSpreadPure23Collar5D
  let _ : SigmaCompactSpace (CappedExt U) := CappedExt.sigmaCompactSpace hU
  let V : Bool → Set (CappedExt U) := fun b =>
    if b then N8Private.bot S C₀ ∪ N8Private.top S C₀ else extInt U
  have hV : ∀ b, IsOpen (V b) := fun b => by
    cases b
    · exact isOpen_extInt U
    · exact (N8Private.openBot S C₀).union (N8Private.openTop S C₀)
  have hcov : univ ⊆ ⋃ b, V b := fun z _ => by
    by_cases h0 : z.val.2 ≤ 0
    · exact mem_iUnion.mpr ⟨true, Or.inl (Or.inl h0)⟩
    · by_cases h1 : z.val.2 < 1
      · exact mem_iUnion.mpr ⟨false, ⟨lt_of_not_ge h0, h1⟩⟩
      · exact mem_iUnion.mpr ⟨true, Or.inr (Or.inl (le_of_not_gt h1))⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc5))
    (M := CappedExt U) isClosed_univ V hV hcov
  have hsum (z : CappedExt U) : ρ true z + ρ false z = 1 := by
    have h := ρ.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h
  have hvals (z : CappedExt U) : ρ false z ∈ Icc (0 : ℝ) 1 :=
    ⟨ρ.nonneg false z, by linarith [hsum z, ρ.nonneg true z]⟩
  have hsub : tsupport (ρ false) ⊆ extInt U := hρ false
  have hcol (z : CappedExt U) (hz : ρ false z ≠ 1) : z ∈ N8Private.bot S C₀ ∪ N8Private.top S C₀ := by
    by_contra hno
    have hz0 : ρ true z = 0 := image_eq_zero_of_notMem_tsupport fun h => hno (hρ true h)
    exact hz (by linarith [hsum z])
  obtain ⟨X, hnn, hpos, _, _, hmix, hzero⟩ :=
    exists_cap_ascent_field_5d S C₀ (ρ false) (ρ false).contMDiff hvals hsub hcol
  refine ⟨X, hnn, hpos, ?_, ?_⟩
  · intro z hz
    have hno : z ∉ extInt U := fun hz' => hz.elim (not_le_of_gt hz'.1) (not_le_of_gt hz'.2)
    have hρz : ρ false z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hno (hsub h))
    have hv := (verticalExtVF_zero_radius_and_pos_height S C₀ z hz).1
    unfold SmoothVectorField.lieDeriv at hv ⊢
    rw [hzero z hρz]
    exact hv
  · intro w
    let z := CappedExt.iotaInt U w
    have hi : z ∈ extInt U := w.2
    have hm := hmix z hi
    rw [show CappedExt.iotaIntInv U z hi = w from CappedExt.iotaIntInv_iotaInt U w] at hm
    change tangentSpaceCastModel (𝓘(ℝ, Euc5)) z (X.toFun z) = _
    rw [hm, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    by_cases hq : ρ false z = 1
    · simp [hq]
    · have hw : w.1 ∈ C.V₀ ∪ C.V₁ := by
        rcases hcol z hq with h | h
        · rcases h with h | ⟨h, hw⟩
          · exact False.elim (not_le_of_gt hi.1 h)
          · exact Or.inl (by rwa [CappedExt.iotaIntInv_iotaInt] at hw)
        · rcases h with h | ⟨h, hw⟩
          · exact False.elim (not_le_of_gt hi.2 h)
          · exact Or.inr (by rwa [CappedExt.iotaIntInv_iotaInt] at hw)
      rw [C.X_vertical w hw]
      change (1 - ρ false z) • (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) +
        ρ false z • (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = _
      rw [← add_smul, sub_add_cancel, one_smul]

/-- Pull a positive-collinear curve back to the interior, on any closed subinterval
lying wholly in the open interior. The product charts identify the two tangent coordinates. -/
private theorem interior_curve_spread
    (S : BoundedSpreadPure23Data5D hU D eU δ)
    (X : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      SmoothVectorField 5 (CappedExt U))
    (hX : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      ∀ w : CappedInterior U,
       tangentSpaceCastModel (𝓘(ℝ, Euc5)) (CappedExt.iotaInt U w) (X.toFun (CappedExt.iotaInt U w)) =
       tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w))
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → CappedExt U)
    (hγ : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      IsPosCollinearCurveBS X γ a b)
    (hi : ∀ t ∈ Icc a b, γ t ∈ extInt U) :
    |rExt S (γ b) - rExt S (γ a)| ≤ S.R_spread := by
  classical
  letI := CappedExt.chartedSpace hU
  letI := CappedExt.isManifold hU
  let f : CappedExt U → CappedInterior U := fun z =>
    if h : z ∈ extInt U then CappedExt.iotaIntInv U z h
    else CappedExt.iotaIntInv U (γ a) (hi a ⟨le_rfl, hab⟩)
  have hf (z : CappedExt U) (hz : z ∈ extInt U) : f z = CappedExt.iotaIntInv U z hz := dif_pos hz
  let η := f ∘ γ
  have hηeq (t : ℝ) (ht : γ t ∈ extInt U) : CappedExt.iotaInt U (η t) = γ t := by
    change CappedExt.iotaInt U (f (γ t)) = _
    rw [hf _ ht]
    exact CappedExt.iotaInt_iotaIntInv U (γ t) ht
  have hηcont : ContinuousOn η (Icc a b) := by
    intro t ht
    exact ((CappedExt.contMDiffAt_iotaIntInv hU f (γ t) (hi t ht) hf).continuousAt.comp_continuousWithinAt (hγ.1 t ht))
  have hcurve : IsPosCollinearCurveBS S.X_self η a b := by
    refine ⟨hηcont, fun t ht => ?_⟩
    have hti := hi t (Ioo_subset_Icc_self ht)
    obtain ⟨c, hc, hd⟩ := hγ.2 t ht
    let eE := chartAt Euc5 (γ t)
    let eI := chartAt Euc5 (η t)
    have heE := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ t)
    have heI := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (η t)
    have hE := hd eE heE (mem_chart_source Euc5 (γ t))
    have hcv : chartVec eE X.toFun (eE (γ t)) = chartVec eI S.X_self.toFun (eI (η t)) := by
      rw [chartVec_chartAt_self_cast_5d, chartVec_chartAt_self_cast_5d]
      have h := hX (η t)
      rw [hηeq t hti] at h
      exact h
    rw [hcv] at hE
    have hγat : ContinuousAt γ t :=
      (hγ.1.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hηat : ContinuousAt η t :=
      (hηcont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hlocal : (fun u => eI (η u)) =ᶠ[𝓝 t] fun u => eE (γ u) := by
      filter_upwards [hγat.eventually ((isOpen_extInt U).mem_nhds hti)] with u hu
      change eI (f (γ u)) = eE (γ u)
      rw [hf _ hu]
      change mkCappedInteriorChart U (chartAt Euc4 (η t).1.1.1)
        (CappedExt.iotaIntInv U (γ u) hu) = _
      rw [show eE = CappedExt.mkLoChart U (chartAt Euc4 (γ t).val.1) from by
        change (if (γ t).val.2 < 1 then _ else _) = _
        rw [if_pos hti.2]]
      have hbase : (η t).1.1.1 = (γ t).val.1 := by
        change (f (γ t)).1.1.1 = _; rw [hf _ hti]; rfl
      rw [hbase]; rfl
    have hI := hE.congr_of_eventuallyEq hlocal
    refine ⟨c, hc, fun e he hsrc => ?_⟩
    have hsI : η t ∈ eI.source := mem_chart_source Euc5 _
    have htI := eI.map_source hsI
    have htrans := SmoothVectorField.chartVec_change S.X_self.toFun heI he htI
      (by rwa [eI.left_inv hsI])
    rw [eI.left_inv hsI] at htrans
    have hdtrans : HasFDerivAt (e ∘ eI.symm) (fderiv ℝ (e ∘ eI.symm) (eI (η t))) (eI (η t)) := by
      have hopen : IsOpen (eI.target ∩ eI.symm ⁻¹' e.source) :=
        eI.continuousOn_symm.isOpen_inter_preimage eI.open_target e.open_source
      have hsm : ContDiffOn ℝ ∞ (e ∘ eI.symm) (eI.target ∩ eI.symm ⁻¹' e.source) :=
        (ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas heI).mono inter_subset_left) (fun _ h => h.2)))
      exact ((hsm.contDiffAt (hopen.mem_nhds ⟨htI, by change eI.symm (eI (η t)) ∈ e.source; rwa [eI.left_inv hsI]⟩)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hdtrans.comp_hasDerivAt t hI
    rw [map_smul, ← htrans] at hcomp
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hηat.eventually (eI.open_source.mem_nhds hsI)] with u hu
    simp only [Function.comp_apply, eI.left_inv hu]
  have hb := S.X_self_spread a b hab η hcurve
  rwa [← rExt_iotaInt S (η b), ← rExt_iotaInt S (η a),
    hηeq b (hi b ⟨hab, le_rfl⟩), hηeq a (hi a ⟨le_rfl, hab⟩)] at hb

/-- Pure interval fact: once the height enters the middle band it cannot return to
the lower cap. Extend the interior spread bound to the two limiting times by
continuity. No extra radius allowance is spent on either cap. -/
private theorem spread_of_monotone_band {f r : ℝ → ℝ} {a b l h R : ℝ}
    (hab : a ≤ b) (hlh : l < h) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hm : MonotoneOn f (Icc a b))
    (hcap : ∀ s t, a ≤ s → t ≤ b → s ≤ t →
      (∀ u ∈ Ioo s t, f u ≤ l ∨ h ≤ f u) → r t = r s)
    (hint : ∀ s t, a ≤ s → t ≤ b → s ≤ t →
      (∀ u ∈ Icc s t, l < f u ∧ f u < h) → |r t - r s| ≤ R) :
    |r b - r a| ≤ R := by
  by_cases hlo : f b ≤ l
  · rw [hcap a b le_rfl le_rfl hab (fun u hu => Or.inl
      ((hm (Ioo_subset_Icc_self hu) ⟨hab, le_rfl⟩ hu.2.le).trans hlo)), sub_self, abs_zero]
    exact hR
  by_cases hhi : h ≤ f a
  · rw [hcap a b le_rfl le_rfl hab (fun u hu => Or.inr
      (hhi.trans (hm ⟨le_rfl, hab⟩ (Ioo_subset_Icc_self hu) hu.1.le))), sub_self, abs_zero]
    exact hR
  let L := {u ∈ Icc a b | f u ≤ l}
  let H := {u ∈ Icc a b | h ≤ f u}
  have hL : IsCompact L := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hf continuousOn_const) (fun _ hx => hx.1)
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hf) (fun _ hx => hx.1)
  obtain ⟨c, hc, hrc, hcl, hcL⟩ : ∃ c ∈ Icc a b, r c = r a ∧
      (∀ u ∈ Ioo c b, l < f u) ∧ (c = a ∨ f c ≤ l) := by
    by_cases hn : L.Nonempty
    · obtain ⟨c, hc, hcmax⟩ := hL.exists_isMaxOn hn continuousOn_id
      refine ⟨c, hc.1, hcap a c le_rfl hc.1.2 hc.1.1 ?_, ?_, Or.inr hc.2⟩
      · intro u hu
        exact Or.inl ((hm ⟨hu.1.le, hu.2.le.trans hc.1.2⟩ hc.1 hu.2.le).trans hc.2)
      · intro u hu
        exact lt_of_not_ge (fun hul => hu.1.not_ge (hcmax ⟨⟨hc.1.1.trans hu.1.le, hu.2.le⟩, hul⟩))
    · exact ⟨a, ⟨le_rfl, hab⟩, rfl,
        fun u hu => lt_of_not_ge (fun hul => hn ⟨u, Ioo_subset_Icc_self hu, hul⟩), Or.inl rfl⟩
  obtain ⟨d, hd, hrd, hdh, hdH⟩ : ∃ d ∈ Icc a b, r b = r d ∧
      (∀ u ∈ Ioo a d, f u < h) ∧ (d = b ∨ h ≤ f d) := by
    by_cases hn : H.Nonempty
    · obtain ⟨d, hd, hdmin⟩ := hH.exists_isMinOn hn continuousOn_id
      refine ⟨d, hd.1, hcap d b hd.1.1 le_rfl hd.1.2 ?_, ?_, Or.inr hd.2⟩
      · intro u hu
        exact Or.inr (hd.2.trans (hm hd.1 ⟨hd.1.1.trans hu.1.le, hu.2.le⟩ hu.1.le))
      · intro u hu
        exact lt_of_not_ge (fun huh => hu.2.not_ge (hdmin ⟨⟨hu.1.le, hu.2.le.trans hd.1.2⟩, huh⟩))
    · exact ⟨b, ⟨hab, le_rfl⟩, rfl,
        fun u hu => lt_of_not_ge (fun huh => hn ⟨u, Ioo_subset_Icc_self hu, huh⟩), Or.inl rfl⟩
  have hcd : c ≤ d := by
    rcases hcL with rfl | hcL
    · exact hd.1
    rcases hdH with rfl | hdH
    · exact hc.2
    by_contra! hh
    exact (not_le_of_gt hlh) (hdH.trans ((hm hd hc hh.le).trans hcL))
  rw [← hrc, hrd]
  rcases eq_or_lt_of_le hcd with rfl | hcd
  · simpa using hR
  have hsub : Ioo c d ⊆ Icc a b := fun u hu => ⟨hc.1.trans hu.1.le, hu.2.le.trans hd.2⟩
  have hpair : ∀ s ∈ Ioo c d, ∀ t ∈ Ioo c d, |r t - r s| ≤ R := by
    have hfmid (u : ℝ) (hu : u ∈ Ioo c d) : l < f u ∧ f u < h :=
      ⟨hcl u ⟨hu.1, hu.2.trans_le hd.2⟩, hdh u ⟨hc.1.trans_lt hu.1, hu.2⟩⟩
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hint s t (hsub hs).1 (hsub ht).2 hst
        (fun u hu => hfmid u ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩)
    · rw [abs_sub_comm]
      exact hint t s (hsub ht).1 (hsub hs).2 hts
        (fun u hu => hfmid u ⟨ht.1.trans_le hu.1, hu.2.trans_lt hs.2⟩)
  have hccl : c ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact ⟨le_rfl, hcd.le⟩
  have hdcl : d ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact ⟨hcd.le, le_rfl⟩
  have hpair' : ∀ s ∈ Ioo c d, |r d - r s| ≤ R := by
    intro s hs
    exact ContinuousWithinAt.closure_le hdcl
      (((hr d hd).mono hsub).sub continuousWithinAt_const).abs continuousWithinAt_const
      (hpair s hs)
  exact ContinuousWithinAt.closure_le hccl
    (continuousWithinAt_const.sub ((hr c hc).mono hsub)).abs continuousWithinAt_const hpair'

/-- N8: there exists an extended ascent field with the *same* uniform spread
constant as the original interior field. The existential binds the actual
field obtained by the cutoff construction, not an arbitrary ascent field. -/
theorem extendedField_spread
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadVerticalCollar5D S) :
    letI := CappedExt.chartedSpace hU
    letI := CappedExt.isManifold hU
    ∃ X : SmoothVectorField 5 (CappedExt U),
      (∀ z, 0 ≤ X.lieDeriv (FExt S C.toBoundedSpreadPure23Collar5D) z) ∧
      (∀ z, 0 < X.lieDeriv (FExt S C.toBoundedSpreadPure23Collar5D) z ↔
        ¬ IsCriticalPt 5 (FExt S C.toBoundedSpreadPure23Collar5D) z) ∧
      (∀ s t, s ≤ t → ∀ γ : ℝ → CappedExt U, IsPosCollinearCurveBS X γ s t →
        |rExt S (γ t) - rExt S (γ s)| ≤ S.R_spread) := by
  letI := CappedExt.chartedSpace hU
  letI := CappedExt.isManifold hU
  obtain ⟨X, hnn, hpos, hcap, hX⟩ := exists_verticalCollar_ascent_field_5d S C
  refine ⟨X, hnn, hpos, ?_⟩
  intro a b hab γ hγ
  let C₀ := C.toBoundedSpreadPure23Collar5D
  have hsm := contMDiff_rExt_and_FExt S C₀
  have hm := bsCurve_monotoneOn hγ hsm.2 hnn
  refine spread_of_monotone_band hab (show (-1 / 2 : ℝ) < 11 / 2 by norm_num)
    S.R_spread_pos.le (hsm.2.continuous.comp_continuousOn hγ.1)
    (hsm.1.continuous.comp_continuousOn hγ.1) hm ?_ ?_
  · intro s t hs ht hst hout
    have hc : ContinuousOn (rExt S ∘ γ) (Icc s t) :=
      (hsm.1.continuous.comp_continuousOn hγ.1).mono (Icc_subset_Icc hs ht)
    have hz : ∀ u ∈ Ioo s t, HasDerivAt (rExt S ∘ γ) 0 u := by
      intro u hu
      have hu' : u ∈ Ioo a b := ⟨hs.trans_lt hu.1, hu.2.trans_le ht⟩
      obtain ⟨c, hc, hder⟩ := bsCurve_hasDerivAt_comp hγ hsm.1 hu'
      have hz : (γ u).val.2 ≤ 0 ∨ 1 ≤ (γ u).val.2 := by
        by_contra! hnot
        have hi : 0 < (γ u).val.2 ∧ (γ u).val.2 < 1 := hnot
        have hF := S.F_self_int_bounds (CappedExt.iotaIntInv U (γ u) hi)
        rw [← FExt_iotaInt S C₀, show CappedExt.iotaInt U (CappedExt.iotaIntInv U (γ u) hi) = γ u from CappedExt.iotaInt_iotaIntInv U (γ u) hi] at hF
        rcases hout u hu with hl | hh
        · change FExt S C₀ (γ u) ≤ -1 / 2 at hl
          linarith [hF.1]
        · change 11 / 2 ≤ FExt S C₀ (γ u) at hh
          linarith [hF.2]
      rw [hcap _ hz, mul_zero] at hder
      exact hder
    have hmono : MonotoneOn (rExt S ∘ γ) (Icc s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s t) hc
      · intro u hu; rw [interior_Icc] at hu; exact (hz u hu).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu; rw [(hz u hu).deriv]
    have hanti : AntitoneOn (rExt S ∘ γ) (Icc s t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hc
      · intro u hu; rw [interior_Icc] at hu; exact (hz u hu).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu; rw [(hz u hu).deriv]
    exact le_antisymm (hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst) (hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst)
  · intro s t hs ht hst hi
    exact interior_curve_spread S X hX hst γ
      ⟨hγ.1.mono (Icc_subset_Icc hs ht),
        fun u hu => hγ.2 u ⟨hs.trans_lt hu.1, hu.2.trans_le ht⟩⟩
      (fun u hu => N8Private.intOfHeight S C₀ (hi u hu).1 (hi u hu).2)

/-- Direct producer of the bounded-spread pure-2/3 cobordism package, with
L = S.R_spread. The geometric hypothesis still to be preserved by earlier
trading steps is the explicit unit vertical collar condition. -/
theorem exists_boundedSpreadCobordismPackage_of_verticalCollar_5d
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C : BoundedSpreadVerticalCollar5D S) :
    Nonempty (BoundedSpreadCobordismPackage5D S) := by
  obtain ⟨X, hnn, hpos, hspread⟩ := extendedField_spread S C
  exact exists_boundedSpreadCobordismPackage_of_extended_field_5d S
    C.toBoundedSpreadPure23Collar5D S.R_spread_pos.le X hspread hnn hpos

#print axioms exists_verticalCollar_ascent_field_5d
#print axioms interior_curve_spread
#print axioms spread_of_monotone_band
#print axioms extendedField_spread
#print axioms exists_boundedSpreadCobordismPackage_of_verticalCollar_5d
end Poincare4DModern.Outer.BoundedSpreadAssembly
