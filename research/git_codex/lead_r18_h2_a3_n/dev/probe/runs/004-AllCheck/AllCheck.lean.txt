import H2NSlabRolesR2
import H2NChamberFaceChartsR2
import H2NChamberGermR2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S DifferentialGeometry.Topology NativeRelativeCriticalSwap
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

-- ===== dev/probe/H2NFlowHelpersR2.lean =====
/-- Complete native flow with compact support is jointly continuous on all of `ℝ × W U`. -/
theorem nativeFlow_continuous {V : NativeField U} (F : NativeFlowFamily V)
    (hK : IsCompact (tsupport V)) : Continuous F.flow := by
  obtain ⟨δ,hδ,G,hG,hKG,hCG,_⟩ := F.uniformConfinement hK isOpen_univ (subset_univ _)
  have hstrip : ContinuousOn F.flow (Ioo (-δ) δ ×ˢ univ) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    by_cases hx : x ∈ G
    · exact (hCG.continuousAt (Filter.mem_of_superset ((isOpen_Ioo.prod hG).mem_nhds ⟨ht,hx⟩)
        (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))).continuousWithinAt
    · have hnt : x ∉ tsupport V := fun h => hx (hKG h)
      have hopen : IsOpen ((tsupport V)ᶜ) := isClosed_closure.isOpen_compl
      have h1 : ContinuousAt (fun p : ℝ × W U => p.2) (t,x) := continuous_snd.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod hopen).mem_nhds ⟨trivial,hnt⟩] with p hp
      exact (F.fixed p.2 hp.2 p.1).symm
  have hslice_small : ∀ s ∈ Ioo (-δ) δ, Continuous (fun x => F.flow (s,x)) := fun s hs =>
    continuous_iff_continuousAt.2 fun x =>
      (hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).comp
        (f := fun y : W U => (s,y)) (continuous_const.prodMk continuous_id).continuousAt
  have hslice : ∀ t : ℝ, Continuous (fun x => F.flow (t,x)) := fun t => by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t| / δ)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hs : t / (n + 1 : ℕ) ∈ Ioo (-δ) δ := by
      rw [mem_Ioo,← abs_lt,abs_div,abs_of_pos hn1,div_lt_iff₀ hn1]
      have h1 : |t| < n * δ := (div_lt_iff₀ hδ).1 hn
      push_cast; nlinarith [hδ]
    have hpow : ∀ k : ℕ, Continuous (fun x => F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x)) := by
      intro k; induction k with
      | zero =>
        have h0 : (fun x : W U => F.flow ((0 : ℕ) * (t / (n + 1 : ℕ)),x)) = id := by
          funext x; simp [F.zero]
        rw [h0]; exact continuous_id
      | succ k ih =>
        have hstep : (fun x => F.flow (((k + 1 : ℕ) : ℝ) * (t / (n + 1 : ℕ)),x)) =
            (fun y => F.flow (t / (n + 1 : ℕ),y)) ∘ (fun x => F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x)) := by
          funext x; change F.flow _ = F.flow (t / (n + 1 : ℕ),F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x))
          rw [← F.add]; congr 1; push_cast; ring
        rw [hstep]; exact (hslice_small _ hs).comp ih
    have h1 := hpow (n + 1)
    have heq : ((n + 1 : ℕ) : ℝ) * (t / ((n + 1 : ℕ) : ℝ)) = t := mul_div_cancel₀ t hn1.ne'
    rwa [heq] at h1
  rw [continuous_iff_continuousAt]; rintro ⟨t0,x0⟩
  have h0 : ContinuousAt F.flow (0,F.flow (t0,x0)) :=
    hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith,hδ⟩,trivial⟩)
  let g : ℝ × W U → ℝ × W U := fun p => (p.1 - t0,F.flow (t0,p.2))
  have hcomp : ContinuousAt g (t0,x0) :=
    ((continuous_fst.sub continuous_const).prodMk ((hslice t0).comp continuous_snd)).continuousAt
  have h0' : ContinuousAt F.flow (g (t0,x0)) := by simpa [g] using h0
  exact (h0'.comp hcomp).congr (.of_forall fun p => by
    change F.flow (p.1 - t0,F.flow (t0,p.2)) = F.flow (p.1,p.2); rw [← F.add,sub_add_cancel])

/-- Connectedness helper: if a continuous path on `Icc a b` starts inside `interior S` at `a`
and never hits `frontier S` on `Ico a b`, then it stays in `S` on all of `Icc a b`. -/
theorem path_stays_in_closed {S : Set (W U)} (hS : IsClosed S) {γ : ℝ → W U} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (hstart : γ a ∈ interior S) (hnofr : ∀ t ∈ Ico a b, γ t ∉ frontier S) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  have hopen_int : IsOpen (γ ⁻¹' interior S) := isOpen_interior.preimage hγ
  have hopen_ext : IsOpen (γ ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hγ
  have hcov : Ico a b ⊆ γ ⁻¹' interior S ∪ γ ⁻¹' Sᶜ := fun t ht => by
    by_cases hi : γ t ∈ interior S
    · exact Or.inl hi
    · refine Or.inr fun hmem => hnofr t ht ⟨subset_closure hmem,hi⟩
  have hIco : ∀ t ∈ Ico a b, γ t ∈ interior S := fun t ht => by
    rcases isPreconnected_Ico.subset_or_subset hopen_int hopen_ext
      (disjoint_left.2 fun s h1 h2 => h2 (interior_subset h1)) hcov with h1 | h2
    · exact h1 ht
    · exfalso; have ha : a ∈ Ico a b := ⟨le_rfl,lt_of_le_of_lt ht.1 ht.2⟩
      exact h2 ha (interior_subset hstart)
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le hab with rfl | hab'
    · exact interior_subset hstart
    · refine hS.mem_of_tendsto (b := 𝓝[<] t) (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hab'] with s hs
      exact interior_subset (hIco s ⟨hs.1.le,hs.2⟩)
  · exact interior_subset (hIco t ⟨ht.1,hlt⟩)

/-- `sSup` bootstrap helper for closed-set ray invariance. -/
theorem ray_stay {Kinv Sinv : Set (W U)} (hKc : IsClosed Kinv) (hS_int : Sinv ⊆ interior Kinv)
    (γ : ℝ → W U) (hγ : Continuous γ) (L : ℝ) (hL : 0 ≤ L) (h0 : γ 0 ∈ Sinv)
    (hstep : ∀ T ∈ Icc 0 L, (∀ s ∈ Icc 0 T, γ s ∈ Kinv) → γ T ∈ Sinv) :
    ∀ t ∈ Icc 0 L, γ t ∈ Kinv := by
  let E := {T : ℝ | T ∈ Icc 0 L ∧ ∀ s ∈ Icc 0 T, γ s ∈ Kinv}
  have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl,hL⟩,fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1; subst this; exact interior_subset (hS_int h0)⟩
  have hbdd : BddAbove E := ⟨L,fun _ h => h.1.2⟩
  let T0 := sSup E
  have hT0_mem : T0 ∈ Icc 0 L := ⟨le_csSup hbdd h0E,csSup_le ⟨0,h0E⟩ fun _ h => h.1.2⟩
  have hstay_T0 : ∀ s ∈ Icc 0 T0, γ s ∈ Kinv := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases eq_or_lt_of_le hT0_mem.1 with h0' | hpos
      · rw [← h0']; exact interior_subset (hS_int h0)
      · refine hKc.mem_of_tendsto (b := 𝓝[<] T0) (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
        obtain ⟨T',hT'E,huT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hu.2
        exact hT'E.2 u ⟨hu.1.le,huT'.le⟩
    · obtain ⟨T',hT'E,hsT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hlt
      exact hT'E.2 s ⟨hs.1,hsT'.le⟩
  have hT0_eq : T0 = L := by
    refine le_antisymm hT0_mem.2 ?_
    by_contra hlt; push Not at hlt
    have hT0_S : γ T0 ∈ interior Kinv := hS_int (hstep T0 hT0_mem hstay_T0)
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hγ) T0 hT0_S
    let T1 := min L (T0 + r / 2)
    have hT1E : T1 ∈ E := ⟨⟨le_min hL (by linarith [hT0_mem.1,hr]),min_le_left _ _⟩,fun s hs => by
      by_cases hle : s ≤ T0
      · exact hstay_T0 s ⟨hs.1,hle⟩
      · exact interior_subset (hball (by
          change |s - T0| < r; rw [abs_of_nonneg (by linarith)]; linarith [hs.2,min_le_right L (T0 + r / 2)]))⟩
    have hle : T1 ≤ T0 := le_csSup hbdd hT1E
    have hgt : T0 < T1 := lt_min hlt (by linarith)
    linarith
  rw [← hT0_eq]; exact hstay_T0

/-- Positive margin above a threshold on a compact complement. -/
theorem pos_margin_on {K A : Set (W U)} {f : W U → ℝ} {r : ℝ} (hK : IsCompact K) (hA : IsOpen A)
    (hf : Continuous f) (hgt : ∀ x ∈ K \ A, r < f x) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, f x ≤ r + ε → x ∈ A := by
  by_cases hne : (K \ A).Nonempty
  · obtain ⟨x0,hx0,hmin⟩ := (hK.diff hA).exists_isMinOn hne hf.continuousOn
    have h0 : r < f x0 := hgt x0 hx0
    refine ⟨(f x0 - r) / 2,by linarith,fun x hx hle => ?_⟩
    by_contra hna; have hle0 : f x0 ≤ f x := hmin ⟨hx,hna⟩; linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1,one_pos,fun x hx _ => ?_⟩
    by_contra hna; exact (hne.subset ⟨hx,hna⟩ : x ∈ (∅ : Set (W U)))

/-- If `f x = c` and `df_x(v) < 0` at an interior point `x ∈ Uo`, then `x ∈ closure (Uo ∩ f ⁻¹' Iio c)`. -/
theorem mem_closure_sublevel {Uo : Set (W U)} {f : W U → ℝ} {x : W U} {c : ℝ}
    (hUo : IsOpen Uo) (hxU : x ∈ Uo) (hnb : x ∉ cylinderBoundary U)
    (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) (hfx : f x = c)
    (v : ShellE) (hv : mvfderiv nativeModel f x v < 0) :
    x ∈ closure (Uo ∩ f ⁻¹' Iio c) := by
  let e := extChartAt nativeModel x
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hnb (hUo.mem_nhds hxU)
  have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    ((hf.contMDiffOn (s := univ)).comp ((contMDiffOn_extChartAt_symm x).mono fun z hz => (hread z hz).1) fun _ _ => mem_univ _)
  have hdiff : DifferentiableAt ℝ (f ∘ e.symm) (e x) := (hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (e x)
  have hvalv : fderiv ℝ (f ∘ e.symm) (e x) v = mvfderiv nativeModel f x v := by
    rw [mark_chart_derivative x hdiff]; rfl
  have hcomp : HasDerivAt (fun t : ℝ => f (e.symm (e x + t • v))) (mvfderiv nativeModel f x v) 0 :=
    hvalv ▸ hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hcont_c : ContinuousAt (fun t : ℝ => e.symm (e x + t • v)) 0 := by
    have hce : ContinuousAt e.symm (e x) :=
      (continuousOn_extChartAt_symm x).continuousAt (Filter.mem_of_superset (V.isOpen.mem_nhds hV) fun z hz => (hread z hz).1)
    have hcline : ContinuousAt (fun t : ℝ => e x + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact ContinuousAt.comp (g := e.symm) (f := fun t : ℝ => e x + t • v) (x := (0 : ℝ))
      (by simpa using hce) hcline
  have ht0 : e.symm (e x + (0:ℝ) • v) = x := by simp [e.left_inv (mem_extChartAt_source x)]
  have htend : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] (0:ℝ)) (𝓝 x) :=
    (show Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝 (0:ℝ)) (𝓝 x) by
      simpa [e.left_inv (mem_extChartAt_source x)] using hcont_c.tendsto).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  have hslope := hcomp.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
  have hnhU : ∀ᶠ t in 𝓝[>] (0:ℝ), e.symm (e x + t • v) ∈ Uo := htend.eventually (hUo.mem_nhds hxU)
  filter_upwards [self_mem_nhdsWithin,hslope,hnhU] with t (ht : 0 < t) hsl htu
  refine ⟨htu,?_⟩
  change f (e.symm (e x + t • v)) < c
  simp only [zero_add,smul_eq_mul,ht0,hfx] at hsl
  have hneg : f (e.symm (e x + t • v)) - c < 0 := by
    by_contra hge; push Not at hge
    exact hsl.not_ge (mul_nonneg (inv_nonneg.2 ht.le) hge)
  linarith

/-- If `bevelHeightSum` vanishes then `bevelVertField` vanishes. -/
theorem bevelVertField_eq_zero_of_sum {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole}
    {C : Set (W U)} (B : ActualRidgeBox O i j C) (capLower : Bool) {y : W U}
    (h0 : bevelHeightSum capLower (B.depths.cut y,ridgeDepth O i j.1 y) = 0) :
    bevelVertField B capLower y = 0 := by
  cases capLower <;> simp [bevelVertField,h0]

/-- A flow curve staying in `interior K1 ∪ interior K2` (for disjoint `K1, K2`) starting in `interior K1` stays in `interior K1`. -/
theorem stay_in_component {V : NativeField U} (Ψ : NativeFlowFamily V)
    {G0 K1 K2 : Set (W U)} {ε0 : ℝ} (hdis : Disjoint K1 K2)
    (hstay0 : MapsTo Ψ.flow (Icc (-ε0) ε0 ×ˢ G0) (interior K1 ∪ interior K2))
    {x : W U} (hxG0 : x ∈ G0) (hx1 : x ∈ interior K1) {a b : ℝ} (h0 : (0:ℝ) ∈ Icc a b)
    (hab : Icc a b ⊆ Icc (-ε0) ε0) : ∀ s ∈ Icc a b, Ψ.flow (s,x) ∈ interior K1 := by
  have hcont : Continuous (fun s => Ψ.flow (s,x)) := (nativeFlow_curve_smooth Ψ x).continuous
  have hcov : Icc a b ⊆ (fun s => Ψ.flow (s,x)) ⁻¹' interior K1 ∪ (fun s => Ψ.flow (s,x)) ⁻¹' interior K2 :=
    fun s hs => hstay0 ⟨hab hs,hxG0⟩
  rcases isPreconnected_Icc.subset_or_subset (isOpen_interior.preimage hcont) (isOpen_interior.preimage hcont)
    (disjoint_left.2 fun s h1 h2 => disjoint_left.1 hdis (interior_subset h1) (interior_subset h2)) hcov with h1 | h2
  · exact h1
  · exfalso; have h02 : Ψ.flow (0,x) ∈ interior K2 := h2 h0; rw [Ψ.zero] at h02
    exact disjoint_left.1 hdis (interior_subset hx1) (interior_subset h02)

/-- Open neighborhood around an invariant side subset where `[h x - 1, h x]` flow stays in `interior Kinv`. -/
theorem side_tube {V : NativeField U} (F : NativeFlowFamily V) (hfl_cont : Continuous F.flow)
    {h : W U → ℝ} (hh : Continuous h) {Sinv Kinv : Set (W U)} (hS_in : Sinv ⊆ interior Kinv)
    (hS_stay : ∀ x ∈ Sinv, ∀ t ∈ Icc (h x - 1) (h x), F.flow (t,x) ∈ interior Kinv) :
    ∃ W : Set (W U), IsOpen W ∧ Sinv ⊆ W ∧ W ⊆ interior Kinv ∧
      ∀ x ∈ W, ∀ t ∈ Icc (h x - 1) (h x), F.flow (t,x) ∈ interior Kinv := by
  have hpt (x : Sinv) : ∃ Gx : Set (W U), IsOpen Gx ∧ x.val ∈ Gx ∧ Gx ⊆ interior Kinv ∧
      ∀ y ∈ Gx, ∀ t ∈ Icc (h y - 1) (h y), F.flow (t,y) ∈ interior Kinv := by
    have hsub : Icc (h x.val - 1) (h x.val) ×ˢ ({x.val} : Set (W U)) ⊆ F.flow ⁻¹' interior Kinv := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩; have hy' : y = x.val := hy; subst hy'; exact hS_stay x.val x.property t ht
    obtain ⟨T,G,hT,hG,hIT,hxG,hTG⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton (isOpen_interior.preimage hfl_cont) hsub
    obtain ⟨η,hη,hIη⟩ : ∃ η > (0 : ℝ), Icc (h x.val - 1 - η) (h x.val + η) ⊆ T := by
      obtain ⟨r,hr,hbr⟩ := (isCompact_Icc : IsCompact (Icc (h x.val - 1) (h x.val))).exists_thickening_subset_open hT hIT
      refine ⟨r / 2,by positivity,fun t ht => hbr ?_⟩
      rw [Metric.mem_thickening_iff]
      let t0 := max (h x.val - 1) (min (h x.val) t)
      refine ⟨t0,⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,?_⟩
      rw [Real.dist_eq,abs_lt]
      by_cases hlt : t ≤ h x.val - 1
      · have ht0 : t0 = h x.val - 1 := by dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_left hlt]
        rw [ht0]; constructor <;> linarith [ht.1,ht.2]
      · by_cases hgt : h x.val ≤ t
        · have ht0 : t0 = h x.val := by dsimp only [t0]; rw [min_eq_left hgt,max_eq_right (by linarith)]
          rw [ht0]; constructor <;> linarith [ht.1,ht.2]
        · have ht0 : t0 = t := by dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
          rw [ht0]; constructor <;> linarith [hr]
    let Gx := G ∩ interior Kinv ∩ h ⁻¹' Ioo (h x.val - η) (h x.val + η)
    refine ⟨Gx,(hG.inter isOpen_interior).inter (isOpen_Ioo.preimage hh),
      ⟨⟨hxG rfl,hS_in x.property⟩,⟨by linarith,by linarith⟩⟩,
      fun _ hy => hy.1.2,fun y hy t ht => hTG ⟨hIη ⟨by linarith [hy.2.1,ht.1],by linarith [hy.2.2,ht.2]⟩,hy.1.1⟩⟩
  choose Gx hGo hGx hGK hGstay using hpt
  exact ⟨⋃ x : Sinv, Gx x,isOpen_iUnion hGo,fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hGx ⟨x,hx⟩⟩,
    iUnion_subset hGK,fun y hy t ht => by obtain ⟨x,hx⟩ := mem_iUnion.1 hy; exact hGstay x y hx t ht⟩


-- ===== dev/probe/H2NChamberFlowStayR2.lean =====
/-- Invariance of both side components of `M.side` under `C.flow` on `[h x - 1, h x]`. -/
theorem chamber_side_flow_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
    let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
    (∀ x ∈ S1, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) ∧
    (∀ x ∈ S2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) := by
  dsimp only
  let M := markImage (rawMotionAt O i) S.rawMarking
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  have hS1_eq_box (y : W U) (hy : y ∈ B1.localBox.region) : y ∈ S1 ↔ y ∈ M.side := by
    rw [hdec.2.2.2]; refine (or_iff_left ?_).symm; intro hy2
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · exact disjoint_left.1 ((chosenClearance_pairwise O i (show j1 ≠ (!S.lowerEnd,S.lowerCut) by
        intro h; exact S.cut_ne (congrArg Prod.snd h).symm)).mono (fun _ h => B1.source_within h)
        (fun _ h => (chosenBox O i _ hnL).source_within h)) hy (hdec.2.1 hnL hy2)
    · rw [hdec.2.2.1 hnL] at hy2; exact hy2
  have hS1_sum_d : ∀ y ∈ C.K_low, mvfderiv nativeModel (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) y (C.V_nat y) = 0 := fun y hy => by
    rw [C.V_on_Klow y hy]
    have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := fun h0 => by
      have hr := C.hV_unit y (C.K_low_in_bdry hy); rw [C.V_on_Klow y hy,bevelVertField_eq_zero_of_sum B1 true h0,map_zero] at hr; norm_num at hr
    exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hy)) hSp).1
  have hS1_step (x : W U) (hx : x ∈ S1) {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
      (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
      (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_low) :
      ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) :=
      (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
    have hsum_x : ridgeDepth O i j1.1 x - B1.depths.cut x = B1.radius := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2
    intro t ht
    have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS1_sum_d h0in hstay t ht
    have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_low_in_bdry hy)) h0in hstay t ht
    have hsum_eq : ridgeDepth O i j1.1 (C.flow.flow (t,x)) - B1.depths.cut (C.flow.flow (t,x)) = B1.radius := by linarith
    have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
    have hbox_t : C.flow.flow (t,x) ∈ B1.localBox.region := C.K_low_in_box (hstay t ht)
    have hh_bv : C.germ.height (C.flow.flow (t,x)) = ridgeDepth O i j1.1 (C.flow.flow (t,x)) / B1.radius := by
      rw [C.h_on_Klow _ (hstay t ht)]; simp only [bevelHeight,bevelHeightSum,ite_true,ite_false]; rw [hsum_eq]
    have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
    have hg_nn : 0 ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) := by
      have := mul_nonneg hht_rng.1 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne'] at this; exact this
    have hf_np : B1.depths.cut (C.flow.flow (t,x)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hht_rng.2 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne',one_mul] at this; linarith
    exact ⟨(hS1_eq_box _ hbox_t).2 ((hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨hg_nn,hf_np,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
  constructor
  · intro x hx
    have hhr := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inl hx))
    have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
    have hfwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (t,x)) hcont (C.germ.height x) hhr.1 (by rwa [C.flow.zero])
      fun T hT hst => (hS1_step x hx ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr.2,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
    have hbwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
      (1 - C.germ.height x) (by linarith [hhr.2]) (by simpa [C.flow.zero] using hx) fun T hT hst => by
        have hst' : ∀ s ∈ Icc (-T) 0, C.flow.flow (s,x) ∈ C.K_low := fun s hs => by
          simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
        exact (hS1_step x hx ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr.1⟩) hst' (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
    have hall : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_low := fun s hs => by
      by_cases h0 : 0 ≤ s
      · exact hfwd s ⟨h0,hs.2⟩
      · simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
    exact hS1_step x hx ⟨by linarith [hhr.2],hhr.1⟩ Subset.rfl hall
  · intro x hx
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      obtain ⟨hS2_int,hK2_box,hK2_h,hK2_V⟩ := C.K_high_pos hnL
      have hS2_eq_box (y : W U) (hy : y ∈ B2.localBox.region) : y ∈ S2 ↔ y ∈ M.side := by
        rw [hdec.2.2.2]; refine (or_iff_right ?_).symm; intro hy1
        exact disjoint_left.1 ((chosenClearance_pairwise O i (show j1 ≠ (!S.lowerEnd,S.lowerCut) by
          intro h; exact S.cut_ne (congrArg Prod.snd h).symm)).mono (fun _ h => B1.source_within h)
          (fun _ h => B2.source_within h)) (hdec.1 hy1) hy
      have hS2_sum_d : ∀ y ∈ C.K_high, mvfderiv nativeModel (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) y (C.V_nat y) = 0 := fun y hy => by
        rw [hK2_V y hy]
        have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := fun h0 => by
          have hr := C.hV_unit y (C.K_high_in_bdry hy); rw [hK2_V y hy,bevelVertField_eq_zero_of_sum B2 false h0,map_zero] at hr; norm_num at hr
        exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hy)) hSp).1
      have hS2_step {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
          (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
          (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_high) :
          ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
        have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) :=
          (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
        have hsum_x : ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x = B2.radius := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
        intro t ht
        have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS2_sum_d h0in hstay t ht
        have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_high_in_bdry hy)) h0in hstay t ht
        have hsum_eq : ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) + B2.depths.cut (C.flow.flow (t,x)) = B2.radius := by linarith
        have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
        have hbox_t : C.flow.flow (t,x) ∈ B2.localBox.region := hK2_box (hstay t ht)
        have hh_bv : C.germ.height (C.flow.flow (t,x)) = B2.depths.cut (C.flow.flow (t,x)) / B2.radius := by
          rw [hK2_h _ (hstay t ht)]; simp only [bevelHeight,bevelHeightSum,Bool.false_eq_true,ite_false]; rw [hsum_eq]
        have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
        have hf_nn : 0 ≤ B2.depths.cut (C.flow.flow (t,x)) := by
          have := mul_nonneg hht_rng.1 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne'] at this; exact this
        have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) := by
          have := mul_le_mul_of_nonneg_right hht_rng.2 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne',one_mul] at this; linarith
        exact ⟨(hS2_eq_box _ hbox_t).2 ((hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨hg_nn,hf_nn,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
      have hhr := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inr hx))
      have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
      have hfwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (t,x)) hcont (C.germ.height x) hhr.1 (by rwa [C.flow.zero])
        fun T hT hst => (hS2_step ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr.2,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
      have hbwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
        (1 - C.germ.height x) (by linarith [hhr.2]) (by simpa [C.flow.zero] using hx) fun T hT hst => by
          have hst' : ∀ s ∈ Icc (-T) 0, C.flow.flow (s,x) ∈ C.K_high := fun s hs => by
            simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
          exact (hS2_step ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr.1⟩) hst' (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
      have hall : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_high := fun s hs => by
        by_cases h0 : 0 ≤ s
        · exact hfwd s ⟨h0,hs.2⟩
        · simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
      exact hS2_step ⟨by linarith [hhr.2],hhr.1⟩ Subset.rfl hall
    · rw [hdec.2.2.1 hnL] at hx; exact hx.elim

/-- Any carrier point with height `< 1/2` whose forward flow on `[0, h x]` stays in `K_bdry`
remains in `M.carrier` with linear height descent down to `M.lower`. -/
theorem chamber_low_flow_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside_stay : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side)
    {x : W U} (hxM : x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier)
    (hxh : C.germ.height x < 1 / 2)
    (hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry) :
    ∀ t ∈ Icc 0 (C.germ.height x),
      C.flow.flow (t,x) ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ∧
      C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
  let M := markImage (rawMotionAt O i) S.rawMarking
  have hhr := C.germ.height_range x hxM
  have hht : ∀ s ∈ Icc 0 (C.germ.height x), C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
    have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,hhr.1⟩ hstayK s hs; linarith
  intro t ht
  refine ⟨?_,hht t ht⟩
  by_cases hxL : x ∈ M.lower
  · have h0 : C.germ.height x = 0 := C.germ.height_low x hxL
    have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1; rw [ht0,C.flow.zero]; exact hxM
  by_cases hxS : x ∈ M.side
  · exact M.side_in (hside_stay x hxS t ⟨by linarith [hhr.2,ht.1],ht.2⟩)
  · have hxInt : x ∈ interior M.carrier := by
      by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
      rcases hb with (hl | hs) | hu
      · exact hxL hl
      · exact hxS hs
      · have := C.germ.height_high x hu; linarith
    refine path_stays_in_closed M.compact.isClosed (nativeFlow_curve_smooth C.flow x).continuous hhr.1 (by rwa [C.flow.zero])
      (fun s hs hfs => ?_) t ht
    have hb := hfr hfs; rw [M.boundary_eq] at hb
    have hhs' := hht s ⟨hs.1,hs.2.le⟩
    rcases hb with (hl | hsi) | hu
    · have := C.germ.height_low _ hl; linarith [hs.2]
    · have hback := hside_stay _ hsi (-s) ⟨by linarith [hhr.2,hhs'],by linarith [hhr.1,hhs']⟩
      rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact hxS hback
    · have := C.germ.height_high _ hu; linarith [hs.1]

/-- Any carrier point with height `> 1/2` whose backward flow on `[h x - 1, 0]` stays in `K_bdry`
remains in `M.carrier` with linear height ascent up to `M.upper`. -/
theorem chamber_high_flow_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside_stay : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side)
    {x : W U} (hxM : x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier)
    (hxh : 1 / 2 < C.germ.height x)
    (hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry) :
    ∀ t ∈ Icc (C.germ.height x - 1) 0,
      C.flow.flow (t,x) ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ∧
      C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
  let M := markImage (rawMotionAt O i) S.rawMarking
  have hhr := C.germ.height_range x hxM
  have hht : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
    have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨by linarith [hhr.2],le_rfl⟩ hstayK s hs; linarith
  intro t ht
  refine ⟨?_,hht t ht⟩
  by_cases hxU : x ∈ M.upper
  · have h1 : C.germ.height x = 1 := C.germ.height_high x hxU
    have ht0 : t = 0 := le_antisymm ht.2 (by linarith [ht.1]); rw [ht0,C.flow.zero]; exact hxM
  by_cases hxS : x ∈ M.side
  · exact M.side_in (hside_stay x hxS t ⟨ht.1,by linarith [ht.2,hhr.1]⟩)
  · have hxInt : x ∈ interior M.carrier := by
      by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
      rcases hb with (hl | hs) | hu
      · have := C.germ.height_low x hl; linarith
      · exact hxS hs
      · exact hxU hu
    have hcont_neg : Continuous (fun s : ℝ => C.flow.flow (-s,x)) :=
      (nativeFlow_curve_smooth C.flow x).continuous.comp continuous_neg
    have hst := path_stays_in_closed M.compact.isClosed hcont_neg
      (show (0:ℝ) ≤ 1 - C.germ.height x by linarith [hhr.2]) (by simpa [C.flow.zero] using hxInt)
      (fun s hs hfs => ?_) (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    · simpa using hst
    · have hb := hfr hfs; rw [M.boundary_eq] at hb
      have hhs' := hht (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
      rcases hb with (hl | hsi) | hu
      · have := C.germ.height_low _ hl; linarith [hs.1]
      · have hback := hside_stay _ hsi s ⟨by linarith [hhr.2,hhs'],by linarith [hhr.1,hhs']⟩
        rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact hxS hback
      · have := C.germ.height_high _ hu; linarith [hs.2]


-- ===== dev/probe/H2NChamberBandsR2.lean =====
/-- Construct `A3ProtectedBands C.germ` on any pushed raw chamber `S`. -/
theorem chamber_protectedBands_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    Nonempty (A3ProtectedBands C.germ) := by
  classical
  let M := markImage (rawMotionAt O i) S.rawMarking
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hfl_cont : Continuous C.flow.flow := nativeFlow_continuous C.flow C.V_supp_compact
  have hstays := chamber_side_flow_stays O i S hnU C hcrossU hcrossL hrawU hrawL
  obtain ⟨W1,hW1o,hS1_W1,hW1_K1,hW1_stay⟩ := side_tube C.flow hfl_cont C.germ.smooth.continuous C.low_side_in_K
    fun x hx t ht => C.low_side_in_K (hstays.1 x hx t ht).1
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  obtain ⟨ε1,hε1,hε1_W1⟩ := pos_margin_on (M.compact.inter_right C.K_low_compact.isClosed) hW1o hsum1_sm.continuous fun x hx => by
    have hcar := (hlow_f x (C.K_low_in_box hx.1.2)).1.1 hx.1.1
    refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS1_W1 ?_))
    have hms := (hlow_f x (C.K_low_in_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩
    rcases (hdec.2.2.2 ▸ hms : x ∈ S1 ∪ S2) with h1 | h2
    · exact h1
    · exfalso; by_cases hnL : 0 < cutIndex O i S.lowerCut
      · exact disjoint_left.1 C.K_high_disjoint hx.1.2 (interior_subset ((C.K_high_pos hnL).1 h2))
      · rw [hdec.2.2.1 hnL] at h2; exact h2
  let side1 : Set (W U) := M.carrier ∩ C.K_low ∩ {x | sum1 x ≤ B1.radius + ε1}
  let Uside1 : Set (W U) := interior C.K_low ∩ sum1 ⁻¹' Iio (B1.radius + ε1)
  have hUside1_open : IsOpen Uside1 := isOpen_interior.inter (isOpen_Iio.preimage hsum1_sm.continuous)
  have hside1_W1 : side1 ⊆ W1 := fun x hx => hε1_W1 x hx.1 hx.2
  have hside1_flow : ∀ x ∈ side1, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
      C.flow.flow (t,x) ∈ side1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    intro x hx t ht
    have hhr := C.germ.height_range x hx.1.1
    have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith [hhr.2],hhr.1⟩
    have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_low :=
      fun s hs => interior_subset (hW1_stay x (hside1_W1 hx) s hs)
    have hsum1_d : ∀ y ∈ C.K_low, mvfderiv nativeModel sum1 y (C.V_nat y) = 0 := fun y hy => by
      rw [C.V_on_Klow y hy]
      have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := fun h0 => by
        have hr := C.hV_unit y (C.K_low_in_bdry hy); rw [C.V_on_Klow y hy,bevelVertField_eq_zero_of_sum B1 true h0,map_zero] at hr; norm_num at hr
      exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hy)) hSp).1
    have hst := nativeFlow_deriv_const C.flow hsum1_sm hsum1_d h0in hstay t ht
    have hht := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_low_in_bdry hy)) h0in hstay t ht
    have hsum_eq : sum1 (C.flow.flow (t,x)) = sum1 x := by linarith
    have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
    have hsum_ge : B1.radius ≤ sum1 x := ((hlow_f x (C.K_low_in_box hx.1.2)).1.1 hx.1.1).2.2
    have hsum_le : sum1 x ≤ B1.radius + ε1 := hx.2
    have hsum_pos : 0 < sum1 (C.flow.flow (t,x)) := by linarith [B1.radius_pos]
    have hh_bv : C.germ.height (C.flow.flow (t,x)) = ridgeDepth O i j1.1 (C.flow.flow (t,x)) / sum1 (C.flow.flow (t,x)) := by
      rw [C.h_on_Klow _ (hstay t ht)]; rfl
    have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hg_nn : 0 ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) := by
      have := mul_nonneg hht_rng.1 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne'] at this; exact this
    have hf_np : B1.depths.cut (C.flow.flow (t,x)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hht_rng.2 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne',one_mul] at this
      change ridgeDepth O i j1.1 _ ≤ ridgeDepth O i j1.1 _ - B1.depths.cut _ at this; linarith
    refine ⟨⟨⟨(hlow_f _ (C.K_low_in_box (hstay t ht))).1.2 ⟨hg_nn,hf_np,show B1.radius ≤ sum1 _ by linarith⟩,hstay t ht⟩,
      show sum1 _ ≤ B1.radius + ε1 by linarith⟩,hh_eq'⟩
  have hside2_exists : ∃ (side2 Uside2 : Set (W U)), IsOpen Uside2 ∧ S2 ⊆ Uside2 ∧
      side2 ⊆ M.carrier ∩ C.K_high ∧ closure Uside2 ∩ M.carrier ⊆ side2 ∧ side2 ⊆ closure Uside2 ∧
      ∀ x ∈ side2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
        C.flow.flow (t,x) ∈ side2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      obtain ⟨hS2_int,hK2_box,hK2_h,hK2_V⟩ := C.K_high_pos hnL
      obtain ⟨W2,hW2o,hS2_W2,hW2_K2,hW2_stay⟩ := side_tube C.flow hfl_cont C.germ.smooth.continuous hS2_int
        fun x hx t ht => hS2_int (hstays.2 x hx t ht).1
      let sum2 : W U → ℝ := fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x
      have hsum2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum2 := (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
      obtain ⟨ε2,hε2,hε2_W2⟩ := pos_margin_on (M.compact.inter_right C.K_high_compact.isClosed) hW2o hsum2_sm.continuous fun x hx => by
        have hcar := (hhf x (hK2_box hx.1.2)).1.1 hx.1.1
        refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS2_W2 ?_))
        have hms := (hhf x (hK2_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩
        rcases (hdec.2.2.2 ▸ hms : x ∈ S1 ∪ S2) with h1 | h2
        · exfalso; exact disjoint_left.1 C.K_high_disjoint (interior_subset (C.low_side_in_K h1)) hx.1.2
        · exact h2
      let side2 : Set (W U) := M.carrier ∩ C.K_high ∩ {x | sum2 x ≤ B2.radius + ε2}
      let Uside2 : Set (W U) := interior C.K_high ∩ sum2 ⁻¹' Iio (B2.radius + ε2)
      refine ⟨side2,Uside2,isOpen_interior.inter (isOpen_Iio.preimage hsum2_sm.continuous),
        fun x hx => ⟨hS2_int hx,by
          change sum2 x < B2.radius + ε2; have heq := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2; linarith⟩,
        fun _ h => h.1,fun x hx => ⟨⟨hx.2,C.K_high_compact.isClosed.closure_subset (closure_mono (inter_subset_left.trans interior_subset) hx.1)⟩,
          (isClosed_Iic.preimage hsum2_sm.continuous).closure_subset (closure_mono (inter_subset_right.trans (preimage_mono Iio_subset_Iic_self)) hx.1)⟩,
        fun x hx => ?_,fun x hx t ht => ?_⟩
      · have hxW := hε2_W2 x hx.1 hx.2
        rcases lt_or_eq_of_le (show sum2 x ≤ B2.radius + ε2 from hx.2) with hlt | heq
        · exact subset_closure ⟨hW2_K2 hxW,hlt⟩
        · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry hx.1.2))
          have hdv : mvfderiv nativeModel sum2 x (-bevelSideField B2 x) < 0 := by
            rw [map_neg]; have hd := (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hx.1.2))).2.2
            change -(mvfderiv nativeModel sum2 x (bevelSideField B2 x)) < 0
            rw [hd]; change -(sum2 x) < 0; linarith [B2.radius_pos,hε2,heq]
          exact mem_closure_sublevel isOpen_interior (hW2_K2 hxW) hnb hsum2_sm heq (-bevelSideField B2 x) hdv
      · have hhr := C.germ.height_range x hx.1.1
        have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith [hhr.2],hhr.1⟩
        have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_high :=
          fun s hs => interior_subset (hW2_stay x (hε2_W2 x hx.1 hx.2) s hs)
        have hsum2_d : ∀ y ∈ C.K_high, mvfderiv nativeModel sum2 y (C.V_nat y) = 0 := fun y hy => by
          rw [hK2_V y hy]
          have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := fun h0 => by
            have hr := C.hV_unit y (C.K_high_in_bdry hy); rw [hK2_V y hy,bevelVertField_eq_zero_of_sum B2 false h0,map_zero] at hr; norm_num at hr
          exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hy)) hSp).1
        have hst := nativeFlow_deriv_const C.flow hsum2_sm hsum2_d h0in hstay t ht
        have hht := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_high_in_bdry hy)) h0in hstay t ht
        have hsum_eq : sum2 (C.flow.flow (t,x)) = sum2 x := by linarith
        have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
        have hsum_ge : B2.radius ≤ sum2 x := ((hhf x (hK2_box hx.1.2)).1.1 hx.1.1).2.2
        have hsum_le : sum2 x ≤ B2.radius + ε2 := hx.2
        have hsum_pos : 0 < sum2 (C.flow.flow (t,x)) := by linarith [B2.radius_pos]
        have hh_bv : C.germ.height (C.flow.flow (t,x)) = B2.depths.cut (C.flow.flow (t,x)) / sum2 (C.flow.flow (t,x)) := by
          rw [hK2_h _ (hstay t ht)]; rfl
        have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hf_nn : 0 ≤ B2.depths.cut (C.flow.flow (t,x)) := by
          have := mul_nonneg hht_rng.1 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne'] at this; exact this
        have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) := by
          have := mul_le_mul_of_nonneg_right hht_rng.2 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne',one_mul] at this
          change B2.depths.cut _ ≤ ridgeDepth O i (!S.lowerEnd) _ + B2.depths.cut _ at this; linarith
        refine ⟨⟨⟨(hhf _ (hK2_box (hstay t ht))).1.2 ⟨hg_nn,hf_nn,show B2.radius ≤ sum2 _ by linarith⟩,hstay t ht⟩,
          show sum2 _ ≤ B2.radius + ε2 by linarith⟩,hh_eq'⟩
    · refine ⟨∅,∅,isOpen_empty,by dsimp only [S2]; rw [hdec.2.2.1 hnL],empty_subset _,by simp,by simp,fun _ h => h.elim⟩
  obtain ⟨side2,Uside2,hUside2_open,hS2_Us2,hside2_sub,hUs2_cl,hside2_cl,hside2_flow⟩ := hside2_exists
  obtain ⟨δL,hδL,G_L,hGLo,hL_GL,_,hGL_stay⟩ := C.flow.uniformConfinement M.lower_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
  obtain ⟨δU,hδU,G_U,hGUo,hU_GU,_,hGU_stay⟩ := C.flow.uniformConfinement M.upper_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
  obtain ⟨εL,hεL,hεL_GL⟩ := pos_margin_on M.compact (hGLo.inter isOpen_interior) C.germ.smooth.continuous (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne hr.1 (Ne.symm fun h0 => hx.2 ⟨hL_GL ((C.hlow_iff x hx.1).1 h0),
      C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl ((C.hlow_iff x hx.1).1 h0)))⟩)
  obtain ⟨εU,hεU,hεU_GU⟩ := pos_margin_on M.compact (hGUo.inter isOpen_interior)
      (f := fun w => 1 - C.germ.height w) (continuous_const.sub C.germ.smooth.continuous) (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne (sub_nonneg.2 hr.2) (Ne.symm fun h0 => hx.2 ⟨hU_GU ((C.hhigh_iff x hx.1).1 (by linarith)),
      C.bdry_in_K (M.boundary_eq ▸ Or.inr ((C.hhigh_iff x hx.1).1 (by linarith)))⟩)
  let δ := min (1 / 4 : ℝ) (min (min δL δU) (min εL εU))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (lt_min hδL hδU) (lt_min hεL hεU))
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_δL : δ ≤ δL := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_δU : δ ≤ δU := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_εL : δ ≤ εL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_εU : δ ≤ εU := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let low : Set (W U) := {x ∈ M.carrier | C.germ.height x ≤ δ}
  let high : Set (W U) := {x ∈ M.carrier | 1 - δ ≤ C.germ.height x}
  let side : Set (W U) := side1 ∪ side2
  let Ulow : Set (W U) := C.germ.height ⁻¹' Iio δ
  let Uhigh : Set (W U) := C.germ.height ⁻¹' Ioi (1 - δ)
  let near : Opens (W U) := ⟨Ulow ∪ Uhigh ∪ (Uside1 ∪ Uside2),
    ((isOpen_Iio.preimage C.germ.smooth.continuous).union (isOpen_Ioi.preimage C.germ.smooth.continuous)).union
      (hUside1_open.union hUside2_open)⟩
  have hlow_in_GL : ∀ x ∈ low, x ∈ G_L ∧ x ∈ interior C.K_bdry := fun x hx => hεL_GL x hx.1 (by linarith [hx.2])
  have hhigh_in_GU : ∀ x ∈ high, x ∈ G_U ∧ x ∈ interior C.K_bdry := fun x hx => hεU_GU x hx.1 (by change 1 - C.germ.height x ≤ 0 + εU; linarith [hx.2])
  have hside_all_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; rcases hy with h1 | h2
    · exact Or.inl (hstays.1 y h1 t ht).1
    · exact Or.inr (hstays.2 y h2 t ht).1
  refine ⟨{
    near := near
    marked_in := fun x hx => by
      rw [M.boundary_eq] at hx
      rcases hx with (hl | hs) | hu
      · exact Or.inl (Or.inl (show C.germ.height x < δ by rw [C.germ.height_low x hl]; exact hδ_pos))
      · refine Or.inr ?_; rcases (hdec.2.2.2 ▸ hs : x ∈ S1 ∪ S2) with h1 | h2
        · exact Or.inl ⟨C.low_side_in_K h1,by change sum1 x < B1.radius + ε1; have := ((hlow_f x (hdec.1 h1)).2.1.1 hs).2; linarith⟩
        · exact Or.inr (hS2_Us2 h2)
      · exact Or.inl (Or.inr (show 1 - δ < C.germ.height x by rw [C.germ.height_high x hu]; linarith))
    frontier_marked := hfr, δ := δ, δ_pos := hδ_pos, δ_lt_half := hδ_lt_half, low := low, high := high, side := side
    partition := by
      ext x; constructor
      · rintro ⟨hcl,hxM⟩
        change x ∈ closure (Ulow ∪ Uhigh ∪ (Uside1 ∪ Uside2)) at hcl
        rw [closure_union,closure_union,closure_union] at hcl
        rcases hcl with (hL | hH) | (hS1 | hS2)
        · exact Or.inl (Or.inl ⟨hxM,(isClosed_Iic.preimage C.germ.smooth.continuous).closure_subset (closure_mono (preimage_mono Iio_subset_Iic_self) hL)⟩)
        · exact Or.inl (Or.inr ⟨hxM,(isClosed_Ici.preimage C.germ.smooth.continuous).closure_subset (closure_mono (preimage_mono Ioi_subset_Ici_self) hH)⟩)
        · exact Or.inr (Or.inl ⟨⟨hxM,C.K_low_compact.isClosed.closure_subset (closure_mono (inter_subset_left.trans interior_subset) hS1)⟩,
            (isClosed_Iic.preimage hsum1_sm.continuous).closure_subset (closure_mono (inter_subset_right.trans (preimage_mono Iio_subset_Iic_self)) hS1)⟩)
        · exact Or.inr (Or.inr (hUs2_cl ⟨hS2,hxM⟩))
      · rintro ((hL | hH) | (hS1 | hS2))
        · refine ⟨?_,hL.1⟩
          rcases lt_or_eq_of_le hL.2 with hlt | heq
          · exact subset_closure (Or.inl (Or.inl hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hlow_in_GL x hL).2))
            have hdv : mvfderiv nativeModel C.germ.height x (C.V_nat x) < 0 := by rw [C.hV_unit x (interior_subset (hlow_in_GL x hL).2)]; norm_num
            exact closure_mono (fun y hy => Or.inl (Or.inl hy.2)) (mem_closure_sublevel isOpen_univ trivial hnb C.germ.smooth heq (C.V_nat x) hdv)
        · refine ⟨?_,hH.1⟩
          rcases lt_or_eq_of_le hH.2 with hlt | heq
          · exact subset_closure (Or.inl (Or.inr hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hhigh_in_GU x hH).2))
            have hdv : mvfderiv nativeModel (fun w => 1 - C.germ.height w) x (-C.V_nat x) < 0 := by
              have hsub : mvfderiv nativeModel (fun w => 1 - C.germ.height w) x = -mvfderiv nativeModel C.germ.height x := by
                apply ContinuousLinearMap.ext; intro w
                have h := congrArg (fun L => L w) ((hasMFDerivAt_const (I := nativeModel) (I' := 𝓘(ℝ)) (1:ℝ) x).sub
                  ((C.germ.smooth x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
                change mfderiv nativeModel 𝓘(ℝ) ((fun _ => 1) - C.germ.height) x w = -mvfderiv nativeModel C.germ.height x w
                rw [h]; change 0 - mvfderiv nativeModel C.germ.height x w = _; ring
              rw [hsub]; change -(mvfderiv nativeModel C.germ.height x (-C.V_nat x)) < 0
              rw [map_neg,neg_neg,C.hV_unit x (interior_subset (hhigh_in_GU x hH).2)]; norm_num
            have hcl := mem_closure_sublevel (c := δ) isOpen_univ trivial hnb (contMDiff_const.sub C.germ.smooth) (by linarith) (-C.V_nat x) hdv
            exact closure_mono (fun y hy => Or.inl (Or.inr (show 1 - δ < C.germ.height y by have := hy.2; change 1 - C.germ.height y < δ at this; linarith))) hcl
        · refine ⟨?_,hS1.1.1⟩
          have hxW := hside1_W1 hS1
          rcases lt_or_eq_of_le (show sum1 x ≤ B1.radius + ε1 from hS1.2) with hlt | heq
          · exact subset_closure (Or.inr (Or.inl ⟨hW1_K1 hxW,hlt⟩))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry hS1.1.2))
            have hdv : mvfderiv nativeModel sum1 x (-bevelSideField B1 x) < 0 := by
              rw [map_neg]; have hd := (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hS1.1.2))).2.2
              change -(mvfderiv nativeModel sum1 x (bevelSideField B1 x)) < 0
              rw [hd]; change -(sum1 x) < 0; linarith [B1.radius_pos,hε1,heq]
            exact closure_mono (fun _ h => Or.inr (Or.inl h)) (mem_closure_sublevel isOpen_interior (hW1_K1 hxW) hnb hsum1_sm heq (-bevelSideField B1 x) hdv)
        · exact ⟨closure_mono (fun _ h => Or.inr (Or.inr h)) (hside2_cl hS2),(hside2_sub hS2).1⟩
    low_height := fun _ h => h.2, high_height := fun _ h => h.2
    low_descent := fun x hx => by rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hlow_in_GL x hx).2)]; norm_num
    high_descent := fun x hx => by rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hhigh_in_GU x hx).2)]; norm_num
    side_unit := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth]
      rcases hx with h1 | h2
      · exact C.hV_unit x (C.K_low_in_bdry h1.1.2)
      · exact C.hV_unit x (C.K_high_in_bdry (hside2_sub h2).2)
    low_fiber := fun x hx => by
      have hhr := C.germ.height_range x hx.1
      have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
        interior_subset (hGL_stay ⟨⟨by linarith [hs.1,hδ_pos],hs.2.trans (hx.2.trans hδ_le_δL)⟩,(hlow_in_GL x hx).1⟩)
      have hall := chamber_low_flow_stays O i S hnU C hfr hside_all_stay hx.1 (hx.2.trans_lt hδ_lt_half) hstayK
      refine ⟨C.germ.height x,hhr.1,fun t => C.flow.flow (t,x),C.flow.zero x,
        (C.hlow_iff _ (hall _ ⟨hhr.1,le_rfl⟩).1).1 (by rw [(hall _ ⟨hhr.1,le_rfl⟩).2,sub_self]),
        fun t ht => ⟨(hall t ht).1,by rw [(hall t ht).2]; linarith [ht.1,hx.2]⟩,
        by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)⟩
    high_fiber := fun x hx => by
      have hhr := C.germ.height_range x hx.1
      have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
        interior_subset (hGU_stay ⟨⟨by linarith [hs.1,hx.2,hδ_le_δU],by linarith [hs.2,hδ_pos]⟩,(hhigh_in_GU x hx).1⟩)
      have hall := chamber_high_flow_stays O i S hnU C hfr hside_all_stay hx.1 (by linarith [hx.2,hδ_lt_half]) hstayK
      refine ⟨C.germ.height x - 1,by linarith [hhr.2],fun t => C.flow.flow (t,x),C.flow.zero x,
        (C.hhigh_iff _ (hall _ ⟨le_rfl,by linarith [hhr.2]⟩).1).1 (by rw [(hall _ ⟨le_rfl,by linarith [hhr.2]⟩).2]; ring),
        fun t ht => ⟨(hall t ht).1,by rw [(hall t ht).2]; linarith [ht.2,hx.2]⟩,
        by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)⟩
    side_fiber := fun x hx => ⟨fun t => C.flow.flow (t,x),C.flow.zero x,
      fun t ht => hx.elim (fun h1 => Or.inl (hside1_flow x h1 t ht).1) (fun h2 => Or.inr (hside2_flow x h2 t ht).1),
      by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x),
      fun t ht => hx.elim (fun h1 => (hside1_flow x h1 t ht).2) (fun h2 => (hside2_flow x h2 t ht).2)⟩ }⟩


-- ===== dev/probe/H2NChamberSideCollarR2.lean =====
private theorem log_div_zero_iff {a r : ℝ} (hr : 0 < r) (ha : r ≤ a) :
    a = r ↔ Real.log (a / r) = 0 := by
  have hpos : 0 < a / r := div_pos (by linarith) hr
  rw [Real.log_eq_zero]
  exact ⟨fun heq => Or.inr (Or.inl (by rw [heq,div_self hr.ne'])),
    fun h => h.elim (fun h0 => by linarith) (fun h1 => h1.elim (fun h2 => (div_eq_one_iff_eq hr.ne').1 h2) (fun h3 => by linarith))⟩

/-- Side face collar on any pushed raw chamber via `bevelSideField` and `log(bevelHeightSum / radius)`. -/
theorem chamber_side_collar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    {K_DS : Set (W U)} (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFS : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).side,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).side a)
    (hS_ne : (markImage (rawMotionAt O i) S.rawMarking).side.Nonempty)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).side}) := by
  classical
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let M := markImage (rawMotionAt O i) S.rawMarking
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hS1_comp : IsCompact S1 := S.lowBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  have hS2_comp : IsCompact S2 := S.highBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  let U1p : Set (W U) := interior C.K_low ∩ sum1 ⁻¹' Ioi (B1.radius / 2)
  have hU1p : IsOpen U1p := isOpen_interior.inter (isOpen_Ioi.preimage hsum1_sm.continuous)
  have hS1_U1p : S1 ⊆ U1p := fun x hx => ⟨C.low_side_in_K hx,by
    change B1.radius / 2 < sum1 x; have := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2; linarith [B1.radius_pos]⟩
  obtain ⟨D1,hD1,hS1_D1,hD1_U1⟩ := exists_compact_between hS1_comp hU1p hS1_U1p
  obtain ⟨K1,hK1,hS1_K1,hK1_D1⟩ := exists_compact_between hS1_comp isOpen_interior hS1_D1
  obtain ⟨χ1,hχ1_sm,_,hχ1_one,hχ1_zero⟩ := smooth_cutoff_on_W seed hK1.isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hK1_D1)
  let ρ1 : W U → ℝ := fun x => if x ∈ D1 then χ1 x * Real.log (sum1 x / B1.radius) else 0
  have hρ1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ1 := fun x => by
    by_cases hx : x ∈ D1
    · have hpos : 0 < sum1 x / B1.radius := div_pos (by linarith [(hD1_U1 hx).2,B1.radius_pos]) B1.radius_pos
      have hdiv : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => sum1 w / B1.radius) x := by
        simpa only [div_eq_mul_inv] using (hsum1_sm x).mul (contMDiffAt_const (c := B1.radius⁻¹))
      refine ((hχ1_sm x).mul ((Real.contDiffAt_log hpos.ne').contMDiffAt.comp x hdiv)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hU1p.mem_nhds (hD1_U1 hx)) fun w _ => ?_)
      dsimp only [ρ1]; split_ifs with hw
      · rfl
      · rw [hχ1_zero w (fun hi => hw (interior_subset hi)),zero_mul]
    · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD1.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by
        dsimp only [ρ1]; rw [if_neg hw])
  let U2p : Set (W U) := if hnL : 0 < cutIndex O i S.lowerCut then
    interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) ⁻¹'
      Ioi ((chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius / 2) else ∅
  have hU2p : IsOpen U2p := by
    dsimp only [U2p]; split_ifs with hnL
    · exact isOpen_interior.inter (isOpen_Ioi.preimage ((ridgeDepth_smooth O i (!S.lowerEnd)).add (chosenBox O i _ hnL).depths.smooth).continuous)
    · exact isOpen_empty
  have hS2_U2p : S2 ⊆ U2p := by
    dsimp only [U2p]; split_ifs with hnL
    · intro x hx; refine ⟨(C.K_high_pos hnL).1 hx,?_⟩
      have := ((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
      linarith [(chosenBox O i _ hnL).radius_pos]
    · dsimp only [S2]; rw [hdec.2.2.1 hnL]
  obtain ⟨D2,hD2,hS2_D2,hD2_U2⟩ := exists_compact_between hS2_comp hU2p hS2_U2p
  obtain ⟨K2,hK2,hS2_K2,hK2_D2⟩ := exists_compact_between hS2_comp isOpen_interior hS2_D2
  obtain ⟨χ2,hχ2_sm,_,hχ2_one,hχ2_zero⟩ := smooth_cutoff_on_W seed hK2.isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hK2_D2)
  let ρ2 : W U → ℝ := if hnL : 0 < cutIndex O i S.lowerCut then
    fun x => if x ∈ D2 then χ2 x * Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
      (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) else 0 else fun _ => 0
  have hρ2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ2 := by
    dsimp only [ρ2]; split_ifs with hnL
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hU2e : U2p = interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) ⁻¹' Ioi (B2.radius / 2) := dif_pos hnL
      intro x; by_cases hx : x ∈ D2
      · have hxU : x ∈ interior C.K_high ∧ B2.radius / 2 < ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x := hU2e ▸ hD2_U2 hx
        have hpos : 0 < (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) / B2.radius := div_pos (by linarith [hxU.2,B2.radius_pos]) B2.radius_pos
        have hdiv : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => (ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) / B2.radius) x := by
          simpa only [div_eq_mul_inv] using ((ridgeDepth_smooth O i (!S.lowerEnd) x).add (B2.depths.smooth x)).mul (contMDiffAt_const (c := B2.radius⁻¹))
        refine ((hχ2_sm x).mul ((Real.contDiffAt_log hpos.ne').contMDiffAt.comp x hdiv)).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU2p.mem_nhds (hD2_U2 hx)) fun w _ => ?_)
        split_ifs with hw
        · rfl
        · rw [hχ2_zero w (fun hi => hw (interior_subset hi)),zero_mul]
      · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD2.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by rw [if_neg hw])
    · exact contMDiff_const
  have hdisD : Disjoint D1 D2 := C.K_high_disjoint.mono (fun x hx => interior_subset (hD1_U1 hx).1) fun x hx => by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · have hU2e : U2p = _ := dif_pos hnL; exact interior_subset (hU2e ▸ hD2_U2 hx).1
    · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 hx).elim
  have hdisK : Disjoint K1 K2 := hdisD.mono (hK1_D1.trans interior_subset) (hK2_D2.trans interior_subset)
  let ρS : W U → ℝ := fun x => ρ1 x + ρ2 x
  have hρS_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρS := hρ1_sm.add hρ2_sm
  let W2 : NativeField U := if hnL : 0 < cutIndex O i S.lowerCut then bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) else fun _ => 0
  have hW2_sm : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,W2 x⟩ : TangentBundle nativeModel (W U))) := by
    dsimp only [W2]; split_ifs with hnL; exact bevelSideField_smooth _; exact contMDiff_zeroSection ℝ (TangentSpace nativeModel)
  let Ts (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K1 then {bevelSideField B1 x} else if x ∈ K2 then {W2 x} else if x ∈ interior D1 ∪ interior D2 then univ else {0}
  have hconvS (x : W U) : Convex ℝ (Ts x) := by
    by_cases h1 : x ∈ K1; · simp [Ts,h1]
    by_cases h2 : x ∈ K2; · simp [Ts,h1,h2]
    by_cases h3 : x ∈ interior D1 ∪ interior D2; · simp [Ts,h1,h2,h3,convex_univ]
    · simp [Ts,h1,h2,h3]
  have hlocS (x : W U) : ∃ J ∈ 𝓝 x, ∃ L : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) J ∧ ∀ y ∈ J, L y ∈ Ts y := by
    by_cases h1 : x ∈ K1
    · refine ⟨interior D1 ∩ K2ᶜ,inter_mem (isOpen_interior.mem_nhds (hK1_D1 h1)) (hK2.isClosed.isOpen_compl.mem_nhds (fun h2 => disjoint_left.1 hdisK h1 h2)),
        bevelSideField B1,(bevelSideField_smooth B1).contMDiffOn,fun y hy => ?_⟩
      by_cases hy1 : y ∈ K1; · simp [Ts,hy1]
      · simp [Ts,hy1,hy.2,Or.inl hy.1]
    by_cases h2 : x ∈ K2
    · refine ⟨interior D2 ∩ K1ᶜ,inter_mem (isOpen_interior.mem_nhds (hK2_D2 h2)) (hK1.isClosed.isOpen_compl.mem_nhds (fun h1' => disjoint_right.1 hdisK h2 h1')),
        W2,hW2_sm.contMDiffOn,fun y hy => ?_⟩
      by_cases hy2 : y ∈ K2; · simp [Ts,hy.2,hy2]
      · simp [Ts,hy.2,hy2,Or.inr hy.1]
    · refine ⟨(K1 ∪ K2)ᶜ,(hK1.isClosed.union hK2.isClosed).isOpen_compl.mem_nhds (fun h => h.elim h1 h2),
        fun _ => 0,(contMDiff_zeroSection ℝ (TangentSpace nativeModel)).contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1 := fun h => hy (Or.inl h); have hy2 : y ∉ K2 := fun h => hy (Or.inr h)
      by_cases hy3 : y ∈ interior D1 ∪ interior D2 <;> simp [Ts,hy1,hy2,hy3]
  obtain ⟨sW,hsW⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) Ts hconvS hlocS
  let Wside : NativeField U := fun x => sW x
  have hW_supp : tsupport Wside ⊆ D1 ∪ D2 := closure_minimal (fun x hx => by
    by_contra hxd
    have h1 : x ∉ K1 := fun h => hxd (Or.inl (interior_subset (hK1_D1 h)))
    have h2 : x ∉ K2 := fun h => hxd (Or.inr (interior_subset (hK2_D2 h)))
    have h3 : x ∉ interior D1 ∪ interior D2 := fun h => hxd (h.imp interior_subset interior_subset)
    exact hx (by simpa [Wside,Ts,h1,h2,h3] using hsW x)) (hD1.isClosed.union hD2.isClosed)
  have hW_comp : IsCompact (tsupport Wside) := (hD1.union hD2).of_isClosed_subset isClosed_closure hW_supp
  have hW_away : Disjoint (tsupport Wside) (cylinderBoundary U) := disjoint_left.2 fun x hx hb => by
    rcases hW_supp hx with h1 | h2
    · exact mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry (interior_subset (hD1_U1 h1).1))) hb
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · have hU2e : U2p = _ := dif_pos hnL
        exact mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry (interior_subset (hU2e ▸ hD2_U2 h2).1))) hb
      · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 h2).elim
  obtain ⟨Ψs⟩ := nativeFlowFamily_exists Wside sW.contMDiff hW_comp hW_away
  have hW_on1 : ∀ x ∈ K1, Wside x = bevelSideField B1 x := fun x hx => by simpa [Wside,Ts,hx] using hsW x
  have hW_on2 : ∀ x ∈ K2, Wside x = W2 x := fun x hx => by
    have hn1 : x ∉ K1 := disjoint_right.1 hdisK hx; simpa [Wside,Ts,hn1,hx] using hsW x
  have hS_in_K : M.side ⊆ interior K1 ∪ interior K2 := by rw [hdec.2.2.2]; exact union_subset_union hS1_K1 hS2_K2
  obtain ⟨ε0,hε0,G0,hG0o,hS_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψs M.side_compact (isOpen_interior.union isOpen_interior) hS_in_K
  obtain ⟨ε1,hε1,G1,hG1o,hS_G1,_,hstay1⟩ := Ψs.uniformConfinement M.side_compact
    (hG0o.inter (isOpen_interior.union isOpen_interior)) (fun x hx => ⟨hS_G0 hx,hS_in_K hx⟩)
  let ε := min ε0 ε1; have hε : 0 < ε := lt_min hε0 hε1
  have hε_0 : ε ≤ ε0 := min_le_left _ _; have hε_1 : ε ≤ ε1 := min_le_right _ _
  let Ucol := G0 ∩ (interior K1 ∪ interior K2) ∩ ρS ⁻¹' Iio ε
  have hUcol : IsOpen Ucol := (hG0o.inter (isOpen_interior.union isOpen_interior)).inter (isOpen_Iio.preimage hρS_sm.continuous)
  have hρS_on1 (x : W U) (hx : x ∈ K1) : ρS x = Real.log (sum1 x / B1.radius) := by
    have hn2 : x ∉ D2 := disjoint_left.1 hdisD (interior_subset (hK1_D1 hx))
    have h2 : ρ2 x = 0 := by dsimp only [ρ2]; split_ifs <;> simp [hn2]
    dsimp only [ρS,ρ1]; rw [if_pos (interior_subset (hK1_D1 hx)),hχ1_one x hx,one_mul,h2,add_zero]
  have hρS_on2 (hnL : 0 < cutIndex O i S.lowerCut) (x : W U) (hx : x ∈ K2) :
      ρS x = Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
        (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) := by
    have hn1 : x ∉ D1 := disjoint_right.1 hdisD (interior_subset (hK2_D2 hx))
    have h1 : ρ1 x = 0 := by dsimp only [ρ1]; rw [if_neg hn1]
    dsimp only [ρS,ρ2]; rw [dif_pos hnL,if_pos (interior_subset (hK2_D2 hx)),hχ2_one x hx,one_mul,h1,zero_add]
  have hK1_box : ∀ y ∈ K1, y ∈ B1.localBox.region := fun y hy => C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)
  have hdf1 : ∀ y ∈ K1, mvfderiv nativeModel B1.depths.cut y (Wside y) = B1.depths.cut y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box y hy))).1
  have hdg1 : ∀ y ∈ K1, mvfderiv nativeModel (ridgeDepth O i j1.1) y (Wside y) = ridgeDepth O i j1.1 y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box y hy))).2.1
  have hK2_box (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, y ∈ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region := fun y hy => by
    have hU2e : U2p = _ := dif_pos hnL; exact (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)
  have hK2_empty (hnL : ¬ 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, False := fun y hy => by
    have hU2e : U2p = ∅ := dif_neg hnL; exact hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))
  have hdf2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, mvfderiv nativeModel (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y (Wside y) =
      (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y := fun y hy => by
    rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField (chosenBox O i _ hnL) y := by dsimp only [W2]; rw [dif_pos hnL]
    rw [hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL y hy))).1
  have hdg2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, mvfderiv nativeModel (ridgeDepth O i (!S.lowerEnd)) y (Wside y) =
      ridgeDepth O i (!S.lowerEnd) y := fun y hy => by
    rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField (chosenBox O i _ hnL) y := by dsimp only [W2]; rw [dif_pos hnL]
    rw [hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL y hy))).2.1
  have hstay0_swap : MapsTo Ψs.flow (Icc (-ε0) ε0 ×ˢ G0) (interior K2 ∪ interior K1) := fun p hp => (hstay0 hp).symm
  refine ⟨collaredFace_of_flow DS M.side_in hS_ne DFS hρS_sm Ψs hε hUcol
    (fun x hx => ⟨⟨hS_G0 hx,hS_in_K hx⟩,by
      change ρS x < ε
      rcases (hdec.2.2.2 ▸ hx : x ∈ S1 ∪ S2) with h1 | h2
      · rw [hρS_on1 x (interior_subset (hS1_K1 h1)),((hlow_f x (hdec.1 h1)).2.1.1 hx).2,div_self B1.radius_pos.ne',Real.log_one]; exact hε
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          rw [hρS_on2 hnL x (interior_subset (hS2_K2 h2)),((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hdec.2.1 hnL h2)).2.1.1 hx).2,div_self B2.radius_pos.ne',Real.log_one]; exact hε
        · rw [hdec.2.2.1 hnL] at h2; exact h2.elim⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) (inter_subset_left.trans inter_subset_left)))
    ?_ (fun x hx => hx.2.2) ?_ ?_ ?_⟩
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · rw [hρS_on1 x (interior_subset hk1)]
      exact Real.log_nonneg ((one_le_div B1.radius_pos).2 ((hlow_f x (hK1_box x (interior_subset hk1))).1.1 hxM).2.2)
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        rw [hρS_on2 hnL x (interior_subset hk2)]
        exact Real.log_nonneg ((one_le_div B2.radius_pos).2 ((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hK2_box hnL x (interior_subset hk2))).1.1 hxM).2.2)
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · have hbox := hK1_box x (interior_subset hk1)
      rw [hρS_on1 x (interior_subset hk1),(hlow_f x hbox).2.1,and_iff_right hxM]
      exact log_div_zero_iff B1.radius_pos ((hlow_f x hbox).1.1 hxM).2.2
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hbox := hK2_box hnL x (interior_subset hk2)
        rw [hρS_on2 hnL x (interior_subset hk2),(hhf x hbox).2.1,and_iff_right hxM]
        exact log_div_zero_iff B2.radius_pos ((hhf x hbox).1.1 hxM).2.2
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · rintro x ⟨hxM,⟨hxG0,hk1 | hk2⟩,hρlt⟩
    · have hρlt' : ρS x < ε := hρlt
      have hcar := (hlow_f x (hK1_box x (interior_subset hk1))).1.1 hxM
      have hρe := hρS_on1 x (interior_subset hk1)
      have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B1.radius_pos).2 hcar.2.2)
      have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K1 := fun s hs =>
        interior_subset (stay_in_component Ψs hdisK hstay0 hxG0 hk1 ⟨by linarith,le_rfl⟩
          (fun u hu => ⟨by linarith [hu.1,hρlt',hε_0],by linarith [hu.2,hε0]⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hsum_pos : 0 < sum1 x := by change 0 < ridgeDepth O i j1.1 x - B1.depths.cut x; linarith [hcar.2.2,B1.radius_pos]
      have hexp : Real.exp (-ρS x) = B1.radius / sum1 x := by
        rw [hρe,Real.exp_neg,Real.exp_log (div_pos hsum_pos B1.radius_pos),inv_div]
      have hsum_t : ridgeDepth O i j1.1 (Ψs.flow (-ρS x,x)) - B1.depths.cut (Ψs.flow (-ρS x,x)) = B1.radius := by
        rw [hg_t,hf_t,← mul_sub,hexp]; exact div_mul_cancel₀ _ hsum_pos.ne'
      exact (hlow_f _ (hK1_box _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).2.1.2
        ⟨(hlow_f _ (hK1_box _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).1.2
          ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
           by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hρlt' : ρS x < ε := hρlt
        have hcar := (hhf x (hK2_box hnL x (interior_subset hk2))).1.1 hxM
        have hρe := hρS_on2 hnL x (interior_subset hk2)
        have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B2.radius_pos).2 hcar.2.2)
        have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K2 := fun s hs =>
          interior_subset (stay_in_component Ψs hdisK.symm hstay0_swap hxG0 hk2 ⟨by linarith,le_rfl⟩
            (fun u hu => ⟨by linarith [hu.1,hρlt',hε_0],by linarith [hu.2,hε0]⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hsum_pos : 0 < ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x := by linarith [hcar.2.2,B2.radius_pos]
        have hexp : Real.exp (-ρS x) = B2.radius / (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) := by
          rw [hρe,Real.exp_neg,Real.exp_log (div_pos hsum_pos B2.radius_pos),inv_div]
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (-ρS x,x)) + B2.depths.cut (Ψs.flow (-ρS x,x)) = B2.radius := by
          rw [hg_t,hf_t,← mul_add,hexp]; exact div_mul_cancel₀ _ hsum_pos.ne'
        exact (hhf _ (hK2_box hnL _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).2.1.2
          ⟨(hhf _ (hK2_box hnL _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).1.2
            ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
             by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · intro a ha t ht
    have hst_G := hstay1 ⟨⟨by linarith [ht.1,hε1],ht.2.le.trans hε_1⟩,hS_G1 ha⟩
    rcases (hdec.2.2.2 ▸ ha : a ∈ S1 ∪ S2) with h1 | h2
    · have hcar := (hlow_f a (hdec.1 h1)).1.1 (M.side_in ha)
      have hsum_a : sum1 a = B1.radius := ((hlow_f a (hdec.1 h1)).2.1.1 ha).2
      have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K1 := fun s hs =>
        interior_subset (stay_in_component Ψs hdisK hstay0 (hS_G0 ha) (hS1_K1 h1) ⟨le_rfl,ht.1⟩
          (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans hε_0)⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hsum_t : sum1 (Ψs.flow (t,a)) = Real.exp t * B1.radius := by
        dsimp only [sum1]; rw [hg_t,hf_t,← mul_sub]; exact congrArg (Real.exp t * ·) hsum_a
      have hρ_t : ρS (Ψs.flow (t,a)) = t := by
        rw [hρS_on1 _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B1.radius_pos.ne',Real.log_exp]
      have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hlow_f _ (hK1_box _ (hst t ⟨ht.1,le_rfl⟩))).1.2
        ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
         by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,
         by change B1.radius ≤ sum1 _; rw [hsum_t]; exact le_mul_of_one_le_left B1.radius_pos.le (Real.one_le_exp ht.1)⟩
      exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hcar := (hhf a (hdec.2.1 hnL h2)).1.1 (M.side_in ha)
        have hsum_a : ridgeDepth O i (!S.lowerEnd) a + B2.depths.cut a = B2.radius := ((hhf a (hdec.2.1 hnL h2)).2.1.1 ha).2
        have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K2 := fun s hs =>
          interior_subset (stay_in_component Ψs hdisK.symm hstay0_swap (hS_G0 ha) (hS2_K2 h2) ⟨le_rfl,ht.1⟩
            (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans hε_0)⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (t,a)) + B2.depths.cut (Ψs.flow (t,a)) = Real.exp t * B2.radius := by
          rw [hg_t,hf_t,← mul_add,hsum_a]
        have hρ_t : ρS (Ψs.flow (t,a)) = t := by
          rw [hρS_on2 hnL _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B2.radius_pos.ne',Real.log_exp]
        have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hhf _ (hK2_box hnL _ (hst t ⟨ht.1,le_rfl⟩))).1.2
          ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
           by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,
           by rw [hsum_t]; exact le_mul_of_one_le_left B2.radius_pos.le (Real.one_le_exp ht.1)⟩
        exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
      · rw [hdec.2.2.1 hnL] at h2; exact h2.elim


-- ===== dev/probe/H2NA3R2.lean =====
/-- Lower face collar on a pushed raw chamber via `nativeFlow_reverse C.flow`. -/
theorem chamber_lower_collar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    {K_DS : Set (W U)} (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFL : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).lower,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).lower a)
    (hL_ne : (markImage (rawMotionAt O i) S.rawMarking).lower.Nonempty)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside_stay : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).lower}) := by
  classical
  let M := markImage (rawMotionAt O i) S.rawMarking
  let Ψ := nativeFlow_reverse C.flow
  obtain ⟨ε0,hε0,G0,hG0o,hL_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψ M.lower_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
  obtain ⟨ε1,hε1,G1,hG1o,hL_G1,_,hstay1⟩ := Ψ.uniformConfinement M.lower_compact (hG0o.inter isOpen_interior)
    (fun x hx => ⟨hL_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx))⟩)
  let ε := min (1/4 : ℝ) (min ε0 ε1); have hε : 0 < ε := lt_min (by norm_num) (lt_min hε0 hε1)
  have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_q : ε ≤ 1/4 := min_le_left _ _
  let Ucol := G0 ∩ C.germ.height ⁻¹' Iio ε
  have hUcol : IsOpen Ucol := hG0o.inter (isOpen_Iio.preimage C.germ.smooth.continuous)
  refine ⟨collaredFace_of_flow DS M.lower_in hL_ne DFL C.germ.smooth Ψ hε hUcol
    (fun x hx => ⟨hL_G0 hx,by change C.germ.height x < ε; rw [C.germ.height_low x hx]; exact hε⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
    (fun x hx => (C.germ.height_range x hx.1).1) (fun x hx => hx.2.2)
    (fun x hx => (C.hlow_iff x hx.1).symm) ?_ ?_⟩
  · rintro x ⟨hxM,hxG0,hxh⟩
    have hxh' : C.germ.height x < ε := hxh
    have hhr := C.germ.height_range x hxM
    have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs => by
      have h1 := hstay0 ⟨show -s ∈ Icc (-ε0) ε0 from ⟨by linarith [hs.2,hxh',hε_0],by linarith [hs.1,hε0]⟩,hxG0⟩
      simpa [Ψ,nativeFlow_reverse] using interior_subset h1
    have hall := chamber_low_flow_stays O i S hnU C hfr hside_stay hxM (by linarith [hxh',hε_q]) hstayK
    change C.flow.flow (- -C.germ.height x,x) ∈ M.lower
    rw [neg_neg]; exact (C.hlow_iff _ (hall _ ⟨hhr.1,le_rfl⟩).1).1 (by rw [(hall _ ⟨hhr.1,le_rfl⟩).2,sub_self])
  · intro a ha t ht
    have hstayG : ∀ s ∈ Icc 0 t, Ψ.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
      hstay1 ⟨⟨by linarith [hs.1,hε1],hs.2.trans (ht.2.le.trans hε_1)⟩,hL_G1 ha⟩
    have hrate : ∀ y ∈ C.K_bdry, mvfderiv nativeModel C.germ.height y (-C.V_nat y) = 1 := fun y hy => by
      rw [map_neg,C.hV_unit y hy,neg_neg]
    have hht : ∀ s ∈ Icc 0 t, C.germ.height (Ψ.flow (s,a)) = s := fun s hs => by
      have := nativeFlow_deriv_const Ψ C.germ.smooth hrate ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
      rw [C.germ.height_low a ha,zero_add,one_mul] at this; exact this
    have hcar_t : Ψ.flow (t,a) ∈ M.carrier := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [Ψ.zero]; exact M.lower_in ha
      by_cases haS : a ∈ M.side
      · exact M.side_in (hside_stay a haS (-t) ⟨by rw [C.germ.height_low a ha]; linarith [ht.2,hε_q],by rw [C.germ.height_low a ha]; linarith⟩)
      · obtain ⟨hcar_g,_⟩ := C.hlow_germ a ⟨ha,haS⟩
        have hcont : Continuous (fun s => Ψ.flow (s,a)) := (nativeFlow_curve_smooth Ψ a).continuous
        have hev : ∀ᶠ s in 𝓝 (0:ℝ), Ψ.flow (s,a) ∈ M.carrier ↔ 0 ≤ C.germ.height (Ψ.flow (s,a)) :=
          hcont.continuousAt.eventually (by rw [Ψ.zero]; exact hcar_g)
        obtain ⟨r,hr,hbr⟩ := Metric.eventually_nhds_iff.1 hev
        let t1 := min (t / 2) (r / 2)
        have ht1_pos : 0 < t1 := lt_min (by positivity) (by positivity)
        have ht1_lt : t1 < t := (min_le_left _ _).trans_lt (by linarith)
        have ht1_int : Ψ.flow (t1,a) ∈ interior M.carrier := by
          have h1 : Ψ.flow (t1,a) ∈ M.carrier := (hbr (show dist t1 0 < r by
            rw [Real.dist_eq,sub_zero,abs_of_pos ht1_pos]; exact (min_le_right _ _).trans_lt (by linarith))).2
            (by rw [hht t1 ⟨ht1_pos.le,ht1_lt.le⟩]; exact ht1_pos.le)
          by_contra hni; have hb := hfr ⟨subset_closure h1,hni⟩; rw [M.boundary_eq] at hb
          have hh1 := hht t1 ⟨ht1_pos.le,ht1_lt.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith
          · have hback := hside_stay _ hsi t1 ⟨by linarith,by linarith⟩
            change C.flow.flow (t1,C.flow.flow (-t1,a)) ∈ M.side at hback
            rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith [ht1_lt,ht.2,hε_q]
        refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
        have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
        rcases hb with (hl | hsi) | hu
        · have := C.germ.height_low _ hl; linarith [ht1_pos,hs.1]
        · have hback := hside_stay _ hsi s ⟨by linarith,by linarith⟩
          change C.flow.flow (s,C.flow.flow (-s,a)) ∈ M.side at hback
          rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
        · have := C.germ.height_high _ hu; linarith [hs.2,ht.2,hε_q]
    exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change C.germ.height (Ψ.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; exact ht.2⟩,
      hht t ⟨ht.1,le_rfl⟩⟩

/-- Upper face collar on a pushed raw chamber via `C.flow`. -/
theorem chamber_upper_collar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    {K_DS : Set (W U)} (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFU : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).upper,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).upper a)
    (hU_ne : (markImage (rawMotionAt O i) S.rawMarking).upper.Nonempty)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside_stay : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).upper}) := by
  classical
  let M := markImage (rawMotionAt O i) S.rawMarking
  let ρU : W U → ℝ := fun x => 1 - C.germ.height x
  have hρU_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρU := contMDiff_const.sub C.germ.smooth
  obtain ⟨ε0,hε0,G0,hG0o,hU_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube C.flow M.upper_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
  obtain ⟨ε1,hε1,G1,hG1o,hU_G1,_,hstay1⟩ := C.flow.uniformConfinement M.upper_compact (hG0o.inter isOpen_interior)
    (fun x hx => ⟨hU_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inr hx)⟩)
  let ε := min (1/4 : ℝ) (min ε0 ε1); have hε : 0 < ε := lt_min (by norm_num) (lt_min hε0 hε1)
  have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_q : ε ≤ 1/4 := min_le_left _ _
  let Ucol := G0 ∩ ρU ⁻¹' Iio ε
  have hUcol : IsOpen Ucol := hG0o.inter (isOpen_Iio.preimage hρU_sm.continuous)
  refine ⟨collaredFace_of_flow DS M.upper_in hU_ne DFU hρU_sm C.flow hε hUcol
    (fun x hx => ⟨hU_G0 hx,by change 1 - C.germ.height x < ε; rw [C.germ.height_high x hx,sub_self]; exact hε⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
    (fun x hx => sub_nonneg.2 (C.germ.height_range x hx.1).2) (fun x hx => hx.2.2)
    (fun x hx => (C.hhigh_iff x hx.1).symm.trans (by constructor <;> intro h <;> linarith)) ?_ ?_⟩
  · rintro x ⟨hxM,hxG0,hxh⟩
    have hxh' : 1 - C.germ.height x < ε := hxh
    have hhr := C.germ.height_range x hxM
    have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
      interior_subset (hstay0 ⟨⟨by linarith [hs.1,hxh',hε_0],by linarith [hs.2,hε0]⟩,hxG0⟩)
    have hall := chamber_high_flow_stays O i S hnU C hfr hside_stay hxM (by linarith [hxh',hε_q]) hstayK
    have hneg : -ρU x = C.germ.height x - 1 := by dsimp only [ρU]; ring
    rw [hneg]; exact (C.hhigh_iff _ (hall _ ⟨le_rfl,by linarith [hhr.2]⟩).1).1 (by rw [(hall _ ⟨le_rfl,by linarith [hhr.2]⟩).2]; ring)
  · intro a ha t ht
    have hstayG : ∀ s ∈ Icc 0 t, C.flow.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
      hstay1 ⟨⟨by linarith [hs.1,hε1],hs.2.trans (ht.2.le.trans hε_1)⟩,hU_G1 ha⟩
    have hht : ∀ s ∈ Icc 0 t, C.germ.height (C.flow.flow (s,a)) = 1 - s := fun s hs => by
      have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
      rw [C.germ.height_high a ha] at this; linarith
    have hcar_t : C.flow.flow (t,a) ∈ M.carrier := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [C.flow.zero]; exact M.upper_in ha
      by_cases haS : a ∈ M.side
      · exact M.side_in (hside_stay a haS t ⟨by rw [C.germ.height_high a ha]; linarith,by rw [C.germ.height_high a ha]; linarith [ht.2,hε_q]⟩)
      · obtain ⟨hcar_g,_⟩ := C.hhigh_germ a ⟨ha,haS⟩
        have hcont : Continuous (fun s => C.flow.flow (s,a)) := (nativeFlow_curve_smooth C.flow a).continuous
        have hev : ∀ᶠ s in 𝓝 (0:ℝ), C.flow.flow (s,a) ∈ M.carrier ↔ C.germ.height (C.flow.flow (s,a)) ≤ 1 :=
          hcont.continuousAt.eventually (by rw [C.flow.zero]; exact hcar_g)
        obtain ⟨r,hr,hbr⟩ := Metric.eventually_nhds_iff.1 hev
        let t1 := min (t / 2) (r / 2)
        have ht1_pos : 0 < t1 := lt_min (by positivity) (by positivity)
        have ht1_lt : t1 < t := (min_le_left _ _).trans_lt (by linarith)
        have ht1_int : C.flow.flow (t1,a) ∈ interior M.carrier := by
          have h1 : C.flow.flow (t1,a) ∈ M.carrier := (hbr (show dist t1 0 < r by
            rw [Real.dist_eq,sub_zero,abs_of_pos ht1_pos]; exact (min_le_right _ _).trans_lt (by linarith))).2
            (by rw [hht t1 ⟨ht1_pos.le,ht1_lt.le⟩]; linarith)
          by_contra hni; have hb := hfr ⟨subset_closure h1,hni⟩; rw [M.boundary_eq] at hb
          have hh1 := hht t1 ⟨ht1_pos.le,ht1_lt.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith [ht1_lt,ht.2,hε_q]
          · have hback := hside_stay _ hsi (-t1) ⟨by linarith,by linarith⟩
            rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith
        refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
        have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
        rcases hb with (hl | hsi) | hu
        · have := C.germ.height_low _ hl; linarith [hs.2,ht.2,hε_q]
        · have hback := hside_stay _ hsi (-s) ⟨by linarith,by linarith⟩
          rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
        · have := C.germ.height_high _ hu; linarith [ht1_pos,hs.1]
    exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change 1 - C.germ.height (C.flow.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; linarith [ht.2]⟩,
      by change 1 - C.germ.height (C.flow.flow (t,a)) = t; rw [hht t ⟨ht.1,le_rfl⟩]; ring⟩

/-- Assemble `ComponentCollarData` on any pushed raw chamber `S`. -/
theorem chamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU) (B : A3ProtectedBands C.germ)
    (hcharts : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, HasMarkChart x)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    Nonempty (ComponentCollarData (markImage (rawMotionAt O i) S.rawMarking)) := by
  classical
  let M := markImage (rawMotionAt O i) S.rawMarking
  let K_DS := (uniformShellCharts hcharts).1
  let DS : ∀ x : M.carrier, ShellLocalChart K_DS x := (uniformShellCharts hcharts).2
  let piece : CorneredPiece M.carrier := ⟨shellChartedSpace DS,shellIsManifold DS,shellInclusionSmooth DS,shellInclusionTangent DS⟩
  have hfaces := chamber_faceCharts O i S hnU C hcrossU hcrossL hrawU hrawL
  let DFL : ∀ a : M.lower, FaceLocalChart M.lower a := fun a => Classical.choice (hfaces.1 a)
  let DFU : ∀ a : M.upper, FaceLocalChart M.upper a := fun a => Classical.choice (hfaces.2.1 a)
  let DFS : ∀ a : M.side, FaceLocalChart M.side a := fun a => Classical.choice (hfaces.2.2 a)
  have hS_ne : M.side.Nonempty := chamber_side_nonempty O i S hnU
  obtain ⟨hL_ne,hU_ne⟩ := a3_marked_residents hS_ne
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hstays := chamber_side_flow_stays O i S hnU C hcrossU hcrossL hrawU hrawL
  have hside_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; rcases hy with h1 | h2
    · exact Or.inl (hstays.1 y h1 t ht).1
    · exact Or.inr (hstays.2 y h2 t ht).1
  obtain ⟨hlow⟩ := chamber_lower_collar O i S hnU C DS DFL hL_ne hfr hside_stay
  obtain ⟨hupp⟩ := chamber_upper_collar O i S hnU C DS DFU hU_ne hfr hside_stay
  obtain ⟨hside⟩ := chamber_side_collar O i S hnU C DS DFS hS_ne hcrossU hcrossL hrawU hrawL
  exact ⟨⟨piece,hlow,hupp,hside,C.germ,B⟩⟩

/-- Gate root T1: `ComponentCollarData` on `yChamber O i` for every `i : ℕ` (including `0`). -/
theorem yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (yChamber O i)) := by
  obtain ⟨C⟩ := yChamber_flowData O i
  obtain ⟨B⟩ := chamber_protectedBands_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C
    (yChamber_frontier O i) (ySpec_bevel_cross O i).1 (fun _ => (ySpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
  exact chamber_collarData_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C B
    (yChamber_hasMarkChart O i) (yChamber_frontier O i) (ySpec_bevel_cross O i).1
    (fun _ => (ySpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)

/-- Gate root T2: `ComponentCollarData` on `qChamber O i` for every `i : ℕ` (including `0`). -/
theorem qChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (qChamber O i)) := by
  obtain ⟨C⟩ := qChamber_flowData O i
  obtain ⟨B⟩ := chamber_protectedBands_exists O i (qSpec O i) (qSpec_upperCut_pos O i) C
    (qChamber_frontier O i) (qSpec_bevel_cross O i).1 (fun _ => (qSpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
  exact chamber_collarData_exists O i (qSpec O i) (qSpec_upperCut_pos O i) C B
    (qChamber_hasMarkChart O i) (qChamber_frontier O i) (qSpec_bevel_cross O i).1
    (fun _ => (qSpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)

/-- Gate root T3: unconditional A3 on the canonical layout R2 (`jointLayoutR2 O B X`). -/
theorem a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ A : JointMarkSupply (jointLayoutR2 O B X),
      A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
        (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
          closure (jointYInputFrom A i).boundaryData.N) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
        (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
          closure (jointQInputFrom A i).boundaryData.N) :=
  a3_on_jointR2_of_chambers O B X (yChamber_collarData_exists O) (qChamber_collarData_exists O)


end Poincare4D.H2N
