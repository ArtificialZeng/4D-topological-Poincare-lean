import H2NChamberGermR2

/-! Flow continuity, topological ray/component invariance helpers, sublevel closure,
side-tube lemma, and bevel-field zero criterion on pushed raw chambers. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S DifferentialGeometry.Topology NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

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

end Poincare4D.H2N
