import H2NChamberGermR2

/-! Flow continuity, closed-set path invariance, compact margin, flow-tube, and
sublevel-closure helpers for pushed raw chambers `yChamber` and `qChamber`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem nativeFlow_continuous {V : NativeField U} (F : NativeFlowFamily V) (hK : IsCompact (tsupport V)) :
    Continuous F.flow := by
  obtain ⟨δ,hδ,G,hG,hKG,hCG,_⟩ := F.uniformConfinement hK isOpen_univ (subset_univ _)
  have hstrip : ContinuousOn F.flow (Ioo (-δ) δ ×ˢ univ) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    by_cases hx : x ∈ G
    · exact (hCG.continuousAt (Filter.mem_of_superset ((isOpen_Ioo.prod hG).mem_nhds ⟨ht,hx⟩)
        (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))).continuousWithinAt
    · have hnt : x ∉ tsupport V := fun h => hx (hKG h)
      refine (continuous_snd.continuousAt.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds ⟨trivial,hnt⟩] with p hp
      exact (F.fixed p.2 hp.2 p.1).symm
  have hslice_small : ∀ s ∈ Ioo (-δ) δ, Continuous (fun x => F.flow (s,x)) := fun s hs =>
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := F.flow) (f := fun y : W U => (s,y))
      (hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩))
      (continuous_const.prodMk continuous_id).continuousAt
  have hslice : ∀ t : ℝ, Continuous (fun x => F.flow (t,x)) := fun t => by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t| / δ)
    let N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by dsimp only [N]; positivity
    have hs : t / N ∈ Ioo (-δ) δ := by
      rw [mem_Ioo,← abs_lt,abs_div,abs_of_pos hN,div_lt_iff₀ hN]
      have h1 : |t| < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn
      dsimp only [N]; nlinarith [hδ]
    have hpow : ∀ k : ℕ, Continuous (fun x => F.flow ((k : ℝ) * (t / N),x)) := by
      intro k; induction k with
      | zero =>
        have h0 : (fun x : W U => F.flow (((0 : ℕ) : ℝ) * (t / N),x)) = id := by funext x; simp [F.zero]
        rw [h0]; exact continuous_id
      | succ k ih =>
        have hstep : (fun x => F.flow (((k + 1 : ℕ) : ℝ) * (t / N),x)) =
            (fun y => F.flow (t / N,y)) ∘ (fun x => F.flow ((k : ℝ) * (t / N),x)) := by
          funext x; change F.flow _ = F.flow (t / N,F.flow ((k : ℝ) * (t / N),x))
          rw [← F.add]; congr 1; push_cast; ring
        rw [hstep]; exact (hslice_small _ hs).comp ih
    have hfin : (fun x : W U => F.flow (t,x)) = (fun x : W U => F.flow ((((n + 1 : ℕ) : ℝ) * (t / N)),x)) := by
      funext x; refine congrArg F.flow (Prod.ext ?_ rfl)
      rw [Nat.cast_add,Nat.cast_one]; exact (mul_div_cancel₀ t hN.ne').symm
    rw [hfin]; exact hpow (n + 1)
  rw [continuous_iff_continuousAt]; rintro ⟨t0,x0⟩
  have h0' : ContinuousAt F.flow (t0 - t0,F.flow (t0,x0)) := by
    rw [sub_self]; exact hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith,hδ⟩,trivial⟩)
  have hcomp : ContinuousAt (fun p : ℝ × W U => (p.1 - t0,F.flow (t0,p.2))) (t0,x0) :=
    ((continuous_fst.sub continuous_const).prodMk ((hslice t0).comp continuous_snd)).continuousAt
  refine (ContinuousAt.comp (g := F.flow) (f := fun p : ℝ × W U => (p.1 - t0,F.flow (t0,p.2))) h0' hcomp).congr ?_
  exact Eventually.of_forall fun p => by
    change F.flow (p.1 - t0,F.flow (t0,p.2)) = F.flow (p.1,p.2); rw [← F.add,sub_add_cancel]

theorem closed_mem_right_of_Ico {S : Set (W U)} (hS : IsClosed S) {γ : ℝ → W U}
    (hγ : Continuous γ) {a b : ℝ} (hab : a < b) (hIco : ∀ s ∈ Ico a b, γ s ∈ S) : γ b ∈ S := by
  let seq : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 2)
  have h0 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n => γ (seq n)) atTop (𝓝 (γ b)) :=
    hγ.continuousAt.tendsto.comp (by simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub h0)
  refine hS.mem_of_tendsto htend (Eventually.of_forall fun n => ?_)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hab) hn2
  have hle : (b - a) / ((n : ℝ) + 2) ≤ b - a :=
    div_le_self (sub_nonneg.2 hab.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hIco (seq n) ⟨by dsimp only [seq]; linarith,by dsimp only [seq]; linarith⟩

theorem path_stays_in_closed {S : Set (W U)} (hS : IsClosed S) {γ : ℝ → W U} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (hstart : γ a ∈ interior S) (hnofr : ∀ t ∈ Ico a b, γ t ∉ frontier S) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  have hcov : Ico a b ⊆ γ ⁻¹' interior S ∪ γ ⁻¹' Sᶜ := fun t ht => by
    by_cases hi : γ t ∈ interior S
    · exact Or.inl hi
    · exact Or.inr fun hmem => hnofr t ht ⟨subset_closure hmem,hi⟩
  have hIco : ∀ t ∈ Ico a b, γ t ∈ interior S := fun t ht => by
    rcases isPreconnected_Ico.subset_or_subset (isOpen_interior.preimage hγ) (hS.isOpen_compl.preimage hγ)
      (disjoint_left.2 fun _ h1 h2 => h2 (interior_subset h1)) hcov with h1 | h2
    · exact h1 ht
    · exact (h2 ⟨le_rfl,lt_of_le_of_lt ht.1 ht.2⟩ (interior_subset hstart)).elim
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le hab with rfl | hab'
    · exact interior_subset hstart
    · exact closed_mem_right_of_Ico hS hγ hab' fun s hs => interior_subset (hIco s hs)
  · exact interior_subset (hIco t ⟨ht.1,hlt⟩)

theorem pos_margin_on {K A : Set (W U)} {f : W U → ℝ} {r : ℝ} (hK : IsCompact K) (hA : IsOpen A)
    (hf : Continuous f) (hgt : ∀ x ∈ K \ A, r < f x) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, f x ≤ r + ε → x ∈ A := by
  by_cases hne : (K \ A).Nonempty
  · obtain ⟨x0,hx0,hmin⟩ := (hK.diff hA).exists_isMinOn hne hf.continuousOn
    have h0 : r < f x0 := hgt x0 hx0
    refine ⟨(f x0 - r) / 2,by linarith,fun x hx hle => ?_⟩
    by_contra hna; have hle' : f x0 ≤ f x := hmin ⟨hx,hna⟩; linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1,one_pos,fun x hx _ => ?_⟩
    by_contra hna; cases (hne ▸ ⟨hx,hna⟩ : x ∈ (∅ : Set (W U)))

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
  have hce : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm x).continuousAt (Filter.mem_of_superset (V.isOpen.mem_nhds hV) fun z hz => (hread z hz).1)
  have hcont_c : ContinuousAt (fun t : ℝ => e.symm (e x + t • v)) 0 :=
    ContinuousAt.comp (g := e.symm) (f := fun t : ℝ => e x + t • v) (x := (0 : ℝ))
      (by simpa using hce) (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have ht0 : e.symm (e x + (0:ℝ) • v) = x := by simp [e.left_inv (mem_extChartAt_source x)]
  have htend : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] (0:ℝ)) (𝓝 x) :=
    (by simpa [e.left_inv (mem_extChartAt_source x)] using hcont_c.tendsto : Tendsto _ (𝓝 (0:ℝ)) (𝓝 x)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin,hcomp.tendsto_slope_zero_right.eventually (gt_mem_nhds hv),
    htend.eventually (hUo.mem_nhds hxU)] with t (ht : 0 < t) hsl htu
  refine ⟨htu,?_⟩
  change f (e.symm (e x + t • v)) < c
  simp only [zero_add,smul_eq_mul,ht0,hfx] at hsl
  have hneg : f (e.symm (e x + t • v)) - c < 0 := by
    by_contra hge; push Not at hge; exact hsl.not_ge (mul_nonneg (inv_nonneg.2 ht.le) hge)
  linarith

theorem bevelVertField_eq_zero_of_sum_zero {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole}
    {C : Set (W U)} (B : ActualRidgeBox O i j C) (capLower : Bool) {y : W U}
    (h0 : bevelHeightSum capLower (B.depths.cut y, ridgeDepth O i j.1 y) = 0) :
    bevelVertField B capLower y = 0 := by
  cases capLower <;> simp [bevelVertField,h0]

theorem chamber_side_tube {V : NativeField U} (F : NativeFlowFamily V) (hfl_cont : Continuous F.flow)
    {h : W U → ℝ} (hh_cont : Continuous h) {Sinv Kinv : Set (W U)} (hS_in : Sinv ⊆ interior Kinv)
    (hS_stay : ∀ x ∈ Sinv, ∀ t ∈ Icc (h x - 1) (h x), F.flow (t,x) ∈ interior Kinv) :
    ∃ W : Set (W U), IsOpen W ∧ Sinv ⊆ W ∧ W ⊆ interior Kinv ∧
      ∀ x ∈ W, ∀ t ∈ Icc (h x - 1) (h x), F.flow (t,x) ∈ interior Kinv := by
  have hpt (x : Sinv) : ∃ Gx : Set (W U), IsOpen Gx ∧ x.val ∈ Gx ∧ Gx ⊆ interior Kinv ∧
      ∀ y ∈ Gx, ∀ t ∈ Icc (h y - 1) (h y), F.flow (t,y) ∈ interior Kinv := by
    have hsub : Icc (h x.val - 1) (h x.val) ×ˢ ({x.val} : Set (W U)) ⊆
        F.flow ⁻¹' interior Kinv := by
      rintro ⟨t,y⟩ hty
      have ht : t ∈ Icc (h x.val - 1) (h x.val) := hty.1
      have hy : y = x.val := hty.2
      subst hy; exact hS_stay x.val x.property t ht
    obtain ⟨T,G,hT,hG,hIT,hxG,hTG⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
      (isOpen_interior.preimage hfl_cont) hsub
    obtain ⟨η,hη,hIη⟩ : ∃ η > (0 : ℝ), Icc (h x.val - 1 - η) (h x.val + η) ⊆ T := by
      obtain ⟨r,hr,hbr⟩ := (isCompact_Icc : IsCompact (Icc (h x.val - 1) (h x.val))).exists_thickening_subset_open hT hIT
      refine ⟨r / 2,by positivity,fun t ht => hbr ?_⟩
      rw [Metric.mem_thickening_iff]
      let t0 := max (h x.val - 1) (min (h x.val) t)
      refine ⟨t0,⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,?_⟩
      rw [Real.dist_eq,abs_lt]
      have h1 : h x.val - 1 - r / 2 ≤ t := ht.1; have h2 : t ≤ h x.val + r / 2 := ht.2
      by_cases hlt : t ≤ h x.val - 1
      · have ht0 : t0 = h x.val - 1 := by dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_left hlt]
        rw [ht0]; constructor <;> linarith
      · by_cases hgt : h x.val ≤ t
        · have ht0 : t0 = h x.val := by dsimp only [t0]; rw [min_eq_left hgt,max_eq_right (by linarith)]
          rw [ht0]; constructor <;> linarith
        · have ht0 : t0 = t := by dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
          rw [ht0]; constructor <;> linarith
    let Gx := G ∩ interior Kinv ∩ h ⁻¹' Ioo (h x.val - η) (h x.val + η)
    refine ⟨Gx,(hG.inter isOpen_interior).inter (isOpen_Ioo.preimage hh_cont),
      ⟨⟨hxG (mem_singleton x.val),hS_in x.property⟩,⟨by linarith,by linarith⟩⟩,fun _ hw => hw.1.2,
      fun y hy t ht => hTG (mem_prod.2 ⟨hIη ⟨by linarith [hy.2.1,ht.1],by linarith [hy.2.2,ht.2]⟩,hy.1.1⟩)⟩
  choose Gx hGo hGx hGK hGstay using hpt
  refine ⟨⋃ x : Sinv, Gx x,isOpen_iUnion hGo,fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hGx ⟨x,hx⟩⟩,
    iUnion_subset hGK,fun y hy t ht => by obtain ⟨x,hx⟩ := mem_iUnion.1 hy; exact hGstay x y hx t ht⟩

end Poincare4D.H2N
