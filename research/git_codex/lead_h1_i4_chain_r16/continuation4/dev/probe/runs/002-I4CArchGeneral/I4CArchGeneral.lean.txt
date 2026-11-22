import I4CArchCore

/-!
# General arch obstruction theorem (`I4CArchGeneral`)

Proves unconditionally that whenever a closed neat tail `X` carries a mixed relative 2-disk
`D : (D², S¹) → (X, ∂⁻_n X)` crossing two separated closed pieces `M0, M1` of `frontier X ∩ V_s`,
NO subtracted `HandleSiteR2` batch `S` (of ANY `k`, ANY placement) inside compact-closure `O`
can kill the specific relative homology class `integralRelativeHomologyMap 2 D hD_maps w`
(hence `integralRelativeHomologyMap 2 (id X) (subset_minusBoundary_traceMinus n Res.nested) ≠ 0`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- General arch obstruction at the level of a SPECIFIC relative 2-disk class `w`:
NO subtracted `HandleSiteR2` batch `S` (of ANY `k`, ANY placement) can send `D_*(w)` to `0`. -/
theorem arch_obstruction_disk_class_ne_zero (R : OriginalRealization U) {n b_ext : ℕ}
    {X M0 M1 : Set (W U)} {N : NeatFrontier U X}
    (hM0_cl : IsClosed M0) (hM1_cl : IsClosed M1) (hM_disj : Disjoint M0 M1)
    (hM_cov : frontier X ∩ sideSet U (minusSide n) ⊆ M0 ∪ M1)
    (u : C(W U, ℝ)) (hu_range : ∀ w, u w ∈ Icc (0 : ℝ) 1)
    (hu0 : ∀ w ∈ M0, u w = 0) (hu1 : ∀ w ∈ M1, u w = 1)
    (D : C(CXDiskTwo, X)) (hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n X))
    (hD_plus : (D ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩).val ∈ M0)
    (hD_minus : (D ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩).val ∈ M1)
    (hD_up : ∀ z : ArchS1, 0 ≤ z.val 1 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ X ∩ sideSet U (minusSide n))
    (hD_down : ∀ z : ArchS1, z.val 1 ≤ 0 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X)
    (w : integralRelativeHomology 2 cxDiskTwoBoundary)
    (hw_ne : ∃ c : integralSingularHomology 1 ArchS1, c ≠ 0 ∧
      integralRelativeConnecting 1 cxDiskTwoBoundary w =
        integralSingularHomologyMap 1
          ⟨fun z : ArchS1 => ⟨⟨z.val, sphere_subset_closedBall z.property⟩, z.property⟩,
            (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ c)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .subtract)
    {O : Set (W U)} (hM0_sub : M0 ∪ closure O ⊆ {w | R.function w < R.inputs.level b_ext})
    (Res : HandleResultR2 X N .subtract S O) :
    integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested)
      (integralRelativeHomologyMap 2 D hD_maps w) ≠ 0 := by
  have hX : IsClosed X := neat_isClosed N
  let s := minusSide n
  let T : Set (W U) := trace .subtract X Res.tail
  have hT_closed : IsClosed T := hX.inter isOpen_interior.isClosed_compl
  obtain ⟨-, H, -, hHmem, hone, hfix, hbot, htop⟩ := Res.retract_core
  let r : C(T, W U) := ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let A : Set (W U) := frontier X ∪ ⋃ i : {i : Fin j // (S i).placement ≠ .half s}, (S i.val).disk
  let B : Set (W U) := X ∩ sideSet U s
  have hA_closed : IsClosed A :=
    isClosed_frontier.union (isClosed_iUnion_of_finite fun i => ((S i.val).hc_disk_isCompact).isClosed)
  have hB_closed : IsClosed B := hX.inter (sideSet_isClosed R s)
  have hAB : A ∩ B ⊆ frontier X ∩ sideSet U s := by
    rintro z ⟨hzA, -, hzS⟩
    rcases hzA with hfr | hD
    · exact ⟨hfr, hzS⟩
    · obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.mp hD
      cases hp : (S i).placement with
      | mixed s' => exact absurd hp (mixed_handleSiteR2_impossible (S i) s')
      | interior =>
        have hst := (S i).in_stratum
        dsimp only [HandleSiteR2.disk] at hzi; rw [hp] at hst hzi
        exact ((sideSet_disjoint_interiorStratum s).le_bot ⟨hzS, hst hzi⟩).elim
      | half s' =>
        have hne : s' ≠ s := fun h => hi (h ▸ hp)
        have hst := (S i).in_stratum
        dsimp only [HandleSiteR2.disk] at hzi; rw [hp] at hst hzi
        exact ((sideSet_disjoint_ne hne).le_bot ⟨hst hzi, hzS⟩).elim
  have hhalf_sub : ∀ i : Fin j, (S i).placement = .half s → (S i).disk ⊆ B := by
    intro i hp z hz
    have hst := (S i).in_stratum
    dsimp only [HandleSiteR2.disk] at hz; rw [hp] at hst hz
    refine ⟨?_, hst hz⟩
    obtain ⟨v, hv, rfl⟩ := hz
    by_cases hva : v ∈ attachArc (.half s) (S i).k
    · exact hX.frontier_subset ((S i).attaching (by rw [hp]; exact ⟨v, hva, rfl⟩))
    · exact interior_subset ((S i).side (by rw [hp]; exact ⟨v, ⟨hv, hva⟩, rfl⟩))
  have hr_cov : ∀ z : T, r z ∈ A ∪ B := by
    intro z
    rcases hone z with hfr | hU
    · exact Or.inl (Or.inl hfr)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hU
      by_cases hp : (S i).placement = .half s
      · exact Or.inr (hhalf_sub i hp hi)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hp⟩, hi⟩))
  have hr_side : ∀ z : T, z.val ∈ sideSet U s → r z ∈ sideSet U s := by
    intro z hz
    cases hs : s with
    | bottom => rw [hs] at hz; exact hbot 1 z hz
    | top => rw [hs] at hz; exact htop 1 z hz
  have hr_mem_X : ∀ z : T, r z ∈ X := fun z => (hHmem 1 z).1
  have hT_off_O : ∀ z ∈ T, z ∉ closure O → z ∈ frontier X := by
    intro z hz hno
    refine ⟨subset_closure hz.1, fun hi => hz.2 ?_⟩
    have hG : IsOpen (interior X ∩ (closure O)ᶜ) := isOpen_interior.inter isClosed_closure.isOpen_compl
    refine mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, ?_, hG, hi, hno⟩
    rintro y ⟨hyi, hyno⟩
    have hyX : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyno (subset_closure ho)⟩
    rw [← Res.outside] at hyX; exact hyX.1
  let C0W : Set (W U) := {z | ∃ hz : z ∈ T, r ⟨z, hz⟩ ∈ M0}
  let C1W : Set (W U) := {z | ∃ hz : z ∈ T, r ⟨z, hz⟩ ∈ M1}
  have hC0W_cl : IsClosed C0W := by
    refine isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hz, _⟩ => hz) ?_
    convert hM0_cl.preimage r.continuous using 1; ext ⟨z, hz⟩; simp [C0W, hz]
  have hC1W_cl : IsClosed C1W := by
    refine isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hz, _⟩ => hz) ?_
    convert hM1_cl.preimage r.continuous using 1; ext ⟨z, hz⟩; simp [C1W, hz]
  have hC01_disj : Disjoint C0W C1W :=
    disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ => hM_disj.le_bot ⟨h0, h1⟩
  have hC0_lt : C0W ⊆ {z | R.function z < R.inputs.level b_ext} := by
    rintro z ⟨hzT, hzM0⟩
    by_cases hco : z ∈ closure O
    · exact hM0_sub (Or.inr hco)
    · have hfr := hT_off_O z hzT hco
      have hfx : r ⟨z, hzT⟩ = z := hfix 1 ⟨z, hzT⟩ (Or.inl hfr)
      rw [hfx] at hzM0; exact hM0_sub (Or.inl hzM0)
  obtain ⟨fB, hfB_range, hfB0, hfB1⟩ :=
    exists_arch_urysohn_separator R hC0W_cl hC1W_cl hC01_disj hC0_lt
  let Tr := traceMinus n X Res.tail
  let TA : Set Tr := {z | ∃ hz : z.val.val ∈ T, r ⟨z.val.val, hz⟩ ∈ A}
  let TB : Set Tr := {z | z.val.val ∈ B ∨ ∃ hz : z.val.val ∈ T, r ⟨z.val.val, hz⟩ ∈ B}
  have hTA_cl : IsClosed TA := by
    let TrT : Set Tr := {z | z.val.val ∈ T}
    have hTrT_cl : IsClosed TrT :=
      hT_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
    refine isClosed_of_isClosed_in_closed hTrT_cl (fun _ ⟨hz, _⟩ => hz) ?_
    let f : TrT → W U := fun z => r ⟨z.val.val.val, z.property⟩
    have hf : Continuous f :=
      r.continuous.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    convert hA_closed.preimage hf using 1
    ext ⟨z, hz⟩; simp only [mem_preimage, mem_setOf_eq, TA, f]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz, h⟩⟩
  have hTB_cl : IsClosed TB := by
    have h1 : IsClosed {z : Tr | z.val.val ∈ B} :=
      hB_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
    let TrT : Set Tr := {z | z.val.val ∈ T}
    have hTrT_cl : IsClosed TrT :=
      hT_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : IsClosed {z : Tr | ∃ hz : z.val.val ∈ T, r ⟨z.val.val, hz⟩ ∈ B} := by
      refine isClosed_of_isClosed_in_closed hTrT_cl (fun _ ⟨hz, _⟩ => hz) ?_
      let f : TrT → W U := fun z => r ⟨z.val.val.val, z.property⟩
      have hf : Continuous f :=
        r.continuous.comp ((continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      convert hB_closed.preimage hf using 1
      ext ⟨z, hz⟩; simp only [mem_preimage, mem_setOf_eq, f]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hz, h⟩⟩
    exact h1.union h2
  have hcovTr : TA ∪ TB = univ := by
    ext z; simp only [mem_union, mem_univ, iff_true, TA, TB, mem_setOf_eq]
    rcases z.property with hT | hB
    · rcases hr_cov ⟨z.val.val, hT⟩ with hA' | hB'
      · exact Or.inl ⟨hT, hA'⟩
      · exact Or.inr (Or.inr ⟨hT, hB'⟩)
    · exact Or.inr (Or.inl hB)
  have hTATB : ∀ z : Tr, z ∈ TA → z ∈ TB → z.val.val ∈ C0W ∨ z.val.val ∈ C1W := by
    intro z ⟨hzT, hrA⟩ hzB
    have hrB : r ⟨z.val.val, hzT⟩ ∈ B := by
      rcases hzB with hB' | ⟨_, hrB'⟩
      · exact ⟨hr_mem_X ⟨z.val.val, hzT⟩, hr_side ⟨z.val.val, hzT⟩ hB'.2⟩
      · exact hrB'
    rcases hM_cov (hAB ⟨hrA, hrB⟩) with h0 | h1
    · exact Or.inl ⟨hzT, h0⟩
    · exact Or.inr ⟨hzT, h1⟩
  let Φfun : Tr → ArchS1 := fun z =>
    if hz : z ∈ TA then archCirclePt (-(Real.pi * u (r ⟨z.val.val, hz.choose⟩)))
    else archCirclePt (Real.pi * fB z.val.val)
  have hΦ_cont : Continuous Φfun := by
    rw [← continuousOn_univ, ← hcovTr]
    apply ContinuousOn.union_of_isClosed _ _ hTA_cl hTB_cl
    · rw [continuousOn_iff_continuous_domRestrict]
      let gA : TA → ArchS1 := fun z => archCirclePt (-(Real.pi * u (r ⟨z.val.val.val, z.property.choose⟩)))
      have hgA : Continuous gA :=
        continuous_archCirclePt.comp ((continuous_const.mul (u.continuous.comp
          (r.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_subtype_val)).subtype_mk fun z : TA => z.property.choose)))).neg)
      exact hgA.congr fun z => by simp [Φfun, gA, z.property]
    · exact (continuous_archCirclePt.comp ((continuous_const (y := Real.pi)).mul
        (fB.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))).continuousOn.congr
        fun z hzB => by
          change Φfun z = archCirclePt (Real.pi * fB z.val.val); unfold Φfun
          by_cases hzA : z ∈ TA
          · rw [dite_eq_left hzA]
            rcases hTATB z hzA hzB with ⟨_, h0M⟩ | ⟨_, h1M⟩
            · rw [hu0 _ h0M, hfB0 _ ⟨_, h0M⟩, mul_zero, archCirclePt_neg_zero, archCirclePt_zero]
            · rw [hu1 _ h1M, hfB1 _ ⟨_, h1M⟩, mul_one, archCirclePt_neg_pi, archCirclePt_pi]
          · rw [dite_eq_right hzA]
  let Φ : C(Tr, ArchS1) := ⟨Φfun, hΦ_cont⟩
  let ι : C(minusBoundary n X, Tr) :=
    singularPairRestriction (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested)
  let eS : C(ArchS1, cxDiskTwoBoundary) :=
    ⟨fun z => ⟨⟨z.val, sphere_subset_closedBall z.property⟩, z.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let Dbd : C(cxDiskTwoBoundary, minusBoundary n X) := singularPairRestriction D hD_maps
  let g : C(ArchS1, ArchS1) := Φ.comp (ι.comp (Dbd.comp eS))
  have hg_fr : ∀ z : ArchS1, (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X →
      g z = archCirclePt (-(Real.pi * u (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)) := by
    intro z hfr
    have hzT : (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ T :=
      ⟨hX.frontier_subset hfr, fun hi => hfr.2 (interior_mono Res.nested hi)⟩
    have hrfix : r ⟨(D ⟨z.val, sphere_subset_closedBall z.property⟩).val, hzT⟩ =
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val :=
      hfix 1 ⟨_, hzT⟩ (Or.inl hfr)
    have hzTA : ι (Dbd (eS z)) ∈ TA := ⟨hzT, by change r ⟨_, hzT⟩ ∈ A; rw [hrfix]; exact Or.inl hfr⟩
    change Φfun (ι (Dbd (eS z))) = _; unfold Φfun; rw [dite_eq_left hzTA]
    have hreq : r ⟨(ι (Dbd (eS z))).val.val, hzTA.choose⟩ =
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val := hrfix
    rw [hreq]
  have hg_plus : g archEPlus = archEPlus := by
    rw [hg_fr archEPlus (hD_down archEPlus (by change Real.sin 0 ≤ 0; simp)),
      hu0 _ hD_plus, mul_zero, archCirclePt_neg_zero]
  have hg_minus : g archEMinus = archEMinus := by
    rw [hg_fr archEMinus (hD_down archEMinus (by change Real.sin Real.pi ≤ 0; simp)),
      hu1 _ hD_minus, mul_one, archCirclePt_neg_pi]
  have hg_up : ∀ z : ArchS1, 0 ≤ z.val 1 → 0 ≤ (g z).val 1 := by
    intro z hz
    have hBmem : ι (Dbd (eS z)) ∈ TB := Or.inl (hD_up z hz)
    have hval : g z = archCirclePt (Real.pi * fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val) := by
      change Φfun (ι (Dbd (eS z))) = _; unfold Φfun
      by_cases hzA : ι (Dbd (eS z)) ∈ TA
      · rw [dite_eq_left hzA]
        rcases hTATB _ hzA hBmem with ⟨_, h0M⟩ | ⟨_, h1M⟩
        · have hu' : u (r ⟨(ι (Dbd (eS z))).val.val, hzA.choose⟩) = 0 := hu0 _ h0M
          have hf' : fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val = 0 := hfB0 _ ⟨_, h0M⟩
          rw [hu', hf', mul_zero, archCirclePt_neg_zero, archCirclePt_zero]
        · have hu' : u (r ⟨(ι (Dbd (eS z))).val.val, hzA.choose⟩) = 1 := hu1 _ h1M
          have hf' : fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val = 1 := hfB1 _ ⟨_, h1M⟩
          rw [hu', hf', mul_one, archCirclePt_neg_pi, archCirclePt_pi]
      · rw [dite_eq_right hzA]; rfl
    rw [hval]
    change 0 ≤ Real.sin (Real.pi * fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)
    have hr := hfB_range (D ⟨z.val, sphere_subset_closedBall z.property⟩).val
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (mul_le_of_le_one_right Real.pi_pos.le hr.2)
  have hg_down : ∀ z : ArchS1, z.val 1 ≤ 0 → (g z).val 1 ≤ 0 := by
    intro z hz
    rw [hg_fr z (hD_down z hz)]
    change Real.sin (-(Real.pi * u (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)) ≤ 0
    rw [Real.sin_neg, neg_nonpos]
    have hr := hu_range (D ⟨z.val, sphere_subset_closedBall z.property⟩).val
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (mul_le_of_le_one_right Real.pi_pos.le hr.2)
  have hhom : g.Homotopic (ContinuousMap.id ArchS1) :=
    arch_homotopic_id_of_hemisphere_preserving g hg_plus hg_minus hg_up hg_down
  obtain ⟨c, hc, hw⟩ := hw_ne
  intro hzero
  have h1 : integralSingularHomologyMap 1 Φ
      (integralRelativeConnecting 1 Tr
        (integralRelativeHomologyMap 2 (ContinuousMap.id X)
          (subset_minusBoundary_traceMinus n Res.nested)
          (integralRelativeHomologyMap 2 D hD_maps w))) = 0 := by
    rw [hzero, map_zero, map_zero]
  have hnat1 := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested))
    (integralRelativeHomologyMap 2 D hD_maps w)
  have hnat2 := LinearMap.congr_fun (integralRelativeConnecting_natural 1 D hD_maps) w
  simp only [LinearMap.comp_apply] at hnat1 hnat2
  rw [← hnat1, ← hnat2, hw] at h1
  have h2 : integralSingularHomologyMap 1 g c = 0 := by
    have hc1 : integralSingularHomologyMap 1 g =
        (integralSingularHomologyMap 1 Φ).comp
          ((integralSingularHomologyMap 1 ι).comp
            ((integralSingularHomologyMap 1 Dbd).comp (integralSingularHomologyMap 1 eS))) := by
      simp only [g, integralSingularHomologyMap_comp]
    rw [hc1]; exact h1
  rw [integralSingularHomologyMap_homotopic 1 hhom, integralSingularHomologyMap_id] at h2
  exact hc h2

theorem arch_obstruction_batch_ne_zero (R : OriginalRealization U) {n b_ext : ℕ}
    {X M0 M1 : Set (W U)} {N : NeatFrontier U X}
    (hM0_cl : IsClosed M0) (hM1_cl : IsClosed M1) (hM_disj : Disjoint M0 M1)
    (hM_cov : frontier X ∩ sideSet U (minusSide n) ⊆ M0 ∪ M1)
    (u : C(W U, ℝ)) (hu_range : ∀ w, u w ∈ Icc (0 : ℝ) 1)
    (hu0 : ∀ w ∈ M0, u w = 0) (hu1 : ∀ w ∈ M1, u w = 1)
    (D : C(CXDiskTwo, X)) (hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n X))
    (hD_plus : (D ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩).val ∈ M0)
    (hD_minus : (D ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩).val ∈ M1)
    (hD_up : ∀ z : ArchS1, 0 ≤ z.val 1 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ X ∩ sideSet U (minusSide n))
    (hD_down : ∀ z : ArchS1, z.val 1 ≤ 0 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .subtract)
    {O : Set (W U)} (hM0_sub : M0 ∪ closure O ⊆ {w | R.function w < R.inputs.level b_ext})
    (Res : HandleResultR2 X N .subtract S O) :
    integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_nonzero_h1_circle
  obtain ⟨w, hw⟩ := arch_exists_relative_h2_disk_class c
  intro hzero
  have hne := arch_obstruction_disk_class_ne_zero R hM0_cl hM1_cl hM_disj hM_cov u hu_range
    hu0 hu1 D hD_maps hD_plus hD_minus hD_up hD_down w ⟨c, hc, hw⟩ S hM0_sub Res
  rw [hzero] at hne; exact hne rfl

end Poincare4D.H1.Handle.I4C
