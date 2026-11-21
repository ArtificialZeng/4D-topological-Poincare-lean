import I4CRepairR22
import I4CWitness
import I3CMixedObstruction
import Mathlib.Topology.UrysohnsLemma

/-!
# Compiled arch obstruction refuting `I4GeneratorBatchConnected` (`ArchObstruction`)

Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
1. `arch_obstruction_batch_ne_zero`: general topological obstruction showing that whenever a
   neat closed tail `X` has a mixed relative 2-disk `D : (D², S¹) → (X, ∂⁻_n X)` crossing two
   separated closed pieces `M0, M1` of `frontier X ∩ sideSet U (minusSide n)`, NO subtracted
   handle batch `S : Fin j → HandleSiteR2 X N .subtract` (of any `k`, any placement, using
   `I3C.mixed_handleSiteR2_impossible`) in a compact-closure support `O` can kill
   `H₂(X, ∂⁻_n X) → H₂(X, traceMinus n X Res.tail)`.
2. `archTail_obstruction_batch_ne_zero`: concrete polynomial arch tail `archTail n Φ` inside any
   `ProductChartInTail U X_init` (whose arch frontier component meets `minusSide n` in TWO disjoint
   3-spheres, so `FrontierComponentsMeetSide` holds!) carrying the explicit mixed relative 2-disk.
3. `not_i4GeneratorBatchConnected_of_archWitness`: direct refutation of `I4GeneratorBatchConnected R`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C.ArchReview
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev S1 := sphere (0 : Disk 2) 1

private def circleVec (θ : ℝ) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private lemma circleVec_apply_zero (θ : ℝ) : circleVec θ 0 = Real.cos θ := rfl
private lemma circleVec_apply_one (θ : ℝ) : circleVec θ 1 = Real.sin θ := rfl

private lemma circleVec_norm (θ : ℝ) : ‖circleVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, circleVec_apply_zero, circleVec_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private def circlePt (θ : ℝ) : S1 :=
  ⟨circleVec θ, mem_sphere_zero_iff_norm.mpr (circleVec_norm θ)⟩

private lemma continuous_circlePt : Continuous circlePt := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private def ePlus : S1 := circlePt 0
private def eMinus : S1 := circlePt Real.pi

private lemma circlePt_zero : circlePt 0 = ePlus := rfl
private lemma circlePt_pi : circlePt Real.pi = eMinus := rfl
private lemma circlePt_neg_zero : circlePt (-0) = ePlus := by simp [ePlus]
private lemma circlePt_neg_pi : circlePt (-Real.pi) = eMinus := by
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos (-Real.pi) = Real.cos Real.pi; simp
  · change Real.sin (-Real.pi) = Real.sin Real.pi; simp

private lemma disk2_coord_norm_sq (z : Disk 2) :
    (z 0) ^ 2 + (z 1) ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma homotopic_id_of_hemisphere_preserving (g : C(S1, S1))
    (hplus : g ePlus = ePlus) (hminus : g eMinus = eMinus)
    (hup : ∀ z : S1, 0 ≤ z.val 1 → 0 ≤ (g z).val 1)
    (hdown : ∀ z : S1, z.val 1 ≤ 0 → (g z).val 1 ≤ 0) :
    g.Homotopic (ContinuousMap.id S1) := by
  have hne : ∀ (t : unitInterval) (z : S1),
      (1 - (t : ℝ)) • (g z).val + (t : ℝ) • z.val ≠ 0 := by
    intro t z h0
    have hnorm1 : ‖(g z).val‖ = 1 := mem_sphere_zero_iff_norm.mp (g z).property
    have hnorm2 : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have heq : (1 - (t : ℝ)) • (g z).val = -((t : ℝ) • z.val) := eq_neg_of_add_eq_zero_left h0
    have hns := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      Real.norm_of_nonneg t.2.1, hnorm1, hnorm2, mul_one, mul_one] at hns
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at heq
    have hneg : (g z).val = -z.val := by
      have h2 := congrArg (fun v : Disk 2 => (2 : ℝ) • v) heq
      simp only [smul_neg, smul_smul] at h2
      norm_num at h2
      exact h2
    have h1 := congrArg (fun v : Disk 2 => v 1) hneg
    simp only [PiLp.neg_apply] at h1
    rcases lt_trichotomy (z.val 1) 0 with hlt | heq0 | hgt
    · linarith [hdown z hlt.le]
    · have hsq := disk2_coord_norm_sq z.val
      rw [hnorm2, heq0] at hsq
      have hz0 : z.val 0 = 1 ∨ z.val 0 = -1 := by
        have : (z.val 0 - 1) * (z.val 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases hz0 with hz0 | hz0
      · have hze : z = ePlus := by
          apply Subtype.ext; ext i; fin_cases i
          · change z.val 0 = Real.cos 0; simp [hz0]
          · change z.val 1 = Real.sin 0; simp [heq0]
        rw [hze, hplus] at hneg
        have hc0 := congrArg (fun v : Disk 2 => v 0) hneg
        change Real.cos 0 = -Real.cos 0 at hc0; norm_num at hc0
      · have hze : z = eMinus := by
          apply Subtype.ext; ext i; fin_cases i
          · change z.val 0 = Real.cos Real.pi; simp [hz0]
          · change z.val 1 = Real.sin Real.pi; simp [heq0]
        rw [hze, hminus] at hneg
        have hc0 := congrArg (fun v : Disk 2 => v 0) hneg
        change Real.cos Real.pi = -Real.cos Real.pi at hc0; norm_num at hc0
    · linarith [hup z hgt.le]
  let raw : unitInterval × S1 → Disk 2 := fun q => (1 - (q.1 : ℝ)) • (g q.2).val + (q.1 : ℝ) • q.2.val
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  have hraw_ne : ∀ q, raw q ≠ 0 := fun q => hne q.1 q.2
  refine ⟨{
    toFun := fun q => ⟨‖raw q‖⁻¹ • raw q, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne q))])⟩
    continuous_toFun :=
      (((hraw_cont.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hraw_ne q)).smul hraw_cont).subtype_mk _)
    map_zero_left := fun z => by
      apply Subtype.ext
      change ‖raw (0, z)‖⁻¹ • raw (0, z) = (g z).val
      have hr : raw (0, z) = (g z).val := by simp [raw]
      rw [hr, mem_sphere_zero_iff_norm.mp (g z).property, inv_one, one_smul]
    map_one_left := fun z => by
      apply Subtype.ext
      change ‖raw (1, z)‖⁻¹ • raw (1, z) = z.val
      have hr : raw (1, z) = z.val := by simp [raw]
      rw [hr, mem_sphere_zero_iff_norm.mp z.property, inv_one, one_smul] }⟩

private lemma exists_relative_h2_disk_class (c : integralSingularHomology 1 S1) :
    let eS : C(S1, cxDiskTwoBoundary) :=
      ⟨fun z => ⟨⟨z.val, sphere_subset_closedBall z.property⟩, z.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    ∃ w : integralRelativeHomology 2 cxDiskTwoBoundary,
      integralRelativeConnecting 1 cxDiskTwoBoundary w = integralSingularHomologyMap 1 eS c := by
  intro eS
  have hD : ContractibleSpace CXDiskTwo :=
    (convex_closedBall (0 : Disk 2) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h1 : Subsingleton (integralSingularHomology 1 CXDiskTwo) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) CXDiskTwo
  have hker : integralSingularHomologyMap 1 (singularSubspaceInclusion cxDiskTwoBoundary)
      (integralSingularHomologyMap 1 eS c) = 0 := h1.allEq _ 0
  exact (integralRelative_exact_subspace 1 cxDiskTwoBoundary _).mp hker

private lemma sideSet_disjoint_ne {s' s : Side} (hne : s' ≠ s) :
    Disjoint (sideSet U s') (sideSet U s) := by
  cases s' <;> cases s
  · exact absurd rfl hne
  · rw [disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨u, hu⟩
    have h := congrArg (fun w : W U => (w.val.2 : ℝ)) hu
    change (1 : ℝ) = (0 : ℝ) at h; norm_num at h
  · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨p, hp⟩
    have h := congrArg (fun w : W U => (w.val.2 : ℝ)) hp
    change (0 : ℝ) = (1 : ℝ) at h; norm_num at h
  · exact absurd rfl hne

/-- General arch obstruction: if `X` carries a mixed relative 2-disk `D : (D², S¹) → (X, ∂⁻_n X)`
whose upper semicircle lies in `X ∩ V_s`, lower semicircle lies in `frontier X`, and corners
`ePlus, eMinus` land in separated closed pieces `M0, M1` of `frontier X ∩ V_s`, then NO
subtracted `HandleSiteR2` batch `S` (of ANY `k`, ANY placement) inside `band R m b` kills
`H₂(X, ∂⁻_n X) → H₂(X, traceMinus n X Res.tail)`. -/
theorem arch_obstruction_batch_ne_zero (R : OriginalRealization U) {n b_ext : ℕ}
    {X M0 M1 : Set (W U)} {N : NeatFrontier U X}
    (hM0_cl : IsClosed M0) (hM1_cl : IsClosed M1) (hM_disj : Disjoint M0 M1)
    (hM_cov : frontier X ∩ sideSet U (minusSide n) ⊆ M0 ∪ M1)
    (u : C(W U, ℝ)) (hu_range : ∀ w, u w ∈ Icc (0 : ℝ) 1)
    (hu0 : ∀ w ∈ M0, u w = 0) (hu1 : ∀ w ∈ M1, u w = 1)
    (D : C(CXDiskTwo, X)) (hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n X))
    (hD_plus : (D ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).val ∈ M0)
    (hD_minus : (D ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).val ∈ M1)
    (hD_up : ∀ z : S1, 0 ≤ z.val 1 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ X ∩ sideSet U (minusSide n))
    (hD_down : ∀ z : S1, z.val 1 ≤ 0 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .subtract)
    {O : Set (W U)} (hM0_sub : M0 ∪ closure O ⊆ {w | R.function w < R.inputs.level b_ext})
    (Res : HandleResultR2 X N .subtract S O) :
    integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) ≠ 0 := by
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
    rintro w ⟨hwA, -, hwS⟩
    rcases hwA with hfr | hD
    · exact ⟨hfr, hwS⟩
    · obtain ⟨⟨i, hi⟩, hwi⟩ := mem_iUnion.mp hD
      cases hp : (S i).placement with
      | mixed s' => exact absurd hp (mixed_handleSiteR2_impossible (S i) s')
      | interior =>
        have hst := (S i).in_stratum
        dsimp only [HandleSiteR2.disk] at hwi; rw [hp] at hst hwi
        exact ((sideSet_disjoint_interiorStratum s).le_bot ⟨hwS, hst hwi⟩).elim
      | half s' =>
        have hne : s' ≠ s := fun h => hi (h ▸ hp)
        have hst := (S i).in_stratum
        dsimp only [HandleSiteR2.disk] at hwi; rw [hp] at hst hwi
        exact ((sideSet_disjoint_ne hne).le_bot ⟨hst hwi, hwS⟩).elim
  have hhalf_sub : ∀ i : Fin j, (S i).placement = .half s → (S i).disk ⊆ B := by
    intro i hp w hw
    have hst := (S i).in_stratum
    dsimp only [HandleSiteR2.disk] at hw; rw [hp] at hst hw
    refine ⟨?_, hst hw⟩
    obtain ⟨v, hv, rfl⟩ := hw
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
  have hT_off_O : ∀ w ∈ T, w ∉ closure O → w ∈ frontier X := by
    intro w hw hno
    refine ⟨subset_closure hw.1, ?_⟩
    intro hi
    apply hw.2
    have hG : IsOpen (interior X ∩ (closure O)ᶜ) := isOpen_interior.inter isClosed_closure.isOpen_compl
    refine mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, ?_, hG, hi, hno⟩
    rintro y ⟨hyi, hyno⟩
    have hyX : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyno (subset_closure ho)⟩
    rw [← Res.outside] at hyX
    exact hyX.1
  let C0W : Set (W U) := {w | ∃ hw : w ∈ T, r ⟨w, hw⟩ ∈ M0}
  let C1W : Set (W U) := {w | ∃ hw : w ∈ T, r ⟨w, hw⟩ ∈ M1}
  have hC0W_cl : IsClosed C0W := by
    refine isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hw, _⟩ => hw) ?_
    convert hM0_cl.preimage r.continuous using 1
    ext ⟨w, hw⟩; simp [C0W, hw]
  have hC1W_cl : IsClosed C1W := by
    refine isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hw, _⟩ => hw) ?_
    convert hM1_cl.preimage r.continuous using 1
    ext ⟨w, hw⟩; simp [C1W, hw]
  have hC01_disj : Disjoint C0W C1W :=
    disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ => hM_disj.le_bot ⟨h0, h1⟩
  have hC0_lt : C0W ⊆ {w | R.function w < R.inputs.level b_ext} := by
    rintro w ⟨hwT, hwM0⟩
    by_cases hco : w ∈ closure O
    · exact hM0_sub (Or.inr hco)
    · have hfr := hT_off_O w hwT hco
      have hfx : r ⟨w, hwT⟩ = w := hfix 1 ⟨w, hwT⟩ (Or.inl hfr)
      rw [hfx] at hwM0
      exact hM0_sub (Or.inl hwM0)
  let K : Set (W U) := (R.exhaustion b_ext : Set (W U))
  have hK_eq : K = {w | R.function w ≤ R.inputs.level b_ext} := R.exhaustion_eq b_ext
  have hK_comp : IsCompact K := R.exhaustion.isCompact b_ext
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  haveI : NormalSpace K := inferInstance
  let sK : Set K := Subtype.val ⁻¹' C0W
  let tK : Set K := Subtype.val ⁻¹' (C1W ∪ {w | R.inputs.level b_ext ≤ R.function w})
  have hsK_cl : IsClosed sK := hC0W_cl.preimage continuous_subtype_val
  have htK_cl : IsClosed tK :=
    (hC1W_cl.union (isClosed_le continuous_const R.data.smooth.continuous)).preimage continuous_subtype_val
  have hstK_disj : Disjoint sK tK := by
    rw [disjoint_left]; rintro x hx0 (hx1 | hxge)
    · exact hC01_disj.le_bot ⟨hx0, hx1⟩
    · exact not_lt_of_ge hxge (show R.function x.val < R.inputs.level b_ext from hC0_lt hx0)
  obtain ⟨fK, hfK0, hfK1, hfKrange⟩ := exists_continuous_zero_one_of_isClosed hsK_cl htK_cl hstK_disj
  let fBfun : W U → ℝ := fun w => if hw : w ∈ K then fK ⟨w, hw⟩ else 1
  have hfB_cont : Continuous fBfun := by
    let K1 : Set (W U) := {w | R.function w ≤ R.inputs.level b_ext}
    let K2 : Set (W U) := {w | R.inputs.level b_ext ≤ R.function w}
    have hK1_cl : IsClosed K1 := isClosed_le R.data.smooth.continuous continuous_const
    have hK2_cl : IsClosed K2 := isClosed_le continuous_const R.data.smooth.continuous
    have hcov : K1 ∪ K2 = univ := by ext w; simp [K1, K2, le_total]
    rw [← continuousOn_univ, ← hcov]
    apply ContinuousOn.union_of_isClosed _ _ hK1_cl hK2_cl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hK1toK : ∀ x : K1, x.val ∈ K := fun x => by rw [hK_eq]; exact x.property
      exact (fK.continuous.comp (continuous_subtype_val.subtype_mk hK1toK)).congr
        fun x => by change fK ⟨x.val, hK1toK x⟩ = fBfun x.val; unfold fBfun; rw [dite_eq_left (hK1toK x)]
    · exact (continuousOn_const (c := (1 : ℝ))).congr fun w hw => by
        change fBfun w = 1; unfold fBfun
        by_cases hwk : w ∈ K
        · rw [dite_eq_left hwk]
          exact hfK1 (x := ⟨w, hwk⟩) (Or.inr hw)
        · rw [dite_eq_right hwk]
  let fB : C(W U, ℝ) := ⟨fBfun, hfB_cont⟩
  have hfB_range : ∀ w, fB w ∈ Icc (0 : ℝ) 1 := fun w => by
    change fBfun w ∈ Icc 0 1; unfold fBfun
    by_cases hwk : w ∈ K
    · rw [dite_eq_left hwk]; exact hfKrange ⟨w, hwk⟩
    · rw [dite_eq_right hwk]; exact ⟨zero_le_one, le_rfl⟩
  have hfB0 : ∀ w ∈ C0W, fB w = 0 := fun w hw => by
    have hwk : w ∈ K := by rw [hK_eq]; exact (show R.function w < R.inputs.level b_ext from hC0_lt hw).le
    change fBfun w = 0; unfold fBfun; rw [dite_eq_left hwk]; exact hfK0 (x := ⟨w, hwk⟩) hw
  have hfB1 : ∀ w ∈ C1W, fB w = 1 := fun w hw => by
    change fBfun w = 1; unfold fBfun
    by_cases hwk : w ∈ K
    · rw [dite_eq_left hwk]; exact hfK1 (x := ⟨w, hwk⟩) (Or.inl hw)
    · rw [dite_eq_right hwk]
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
    have hfrS : r ⟨z.val.val, hzT⟩ ∈ frontier X ∩ sideSet U s := hAB ⟨hrA, hrB⟩
    rcases hM_cov hfrS with h0 | h1
    · exact Or.inl ⟨hzT, h0⟩
    · exact Or.inr ⟨hzT, h1⟩
  let Φfun : Tr → S1 := fun z =>
    if hz : z ∈ TA then circlePt (-(Real.pi * u (r ⟨z.val.val, hz.choose⟩)))
    else circlePt (Real.pi * fB z.val.val)
  have hΦ_cont : Continuous Φfun := by
    rw [← continuousOn_univ, ← hcovTr]
    apply ContinuousOn.union_of_isClosed _ _ hTA_cl hTB_cl
    · rw [continuousOn_iff_continuous_domRestrict]
      let gA : TA → S1 := fun z => circlePt (-(Real.pi * u (r ⟨z.val.val.val, z.property.choose⟩)))
      have hgA : Continuous gA :=
        continuous_circlePt.comp ((continuous_const.mul (u.continuous.comp
          (r.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_subtype_val)).subtype_mk fun z : TA => z.property.choose)))).neg)
      exact hgA.congr fun z => by simp [Φfun, gA, z.property]
    · exact (continuous_circlePt.comp ((continuous_const (y := Real.pi)).mul
        (fB.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))).continuousOn.congr
        fun z hzB => by
          change Φfun z = circlePt (Real.pi * fB z.val.val); unfold Φfun
          by_cases hzA : z ∈ TA
          · rw [dite_eq_left hzA]
            rcases hTATB z hzA hzB with h0 | h1
            · rcases h0 with ⟨_, h0M⟩
              rw [hu0 _ h0M, hfB0 _ ⟨_, h0M⟩, mul_zero, circlePt_neg_zero, circlePt_zero]
            · rcases h1 with ⟨_, h1M⟩
              rw [hu1 _ h1M, hfB1 _ ⟨_, h1M⟩, mul_one, circlePt_neg_pi, circlePt_pi]
          · rw [dite_eq_right hzA]
  let Φ : C(Tr, S1) := ⟨Φfun, hΦ_cont⟩
  let ι : C(minusBoundary n X, Tr) :=
    singularPairRestriction (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested)
  let eS : C(S1, cxDiskTwoBoundary) :=
    ⟨fun z => ⟨⟨z.val, sphere_subset_closedBall z.property⟩, z.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let Dbd : C(cxDiskTwoBoundary, minusBoundary n X) := singularPairRestriction D hD_maps
  let g : C(S1, S1) := Φ.comp (ι.comp (Dbd.comp eS))
  have hg_fr : ∀ z : S1, (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X →
      g z = circlePt (-(Real.pi * u (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)) := by
    intro z hfr
    have hzT : (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ T :=
      ⟨hX.frontier_subset hfr, fun hi => hfr.2 (interior_mono Res.nested hi)⟩
    have hrfix : r ⟨(D ⟨z.val, sphere_subset_closedBall z.property⟩).val, hzT⟩ =
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val :=
      hfix 1 ⟨_, hzT⟩ (Or.inl hfr)
    have hzTA : ι (Dbd (eS z)) ∈ TA := ⟨hzT, by change r ⟨_, hzT⟩ ∈ A; rw [hrfix]; exact Or.inl hfr⟩
    change Φfun (ι (Dbd (eS z))) = _
    unfold Φfun; rw [dite_eq_left hzTA]
    have hreq : r ⟨(ι (Dbd (eS z))).val.val, hzTA.choose⟩ =
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val := hrfix
    rw [hreq]
  have hg_plus : g ePlus = ePlus := by
    have hfr : (D ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).val ∈ frontier X :=
      hD_down ePlus (by change Real.sin 0 ≤ 0; simp)
    rw [hg_fr ePlus hfr, hu0 _ hD_plus, mul_zero, circlePt_neg_zero]
  have hg_minus : g eMinus = eMinus := by
    have hfr : (D ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).val ∈ frontier X :=
      hD_down eMinus (by change Real.sin Real.pi ≤ 0; simp)
    rw [hg_fr eMinus hfr, hu1 _ hD_minus, mul_one, circlePt_neg_pi]
  have hg_up : ∀ z : S1, 0 ≤ z.val 1 → 0 ≤ (g z).val 1 := by
    intro z hz
    have hBmem : ι (Dbd (eS z)) ∈ TB := Or.inl (hD_up z hz)
    have hval : g z = circlePt (Real.pi * fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val) := by
      change Φfun (ι (Dbd (eS z))) = _; unfold Φfun
      by_cases hzA : ι (Dbd (eS z)) ∈ TA
      · rw [dite_eq_left hzA]
        rcases hTATB _ hzA hBmem with h0 | h1
        · rcases h0 with ⟨_, h0M⟩
          have hu' : u (r ⟨(ι (Dbd (eS z))).val.val, hzA.choose⟩) = 0 := hu0 _ h0M
          have hf' : fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val = 0 := hfB0 _ ⟨_, h0M⟩
          rw [hu', hf', mul_zero, circlePt_neg_zero, circlePt_zero]
        · rcases h1 with ⟨_, h1M⟩
          have hu' : u (r ⟨(ι (Dbd (eS z))).val.val, hzA.choose⟩) = 1 := hu1 _ h1M
          have hf' : fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val = 1 := hfB1 _ ⟨_, h1M⟩
          rw [hu', hf', mul_one, circlePt_neg_pi, circlePt_pi]
      · rw [dite_eq_right hzA]
        rfl
    rw [hval]
    change 0 ≤ Real.sin (Real.pi * fB (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)
    have hr := hfB_range (D ⟨z.val, sphere_subset_closedBall z.property⟩).val
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (mul_le_of_le_one_right Real.pi_pos.le hr.2)
  have hg_down : ∀ z : S1, z.val 1 ≤ 0 → (g z).val 1 ≤ 0 := by
    intro z hz
    rw [hg_fr z (hD_down z hz)]
    change Real.sin (-(Real.pi * u (D ⟨z.val, sphere_subset_closedBall z.property⟩).val)) ≤ 0
    rw [Real.sin_neg, neg_nonpos]
    have hr := hu_range (D ⟨z.val, sphere_subset_closedBall z.property⟩).val
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
      (mul_le_of_le_one_right Real.pi_pos.le hr.2)
  have hhom : g.Homotopic (ContinuousMap.id S1) :=
    homotopic_id_of_hemisphere_preserving g hg_plus hg_minus hg_up hg_down
  obtain ⟨c, hc⟩ := exists_nonzero_h1_circle
  obtain ⟨w, hw⟩ := exists_relative_h2_disk_class c
  intro hzero
  have h1 : integralSingularHomologyMap 1 Φ
      (integralRelativeConnecting 1 Tr
        (integralRelativeHomologyMap 2 (ContinuousMap.id X)
          (subset_minusBoundary_traceMinus n Res.nested)
          (integralRelativeHomologyMap 2 D hD_maps w))) = 0 := by
    rw [hzero]; simp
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

/-! ## Concrete polynomial arch witness inside any `ProductChartInTail U X_init` -/

def archST (n : ℕ) (t : unitInterval) : ℝ :=
  if n % 2 = 1 then 1 - (t : ℝ) else (t : ℝ)

lemma continuous_archST (n : ℕ) : Continuous (archST n) := by
  by_cases ho : n % 2 = 1
  · have h : archST n = fun t : unitInterval => 1 - (t : ℝ) := funext fun t => by simp [archST, ho]
    rw [h]; exact continuous_const.sub continuous_subtype_val
  · have h : archST n = fun t : unitInterval => (t : ℝ) := funext fun t => by simp [archST, ho]
    rw [h]; exact continuous_subtype_val

def archPoly (n : ℕ) (q : Euclidean4 × unitInterval) : ℝ :=
  (q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1) ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 - 1 / 16

lemma continuous_archPoly (n : ℕ) : Continuous (archPoly n) := by
  unfold archPoly
  have hc (i : Fin 4) : Continuous (fun q : Euclidean4 × unitInterval => q.1 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  exact ((((((hc 0).pow 2).add (continuous_const.mul ((continuous_archST n).comp continuous_snd |>.pow 2))).sub
    continuous_const).pow 2).add ((hc 1).pow 2) |>.add ((hc 2).pow 2) |>.add ((hc 3).pow 2)).sub continuous_const

def archOpen (n : ℕ) : Set (Euclidean4 × unitInterval) := {q | archPoly n q < 0}

lemma archPoly_le_zero_norm_lt_two {n : ℕ} {q : Euclidean4 × unitInterval}
    (h : archPoly n q ≤ 0) : ‖q.1‖ < 2 := by
  unfold archPoly at h
  have hsq : q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]
  have hrest : q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_nonneg (q.1 0 ^ 2 + 4 * archST n q.2 ^ 2 - 1)]
  have hnsq : ‖q.1‖ ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hlt : ‖q.1‖ ^ 2 < 4 := by nlinarith [sq_nonneg (archST n q.2)]
  nlinarith [norm_nonneg q.1]

def archTail (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) : Set (W U) :=
  X_init \ Φ.toFun '' archOpen n

lemma isClosed_archTail (n : ℕ) {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) : IsClosed (archTail n Φ) := by
  have hopen : IsOpen (Φ.toFun '' archOpen n) :=
    Φ.isOpen_image_of_isOpen (isOpen_lt (continuous_archPoly n) continuous_const) fun q hq =>
      ⟨by rw [mem_ball_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq)], trivial⟩
  exact hX.sdiff hopen

private def archURaw (p : Euclidean4) : ℝ :=
  max 0 (min 1 (max (‖p‖ - 2) (1 / 2 - p 0)))

private def archUFun {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) (w : W U) : ℝ :=
  if w ∈ Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ) then archURaw (Φ.inv w).1 else 1

private lemma continuous_archUFun {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    Continuous (archUFun Φ) := by
  let K4 : Set (W U) := Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ)
  let O3 : Set (W U) := Φ.toFun '' (ball (0 : Euclidean4) 3 ×ˢ univ)
  have hK4_cl : IsClosed K4 :=
    (Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ)
      (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl)).isClosed
  have hO3_open : IsOpen O3 :=
    Φ.isOpen_image_of_isOpen (isOpen_ball.prod isOpen_univ)
      (prod_mono (ball_subset_ball (by norm_num)) Subset.rfl)
  have hcov : K4 ∪ O3ᶜ = univ := by
    ext w; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases h : w ∈ O3
    · left; exact image_mono (prod_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
        Subset.rfl) h
    · right; exact h
  rw [← continuousOn_univ, ← hcov]
  apply ContinuousOn.union_of_isClosed _ _ hK4_cl hO3_open.isClosed_compl
  · have hraw : Continuous archURaw :=
      continuous_const.max (continuous_const.min ((continuous_norm.sub continuous_const).max
        (continuous_const.sub (EuclideanSpace.proj (0 : Fin 4)).continuous)))
    have hinv : ContinuousOn (fun w => archURaw (Φ.inv w).1) K4 :=
      hraw.comp_continuousOn (continuous_fst.comp_continuousOn
        (Φ.continuous_inv.mono (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl))))
    exact hinv.congr fun w hw => by change archUFun Φ w = _; unfold archUFun; rw [ite_eq_left hw]
  · exact continuousOn_const.congr fun w hw => by
      change archUFun Φ w = 1; unfold archUFun
      by_cases h4 : w ∈ K4
      · rw [ite_eq_left h4]
        obtain ⟨q, hq4, rfl⟩ := h4
        have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
          ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
        rw [Φ.left_inv q hq5]
        have hge3 : 3 ≤ ‖q.1‖ := by
          by_contra hlt; push_neg at hlt
          exact hw ⟨q, ⟨mem_ball_zero_iff.mpr hlt, trivial⟩, rfl⟩
        have h1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_left _ _)
        unfold archURaw; rw [min_eq_left h1, max_eq_right zero_le_one]
      · rw [ite_eq_right h4]

private def tOfST (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : unitInterval :=
  if n % 2 = 1 then ⟨1 - s, by linarith, by linarith⟩ else ⟨s, hs0, hs1⟩

private lemma archST_tOfST (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    archST n (tOfST n s hs0 hs1) = s := by
  by_cases ho : n % 2 = 1 <;> simp [archST, tOfST, ho]

/-- Concrete arch obstruction on `archTail n Φ`: NO subtracted `HandleSiteR2` batch in `band R m b`
can kill `H₂(archTail n Φ, ∂⁻_n (archTail n Φ)) → H₂(archTail n Φ, traceMinus)`. -/
theorem archTail_obstruction_batch_ne_zero (R : OriginalRealization U) {m n b : ℕ}
    {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init)
    (N : NeatFrontier U (archTail n Φ))
    {j : ℕ} (S : Fin j → HandleSiteR2 (archTail n Φ) N .subtract)
    {O : Set (W U)} (hOB : O ⊆ band R m b)
    (Res : HandleResultR2 (archTail n Φ) N .subtract S O) :
    integralRelativeHomologyMap 2 (ContinuousMap.id (archTail n Φ))
      (subset_minusBoundary_traceMinus n Res.nested) ≠ 0 := by
  let X := archTail n Φ
  let u : C(W U, ℝ) := ⟨archUFun Φ, continuous_archUFun Φ⟩
  let M0 : Set (W U) := {w | u w = 0}
  let M1 : Set (W U) := {w | u w = 1}
  have hM0_cl : IsClosed M0 := isClosed_eq u.continuous continuous_const
  have hM1_cl : IsClosed M1 := isClosed_eq u.continuous continuous_const
  have hM_disj : Disjoint M0 M1 := disjoint_left.mpr fun _ h0 h1 => by
    change u _ = 0 at h0; change u _ = 1 at h1; linarith
  have hu_range : ∀ w, u w ∈ Icc (0 : ℝ) 1 := fun w => by
    change archUFun Φ w ∈ Icc 0 1; unfold archUFun
    split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hM_cov : frontier X ∩ sideSet U (minusSide n) ⊆ M0 ∪ M1 := by
    rintro w ⟨hwfr, hwside⟩
    by_cases h3 : w ∈ Φ.toFun '' (ball (0 : Euclidean4) 3 ×ˢ univ)
    · obtain ⟨q, hq3, rfl⟩ := h3
      have hq4 : q ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ :=
        ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hq3.1, trivial⟩
      have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
        ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
      have hq_not_open : q ∉ archOpen n := fun ho =>
        hwfr.1 |> fun hcl => by
          have hXmem : Φ.toFun q ∈ X := (isClosed_archTail n hX Φ).closure_subset hcl
          exact hXmem.2 ⟨q, ho, rfl⟩
      have hq_poly_nonneg : 0 ≤ archPoly n q := not_lt.mp hq_not_open
      have hq_poly_le : archPoly n q ≤ 0 := by
        by_contra hpos; push_neg at hpos
        apply hwfr.2
        have hVopen : IsOpen (Φ.toFun '' ({q' | 0 < archPoly n q'} ∩ (ball (0 : Euclidean4) 3 ×ˢ univ))) :=
          Φ.isOpen_image_of_isOpen
            ((isOpen_lt continuous_const (continuous_archPoly n)).inter (isOpen_ball.prod isOpen_univ))
            (inter_subset_right.trans (prod_mono (ball_subset_ball (by norm_num)) Subset.rfl))
        refine mem_interior.mpr ⟨_, ?_, hVopen, ⟨q, ⟨hpos, hq3⟩, rfl⟩⟩
        rintro _ ⟨q', ⟨hpos', hq3'⟩, rfl⟩
        have hq5' : q' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
          ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hq3'.1, trivial⟩
        refine ⟨Φ.subset_tail ⟨q', hq5', rfl⟩, ?_⟩
        rintro ⟨q'', hq'', heq⟩
        have hq5'' : q'' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
          ⟨by rw [mem_closedBall_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq'')], trivial⟩
        have := Φ.injOn hq5'' hq5' heq
        rw [this] at hq''; exact not_lt_of_gt hpos' (show archPoly n q' < 0 from hq'')
      have hnorm2 : ‖q.1‖ < 2 := archPoly_le_zero_norm_lt_two hq_poly_le
      have hst0 : archST n q.2 = 0 := by
        by_cases ho : n % 2 = 1
        · have ht1 : (q.2 : ℝ) = 1 := by
            by_contra hne
            have hlt1 : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.2.2 hne
            rcases eq_or_lt_of_le q.2.2.1 with h0 | hpos
            · have hq20 : q.2 = 0 := Subtype.ext h0.symm
              have hb : Φ.toFun q ∈ sideSet U .bottom := by rw [← Prod.eta q, hq20]; exact Φ.bottom_maps q.1 hq5.1
              have ht : Φ.toFun q ∈ sideSet U .top := by simpa [minusSide, ho] using hwside
              exact (sideSet_disjoint_ne (by decide : Side.bottom ≠ .top)).le_bot ⟨hb, ht⟩
            · have hi := Φ.interiorStratum_maps q.1 hq5.1 q.2 hpos hlt1
              exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hwside, hi⟩
          simp [archST, ho, ht1]
        · have ht0 : (q.2 : ℝ) = 0 := by
            by_contra hne
            have hpos : (0 : ℝ) < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 (Ne.symm hne)
            rcases eq_or_lt_of_le q.2.2.2 with h1 | hlt1
            · have hq21 : q.2 = 1 := Subtype.ext h1
              have ht : Φ.toFun q ∈ sideSet U .top := by rw [← Prod.eta q, hq21]; exact Φ.top_maps q.1 hq5.1
              have hb : Φ.toFun q ∈ sideSet U .bottom := by simpa [minusSide, ho] using hwside
              exact (sideSet_disjoint_ne (by decide : Side.top ≠ .bottom)).le_bot ⟨ht, hb⟩
            · have hi := Φ.interiorStratum_maps q.1 hq5.1 q.2 hpos hlt1
              exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hwside, hi⟩
          simp [archST, ho, ht0]
      have hsq : 3 / 4 ≤ q.1 0 ^ 2 := by
        unfold archPoly at hq_poly_le; rw [hst0] at hq_poly_le
        nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2), sq_nonneg (q.1 3)]
      have hval : u (Φ.toFun q) = archURaw q.1 := by
        change archUFun Φ (Φ.toFun q) = _; unfold archUFun
        rw [ite_eq_left ⟨q, hq4, rfl⟩, Φ.left_inv q hq5]
      rcases le_or_gt 0 (q.1 0) with hp | hn
      · left; change u (Φ.toFun q) = 0; rw [hval]
        have hgt : 1 / 2 < q.1 0 := by nlinarith
        have hle0 : max (‖q.1‖ - 2) (1 / 2 - q.1 0) ≤ 0 := max_le (by linarith) (by linarith)
        unfold archURaw; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      · right; change u (Φ.toFun q) = 1; rw [hval]
        have hlt : q.1 0 < -(1 / 2) := by nlinarith
        have hge1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_right _ _)
        unfold archURaw; rw [min_eq_left hge1, max_eq_right zero_le_one]
    · right; change archUFun Φ w = 1; unfold archUFun
      split_ifs with h4
      · obtain ⟨q, hq4, rfl⟩ := h4
        have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
          ⟨closedBall_subset_closedBall (by norm_num) hq4.1, trivial⟩
        rw [Φ.left_inv q hq5]
        have hge3 : 3 ≤ ‖q.1‖ := by
          by_contra hlt; push_neg at hlt
          exact h3 ⟨q, ⟨mem_ball_zero_iff.mpr hlt, trivial⟩, rfl⟩
        have h1 : 1 ≤ max (‖q.1‖ - 2) (1 / 2 - q.1 0) := le_trans (by linarith) (le_max_left _ _)
        unfold archURaw; rw [min_eq_left h1, max_eq_right zero_le_one]
      · rfl
  -- Explicit mixed relative 2-disk `D : CXDiskTwo → X`
  let r0 : ℝ := Real.sqrt (3 / 4)
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (by norm_num)
  have hr0_sq : r0 ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hr0_lt_one : r0 < 1 := by nlinarith
  have hr0_gt_half : 1 / 2 < r0 := by nlinarith
  let Dq : CXDiskTwo → Euclidean4 × unitInterval := fun z =>
    (EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0),
      tOfST n ((1 / 2) * r0 * max 0 (-z.val 1))
        (by positivity)
        (by
          have hz1 : |z.val 1| ≤ 1 := by
            have h := disk2_coord_norm_sq z.val
            have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 0), norm_nonneg z.val]
          have hmax : max 0 (-z.val 1) ≤ 1 := max_le zero_le_one (by linarith [(abs_le.mp hz1).1])
          nlinarith))
  have hDq_ball : ∀ z : CXDiskTwo, Dq z ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ := fun z => by
    refine ⟨?_, trivial⟩
    rw [mem_closedBall_zero_iff]
    change ‖EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0)‖ ≤ 5
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hr0_pos]
    have h0 : |z.val 0| ≤ 1 := by
      have h := disk2_coord_norm_sq z.val
      have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 1), norm_nonneg z.val]
    nlinarith
  have hDq_poly : ∀ z : CXDiskTwo, 0 ≤ archPoly n (Dq z) := fun z => by
    have hst : archST n (Dq z).2 = (1 / 2) * r0 * max 0 (-z.val 1) := by
      dsimp only [Dq]; exact archST_tOfST n _ _ _
    have h0 : (Dq z).1 0 = r0 * z.val 0 := by simp [Dq]
    have h1 : (Dq z).1 1 = 0 := by simp [Dq]
    have h2 : (Dq z).1 2 = 0 := by simp [Dq]
    have h3 : (Dq z).1 3 = 0 := by simp [Dq]
    have hle : (z.val 0) ^ 2 + (max 0 (-z.val 1)) ^ 2 ≤ 1 := by
      have h := disk2_coord_norm_sq z.val
      have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      have hnn : 0 ≤ ‖z.val‖ := norm_nonneg z.val
      rcases le_or_gt 0 (-z.val 1) with hm | hm
      · rw [max_eq_right hm, neg_sq]; nlinarith
      · rw [max_eq_left hm.le]; nlinarith [sq_nonneg (z.val 1)]
    have hsum : (Dq z).1 0 ^ 2 + 4 * archST n (Dq z).2 ^ 2 ≤ 3 / 4 := by
      rw [h0, hst]
      have : (r0 * z.val 0) ^ 2 + 4 * (1 / 2 * r0 * max 0 (-z.val 1)) ^ 2 =
          r0 ^ 2 * ((z.val 0) ^ 2 + (max 0 (-z.val 1)) ^ 2) := by ring
      rw [this, hr0_sq]; nlinarith
    unfold archPoly; rw [h1, h2, h3]; nlinarith
  have hDq_mem : ∀ z : CXDiskTwo, Φ.toFun (Dq z) ∈ X := fun z => by
    refine ⟨Φ.subset_tail ⟨Dq z, hDq_ball z, rfl⟩, ?_⟩
    rintro ⟨q', hq', heq⟩
    have hq5' : q' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
      ⟨by rw [mem_closedBall_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq')], trivial⟩
    have := Φ.injOn hq5' (hDq_ball z) heq
    rw [this] at hq'; exact not_lt_of_ge (hDq_poly z) hq'
  have hDq_cont : Continuous Dq := by
    refine Continuous.prodMk ?_ ?_
    · exact (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) |> fun v => by
        have : (fun z : CXDiskTwo => EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0)) =
            fun z => (r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
          ext z i; fin_cases i <;> simp [EuclideanSpace.single]
        rw [this]
        exact (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).smul
          continuous_const)
    · have hs : Continuous (fun z : CXDiskTwo => (1 / 2 : ℝ) * r0 * max 0 (-z.val 1)) :=
        continuous_const.mul (continuous_const.max
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).neg))
      by_cases ho : n % 2 = 1
      · simp only [tOfST, ho, ite_true]
        exact (continuous_const.sub hs).subtype_mk _
      · simp only [tOfST, ho, ite_false]
        exact hs.subtype_mk _
  let D : C(CXDiskTwo, X) :=
    ⟨fun z => ⟨Φ.toFun (Dq z), hDq_mem z⟩,
      (Φ.continuous_toFun.comp_continuous hDq_cont hDq_ball).subtype_mk _⟩
  have hD_up : ∀ z : S1, 0 ≤ z.val 1 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ X ∩ sideSet U (minusSide n) := by
    intro z hz
    refine ⟨(D _).property, ?_⟩
    have hm : max 0 (-z.val 1) = 0 := max_eq_left (by linarith)
    have hq5 := (hDq_ball ⟨z.val, sphere_subset_closedBall z.property⟩).1
    change Φ.toFun (Dq ⟨z.val, sphere_subset_closedBall z.property⟩) ∈ sideSet U (minusSide n)
    by_cases ho : n % 2 = 1
    · have ht1 : (Dq ⟨z.val, sphere_subset_closedBall z.property⟩).2 = 1 :=
        Subtype.ext (by simp [Dq, tOfST, ho, hm])
      rw [← Prod.eta (Dq _), ht1]; simpa [minusSide, ho] using Φ.top_maps _ hq5
    · have ht0 : (Dq ⟨z.val, sphere_subset_closedBall z.property⟩).2 = 0 :=
        Subtype.ext (by simp [Dq, tOfST, ho, hm])
      rw [← Prod.eta (Dq _), ht0]; simpa [minusSide, ho] using Φ.bottom_maps _ hq5
  have hD_down : ∀ z : S1, z.val 1 ≤ 0 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier X := by
    intro z hz
    let zD : CXDiskTwo := ⟨z.val, sphere_subset_closedBall z.property⟩
    refine ⟨subset_closure (D zD).property, ?_⟩
    intro hi
    -- Sequence `seq k` in `archOpen n` approaching `Dq zD` radially outward!
    let seq : ℕ → Euclidean4 × unitInterval := fun k =>
      let c : ℝ := 1 + 1 / (8 * ((k : ℝ) + 1))
      (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0),
        tOfST n (c * ((1 / 2) * r0 * (-z.val 1)))
          (by
            have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hc : 0 < 1 + 1 / (8 * ((k : ℝ) + 1)) := by positivity
            have hneg : 0 ≤ -z.val 1 := by linarith
            positivity)
          (by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
            have hc : 1 + 1 / (8 * ((k : ℝ) + 1)) ≤ 9 / 8 := by
              have : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
            have hneg : -z.val 1 ≤ 1 := by
              have h := disk2_coord_norm_sq z.val
              rw [mem_sphere_zero_iff_norm.mp z.property] at h
              nlinarith [sq_nonneg (z.val 0)]
            have hneg0 : 0 ≤ -z.val 1 := by linarith
            have hc0 : 0 ≤ 1 + 1 / (8 * ((k : ℝ) + 1)) := by positivity
            have h12 : (1 / 2) * r0 * (-z.val 1) ≤ 1 / 2 := by nlinarith
            nlinarith))
    have hseq_open : ∀ k, seq k ∈ archOpen n := fun k => by
      change archPoly n (seq k) < 0
      set c : ℝ := 1 + 1 / (8 * ((k : ℝ) + 1))
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hc1 : 1 < c := lt_add_of_pos_right 1 (by positivity)
      have hc2 : c ≤ 9 / 8 := by
        have : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        dsimp [c]; linarith
      have hst : archST n (seq k).2 = c * ((1 / 2) * r0 * (-z.val 1)) := by
        dsimp only [seq, c]; exact archST_tOfST n _ _ _
      have h0 : (seq k).1 0 = c * r0 * z.val 0 := by simp [seq, c]
      have h1 : (seq k).1 1 = 0 := by simp [seq]
      have h2 : (seq k).1 2 = 0 := by simp [seq]
      have h3 : (seq k).1 3 = 0 := by simp [seq]
      have hzsq : (z.val 0) ^ 2 + (z.val 1) ^ 2 = 1 := by
        rw [disk2_coord_norm_sq, mem_sphere_zero_iff_norm.mp z.property]; norm_num
      have hsum : (seq k).1 0 ^ 2 + 4 * archST n (seq k).2 ^ 2 = c ^ 2 * (3 / 4) := by
        rw [h0, hst]
        have : (c * r0 * z.val 0) ^ 2 + 4 * (c * (1 / 2 * r0 * -z.val 1)) ^ 2 =
            c ^ 2 * r0 ^ 2 * ((z.val 0) ^ 2 + (z.val 1) ^ 2) := by ring
        rw [this, hr0_sq, hzsq, mul_one]
      unfold archPoly; rw [hsum, h1, h2, h3]
      have hcsq1 : 1 < c ^ 2 := by nlinarith
      have hcsq2 : c ^ 2 ≤ 81 / 64 := by nlinarith
      nlinarith
    have hc_tend : Filter.Tendsto (fun k : ℕ => 1 + 1 / (8 * ((k : ℝ) + 1))) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (8 * ((k : ℝ) + 1))) Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (8 : ℝ) * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact h1.inv_tendsto_atTop.congr fun k => by simp [one_div]
      simpa using tendsto_const_nhds.add h0
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (Dq zD)) := by
      refine Filter.Tendsto.prodMk_nhds ?_ ?_
      · change Filter.Tendsto (fun k : ℕ => (seq k).1) Filter.atTop (𝓝 (Dq zD).1)
        have h1 : (fun k : ℕ => (seq k).1) = fun k : ℕ =>
            ((1 + 1 / (8 * ((k : ℝ) + 1))) * r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
          ext k i; fin_cases i <;> simp [seq, EuclideanSpace.single]
        have h2 : (Dq zD).1 = (1 * r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [Dq, zD, EuclideanSpace.single]
        rw [h1, h2]
        exact ((hc_tend.mul_const r0).mul_const (z.val 0)).smul_const _
      · change Filter.Tendsto (fun k : ℕ => (seq k).2) Filter.atTop (𝓝 (Dq zD).2)
        rw [tendsto_subtype_rng]
        have hm : max 0 (-z.val 1) = -z.val 1 := max_eq_right (by linarith)
        by_cases ho : n % 2 = 1
        · have hf1 : (fun k : ℕ => ((seq k).2 : ℝ)) = fun k : ℕ =>
              1 - (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * r0 * -z.val 1) :=
            funext fun k => by simp [seq, tOfST, ho]
          have hf2 : ((Dq zD).2 : ℝ) = 1 - 1 * ((1 / 2) * r0 * -z.val 1) := by
            dsimp only [Dq, zD, tOfST]; simp only [ho, ite_true, hm, one_mul]
          rw [hf1, hf2]
          exact tendsto_const_nhds.sub (hc_tend.mul_const ((1 / 2) * r0 * -z.val 1))
        · have hf1 : (fun k : ℕ => ((seq k).2 : ℝ)) = fun k : ℕ =>
              (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * r0 * -z.val 1) :=
            funext fun k => by simp [seq, tOfST, ho]
          have hf2 : ((Dq zD).2 : ℝ) = 1 * ((1 / 2) * r0 * -z.val 1) := by
            dsimp only [Dq, zD, tOfST]; simp only [ho, ite_false, hm, one_mul]
          rw [hf1, hf2]
          exact hc_tend.mul_const ((1 / 2) * r0 * -z.val 1)
    have hcont_at : ContinuousAt Φ.toFun (Dq zD) :=
      (Φ.continuous_toFun.mono (prod_mono ball_subset_closedBall Subset.rfl)).continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by
          rw [mem_ball_zero_iff]; change ‖EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0)‖ < 5
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hr0_pos]
          have h0 : |z.val 0| ≤ 1 := by
            have h := disk2_coord_norm_sq z.val
            rw [mem_sphere_zero_iff_norm.mp z.property] at h
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 1)]
          nlinarith, trivial⟩)
    have hlim : Filter.Tendsto (fun k => Φ.toFun (seq k)) Filter.atTop (𝓝 (D zD).val) :=
      hcont_at.tendsto.comp hseq_tend
    have hev := hlim.eventually (isOpen_interior.mem_nhds hi)
    obtain ⟨k, hk⟩ := hev.exists
    exact (interior_subset hk).2 ⟨seq k, hseq_open k, rfl⟩
  have hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n X) := by
    intro z hz
    let zS : S1 := ⟨z.val, hz⟩
    rcases le_total 0 (zS.val 1) with hup | hdn
    · exact Or.inr (hD_up zS hup)
    · exact Or.inl (hD_down zS hdn)
  have hD_plus : (D ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).val ∈ M0 := by
    change archUFun Φ (Φ.toFun (Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩)) = 0
    have hq4 : Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩ ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ := by
      refine ⟨?_, trivial⟩; rw [mem_closedBall_zero_iff]
      change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)‖ ≤ 4
      rw [Real.cos_zero, mul_one, PiLp.norm_single, Real.norm_of_nonneg hr0_pos.le]; linarith
    have hq5 := hDq_ball ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩
    unfold archUFun; rw [ite_eq_left ⟨_, hq4, rfl⟩, Φ.left_inv _ hq5]
    have hp0 : (Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).1 0 = r0 := by
      change (EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)) 0 = r0; simp
    have hpn : ‖(Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).1‖ = r0 := by
      change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)‖ = r0
      rw [Real.cos_zero, mul_one, PiLp.norm_single, Real.norm_of_nonneg hr0_pos.le]
    have hle0 : max (‖(Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).1‖ - 2)
        (1 / 2 - (Dq ⟨ePlus.val, sphere_subset_closedBall ePlus.property⟩).1 0) ≤ 0 := by
      rw [hp0, hpn]; exact max_le (by linarith) (by linarith)
    unfold archURaw; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hD_minus : (D ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).val ∈ M1 := by
    change archUFun Φ (Φ.toFun (Dq ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩)) = 1
    have hq4 : Dq ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩ ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ := by
      refine ⟨?_, trivial⟩; rw [mem_closedBall_zero_iff]
      change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos Real.pi)‖ ≤ 4
      rw [Real.cos_pi, mul_neg_one, PiLp.norm_single, norm_neg, Real.norm_of_nonneg hr0_pos.le]; linarith
    have hq5 := hDq_ball ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩
    unfold archUFun; rw [ite_eq_left ⟨_, hq4, rfl⟩, Φ.left_inv _ hq5]
    have hp0 : (Dq ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).1 0 = -r0 := by
      change (EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos Real.pi)) 0 = -r0; simp
    have hge1 : 1 ≤ max (‖(Dq ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).1‖ - 2)
        (1 / 2 - (Dq ⟨eMinus.val, sphere_subset_closedBall eMinus.property⟩).1 0) := by
      rw [hp0]; exact le_trans (by linarith) (le_max_right _ _)
    unfold archURaw; rw [min_eq_left hge1, max_eq_right zero_le_one]
  -- Choose `b_ext` above compact `M0 ∪ closure O`
  have hM0_sub4 : M0 ⊆ Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ) := by
    intro w hw; by_contra h4
    change archUFun Φ w = 0 at hw; unfold archUFun at hw; rw [ite_eq_right h4] at hw; norm_num at hw
  have hM0_comp : IsCompact M0 :=
    (Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ)
      (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl)).of_isClosed_subset hM0_cl hM0_sub4
  have hO_sub : closure O ⊆ {w | R.function w ≤ R.inputs.level b} :=
    closure_minimal (fun w hw => (hOB hw).2.le) (isClosed_le R.data.smooth.continuous continuous_const)
  have hM0O_comp : IsCompact (M0 ∪ closure O) :=
    hM0_comp.union ((R.exhaustion.isCompact b).of_isClosed_subset isClosed_closure (by rw [R.exhaustion_eq]; exact hO_sub))
  have hcov_exh : M0 ∪ closure O ⊆ ⋃ k : ℕ, {w | R.function w < R.inputs.level k} := by
    intro w _
    obtain ⟨k, hk⟩ := R.exhaustion.exists_mem w
    have hlt : R.inputs.level k < R.inputs.level (k + 1) := (R.inputs.lower k).trans (R.inputs.upper k)
    exact mem_iUnion.mpr ⟨k + 1, lt_of_le_of_lt (by simpa [R.exhaustion_eq] using hk) hlt⟩
  obtain ⟨Ffin, hFfin⟩ := hM0O_comp.elim_finite_subcover
    (fun k => {w | R.function w < R.inputs.level k})
    (fun _ => isOpen_lt R.data.smooth.continuous continuous_const) hcov_exh
  let b_ext := Ffin.sup id
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  have hM0_lt : M0 ∪ closure O ⊆ {w | R.function w < R.inputs.level b_ext} := by
    intro w hw
    obtain ⟨k, hkF, hkw⟩ := mem_iUnion₂.mp (hFfin hw)
    exact lt_of_lt_of_le hkw (hmono.monotone (Finset.le_sup (f := id) hkF))
  exact arch_obstruction_batch_ne_zero R hM0_cl hM1_cl hM_disj hM_cov u hu_range
    (fun _ h => h) (fun _ h => h) D hD_maps hD_plus hD_minus hD_up hD_down S hM0_lt Res

/-- Explicit regularity + invariants + `FrontierComponentsMeetSide` packet for `archTail n Φ`. -/
def ArchWitnessPacket (R : OriginalRealization U) : Prop :=
  ∀ d : ℕ, ∃ (m n h : ℕ) (X_init : Set (W U)) (Φ : ProductChartInTail U X_init),
    0 < n ∧ IsClosed X_init ∧
    X_init ⊆ {x | R.inputs.level (m + d) < R.function x} ∧
    {x | R.inputs.level h ≤ R.function x} ⊆ archTail n Φ ∧
    Nonempty (NeatFrontier U (archTail n Φ)) ∧
    InvUpTo 3 n (archTail n Φ) ∧
    ComponentsMeetFrontier U (minusSide n) (archTail n Φ) ∧
    FrontierComponentsMeetSide U (minusSide n) (archTail n Φ) ∧
    Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n (archTail n Φ)))

/-- COMPILED REFUTATION: `I4GeneratorBatchConnected R` (`I4CRepairR22.lean:143`) is FALSE
for any `R` carrying an arch witness (even with `FrontierComponentsMeetSide` satisfied!). -/
theorem not_i4GeneratorBatchConnected_of_archWitness (R : OriginalRealization U)
    (hw : ArchWitnessPacket R) : ¬ I4GeneratorBatchConnected R := by
  rintro ⟨d, hd⟩
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4, hFCM, hFG⟩ := hw d
  obtain ⟨b, -, hbatch⟩ := hd m n h hn
  have hab' : archTail n Φ ⊆ {x | R.inputs.level (m + d) < R.function x} :=
    fun x hx => hab hx.1
  obtain ⟨j, S, -, hdisj, O, hO, hSO, hOB, hzero⟩ :=
    hbatch (archTail n Φ) Nbad (isClosed_archTail n hX Φ) hInv3 hQ4 hFCM hab' hdeep hFG
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract (archTail n Φ) Nbad j S hdisj O hO hSO
  exact archTail_obstruction_batch_ne_zero R hX Φ Nbad S hOB Res (hzero Res)

#print axioms arch_obstruction_batch_ne_zero
#print axioms archTail_obstruction_batch_ne_zero
#print axioms not_i4GeneratorBatchConnected_of_archWitness

end Poincare4D.H1.Handle.I4C.ArchReview
