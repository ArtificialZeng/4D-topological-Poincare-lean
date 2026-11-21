import I4CWitness
import I3CMixedObstruction
import Mathlib.Topology.UrysohnsLemma

/-!
# Arch obstruction core helpers (`I4CArchCore`)

Ported from `lead_review_h1_agy/probe_i4/dev/probe/ArchObstruction.lean` into official `I4C`
modules (`≤ 300` lines each). Provides hemisphere-preserving circle homotopies, relative `H₂`
generator on `(D², S¹)`, side disjointness, and the compact-exhaustion Urysohn separator.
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

abbrev ArchS1 := sphere (0 : Disk 2) 1

def archCircleVec (θ : ℝ) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

lemma archCircleVec_apply_zero (θ : ℝ) : archCircleVec θ 0 = Real.cos θ := rfl
lemma archCircleVec_apply_one (θ : ℝ) : archCircleVec θ 1 = Real.sin θ := rfl

lemma archCircleVec_norm (θ : ℝ) : ‖archCircleVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, archCircleVec_apply_zero, archCircleVec_apply_one,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

def archCirclePt (θ : ℝ) : ArchS1 :=
  ⟨archCircleVec θ, mem_sphere_zero_iff_norm.mpr (archCircleVec_norm θ)⟩

lemma continuous_archCirclePt : Continuous archCirclePt := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

def archEPlus : ArchS1 := archCirclePt 0
def archEMinus : ArchS1 := archCirclePt Real.pi

lemma archCirclePt_zero : archCirclePt 0 = archEPlus := rfl
lemma archCirclePt_pi : archCirclePt Real.pi = archEMinus := rfl
lemma archCirclePt_neg_zero : archCirclePt (-0) = archEPlus := by simp [archEPlus]
lemma archCirclePt_neg_pi : archCirclePt (-Real.pi) = archEMinus := by
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos (-Real.pi) = Real.cos Real.pi; simp
  · change Real.sin (-Real.pi) = Real.sin Real.pi; simp

lemma arch_disk2_coord_norm_sq (z : Disk 2) :
    (z 0) ^ 2 + (z 1) ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma arch_homotopic_id_of_hemisphere_preserving (g : C(ArchS1, ArchS1))
    (hplus : g archEPlus = archEPlus) (hminus : g archEMinus = archEMinus)
    (hup : ∀ z : ArchS1, 0 ≤ z.val 1 → 0 ≤ (g z).val 1)
    (hdown : ∀ z : ArchS1, z.val 1 ≤ 0 → (g z).val 1 ≤ 0) :
    g.Homotopic (ContinuousMap.id ArchS1) := by
  have hne : ∀ (t : unitInterval) (z : ArchS1),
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
      simp only [smul_neg, smul_smul] at h2; norm_num at h2; exact h2
    have h1 := congrArg (fun v : Disk 2 => v 1) hneg
    simp only [PiLp.neg_apply] at h1
    rcases lt_trichotomy (z.val 1) 0 with hlt | heq0 | hgt
    · linarith [hdown z hlt.le]
    · have hsq := arch_disk2_coord_norm_sq z.val
      rw [hnorm2, heq0] at hsq
      have hz0 : z.val 0 = 1 ∨ z.val 0 = -1 := by
        have : (z.val 0 - 1) * (z.val 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases hz0 with hz0 | hz0
      · have hze : z = archEPlus := by
          apply Subtype.ext; ext i; fin_cases i
          · change z.val 0 = Real.cos 0; simp [hz0]
          · change z.val 1 = Real.sin 0; simp [heq0]
        rw [hze, hplus] at hneg
        have hc0 := congrArg (fun v : Disk 2 => v 0) hneg
        change Real.cos 0 = -Real.cos 0 at hc0; norm_num at hc0
      · have hze : z = archEMinus := by
          apply Subtype.ext; ext i; fin_cases i
          · change z.val 0 = Real.cos Real.pi; simp [hz0]
          · change z.val 1 = Real.sin Real.pi; simp [heq0]
        rw [hze, hminus] at hneg
        have hc0 := congrArg (fun v : Disk 2 => v 0) hneg
        change Real.cos Real.pi = -Real.cos Real.pi at hc0; norm_num at hc0
    · linarith [hup z hgt.le]
  let raw : unitInterval × ArchS1 → Disk 2 :=
    fun q => (1 - (q.1 : ℝ)) • (g q.2).val + (q.1 : ℝ) • q.2.val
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

lemma arch_exists_relative_h2_disk_class (c : integralSingularHomology 1 ArchS1) :
    let eS : C(ArchS1, cxDiskTwoBoundary) :=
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

lemma sideSet_disjoint_ne {s' s : Side} (hne : s' ≠ s) :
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

/-- Urysohn separator on `W U` separating closed `C0W` (contained below `level b_ext`) from closed `C1W`. -/
lemma exists_arch_urysohn_separator (R : OriginalRealization U) {b_ext : ℕ}
    {C0W C1W : Set (W U)} (hC0W_cl : IsClosed C0W) (hC1W_cl : IsClosed C1W)
    (hC01_disj : Disjoint C0W C1W)
    (hC0_lt : C0W ⊆ {w | R.function w < R.inputs.level b_ext}) :
    ∃ fB : C(W U, ℝ), (∀ w, fB w ∈ Icc (0 : ℝ) 1) ∧
      (∀ w ∈ C0W, fB w = 0) ∧ (∀ w ∈ C1W, fB w = 1) := by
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
        · rw [dite_eq_left hwk]; exact hfK1 (x := ⟨w, hwk⟩) (Or.inr hw)
        · rw [dite_eq_right hwk]
  refine ⟨⟨fBfun, hfB_cont⟩, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · change fBfun w ∈ Icc 0 1; unfold fBfun
    by_cases hwk : w ∈ K
    · rw [dite_eq_left hwk]; exact hfKrange ⟨w, hwk⟩
    · rw [dite_eq_right hwk]; exact ⟨zero_le_one, le_rfl⟩
  · have hwk : w ∈ K := by rw [hK_eq]; exact (show R.function w < R.inputs.level b_ext from hC0_lt hw).le
    change fBfun w = 0; unfold fBfun; rw [dite_eq_left hwk]; exact hfK0 (x := ⟨w, hwk⟩) hw
  · change fBfun w = 1; unfold fBfun
    by_cases hwk : w ∈ K
    · rw [dite_eq_left hwk]; exact hfK1 (x := ⟨w, hwk⟩) (Or.inl hw)
    · rw [dite_eq_right hwk]

end Poincare4D.H1.Handle.I4C
