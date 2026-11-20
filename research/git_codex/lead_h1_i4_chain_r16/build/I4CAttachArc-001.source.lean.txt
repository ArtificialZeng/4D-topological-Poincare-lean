import I4CStatements
import H1HandleReduceR21
import HCCompact

/-!
# Attaching-arc connectivity, stratum separation, and empty-batch results (`I4CAttachArc`)

Helper lemmas for `I4CObstruction` (all ≤ 220 lines, zero open hypotheses):
- `isConnected_attachArc_two`: for `k = 2`, `attachArc p 2` is connected for every placement.
- `clopen_in_minusBoundary`: a clopen interior subset `C ⊆ frontier X` is clopen in `minusBoundary n X`.
- `placement_eq_interior_of_attach_in_interiorStratum`: any 2-handle attaching inside `C ⊆ int W` is `.interior`.
- `emptyHandleResultR2`: the identity `HandleResultR2` for an empty batch `j = 0` (`tail = X`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section AttachArcConnected

private def circleParam (θ : ℝ) : Disk 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private lemma circleParam_continuous : Continuous circleParam := by
  unfold circleParam
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma circleParam_apply0 (θ : ℝ) : circleParam θ 0 = Real.cos θ := rfl
private lemma circleParam_apply1 (θ : ℝ) : circleParam θ 1 = Real.sin θ := rfl

private lemma circleParam_mem_sphere (θ : ℝ) : circleParam θ ∈ sphere (0 : Disk 2) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleParam_apply0, circleParam_apply1, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma disk2_sq_sum {x : Disk 2} (hx : x ∈ sphere (0 : Disk 2) 1) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hx
  have hnn : 0 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by positivity
  have hsq := congrArg (· ^ 2) hx
  rw [Real.sq_sqrt hnn, one_pow] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma disk2_ext {x y : Disk 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma circleParam_surj_sphere : circleParam '' univ = sphere (0 : Disk 2) 1 := by
  ext x
  constructor
  · rintro ⟨θ, -, rfl⟩; exact circleParam_mem_sphere θ
  · intro hsph
    have hsq := disk2_sq_sum hsph
    have hx1_le : x 1 ≤ 1 := by nlinarith
    have hx1_ge : -1 ≤ x 1 := by nlinarith
    by_cases hx0 : 0 ≤ x 0
    · refine ⟨Real.arcsin (x 1), trivial, disk2_ext ?_ ?_⟩
      · rw [circleParam_apply0, Real.cos_arcsin]
        have hsub : 1 - x 1 ^ 2 = x 0 ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq hx0]
      · rw [circleParam_apply1, Real.sin_arcsin hx1_ge hx1_le]
    · have hx0' : 0 ≤ -x 0 := by linarith
      refine ⟨Real.pi - Real.arcsin (x 1), trivial, disk2_ext ?_ ?_⟩
      · rw [circleParam_apply0, Real.cos_pi_sub, Real.cos_arcsin]
        have hsub : 1 - x 1 ^ 2 = (-x 0) ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq hx0', neg_neg]
      · rw [circleParam_apply1, Real.sin_pi_sub, Real.sin_arcsin hx1_ge hx1_le]

/-- For `k = 2`, `attachArc p 2` (circle `S¹` or semicircle) is connected for every placement `p`. -/
theorem isConnected_attachArc_two (p : Placement) : IsConnected (attachArc p 2) := by
  cases p with
  | mixed s =>
    have himg : circleParam '' Icc (-(Real.pi / 2)) (Real.pi / 2) = attachArc (.mixed s) 2 := by
      ext x
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        refine ⟨circleParam_mem_sphere θ, ?_⟩
        change 0 ≤ fc (circleParam θ)
        simp only [fc, Nat.zero_lt_two, dite_true]
        exact Real.cos_nonneg_of_mem_Icc hθ
      · rintro ⟨hsph, hfc⟩
        have hsq := disk2_sq_sum hsph
        have hx0 : 0 ≤ x 0 := by simpa [fc] using hfc
        have hx1_le : x 1 ≤ 1 := by nlinarith
        have hx1_ge : -1 ≤ x 1 := by nlinarith
        refine ⟨Real.arcsin (x 1), Real.arcsin_mem_Icc (x 1), disk2_ext ?_ ?_⟩
        · rw [circleParam_apply0, Real.cos_arcsin]
          have hsub : 1 - x 1 ^ 2 = x 0 ^ 2 := by linarith
          rw [hsub, Real.sqrt_sq hx0]
        · rw [circleParam_apply1, Real.sin_arcsin hx1_ge hx1_le]
    rw [← himg]
    exact (isConnected_Icc (by linarith [Real.pi_pos])).image circleParam
      circleParam_continuous.continuousOn
  | interior =>
    change IsConnected (sphere (0 : Disk 2) 1)
    rw [← circleParam_surj_sphere]
    exact isConnected_univ.image circleParam circleParam_continuous.continuousOn
  | half s =>
    change IsConnected (sphere (0 : Disk 2) 1)
    rw [← circleParam_surj_sphere]
    exact isConnected_univ.image circleParam circleParam_continuous.continuousOn

theorem isConnected_attachArc_of_eq_two (p : Placement) {k : ℕ} (hk : k = 2) :
    IsConnected (attachArc p k) := by
  subst hk
  exact isConnected_attachArc_two p

end AttachArcConnected

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

lemma sideSet_isClosed (R : OriginalRealization U) (s : Side) : IsClosed (sideSet U s) := by
  cases s with
  | bottom => exact R.bottom_proper.isClosed_range
  | top => exact R.top_proper.isClosed_range

lemma sideSet_disjoint_interiorStratum (s : Side) :
    Disjoint (sideSet U s) (interiorStratum U) := by
  rw [disjoint_left]
  intro w hws hint
  cases s with
  | bottom => exact hint (Or.inl hws)
  | top => exact hint (Or.inr hws)

lemma isClosed_of_isClosed_in_closed {α : Type*} [TopologicalSpace α] {F C : Set α}
    (hF : IsClosed F) (hCF : C ⊆ F) (hC : IsClosed {x : F | x.val ∈ C}) : IsClosed C := by
  have heq : (Subtype.val : F → α) '' {x : F | x.val ∈ C} = C := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha; exact ⟨⟨a, hCF ha⟩, ha, rfl⟩
  rw [← heq]
  exact hF.isClosedMap_subtype_val _ hC

/-- A clopen subset `C ⊆ frontier X` lying in `interiorStratum U` is clopen in `minusBoundary n X`. -/
theorem clopen_in_minusBoundary (R : OriginalRealization U) {n : ℕ} {X C : Set (W U)}
    (hX : IsClosed X) (hC_sub : C ⊆ frontier X)
    (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ interiorStratum U) :
    IsClopen {x : minusBoundary n X | x.val.val ∈ C} := by
  have hC_cl : IsClosed C :=
    isClosed_of_isClosed_in_closed isClosed_frontier hC_sub hC_clopen.isClosed
  have hRest_cl : IsClosed (frontier X \ C) :=
    isClosed_of_isClosed_in_closed isClosed_frontier sdiff_subset (by
      have h := hC_clopen.isOpen.isClosed_compl
      convert h using 1
      ext x; simp)
  have hSide_cl : IsClosed (X ∩ sideSet U (minusSide n)) :=
    hX.inter (sideSet_isClosed R (minusSide n))
  have h1 : IsClosed {x : minusBoundary n X | x.val.val ∈ C} :=
    hC_cl.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have h2 : IsClosed ({x : minusBoundary n X | x.val.val ∈ C}ᶜ) := by
    have heq : ({x : minusBoundary n X | x.val.val ∈ C}ᶜ) =
        {x : minusBoundary n X | x.val.val ∈ (frontier X \ C) ∪ (X ∩ sideSet U (minusSide n))} := by
      ext x
      constructor
      · intro hx
        rcases x.property with hf | hs
        · exact Or.inl ⟨hf, hx⟩
        · exact Or.inr hs
      · rintro (⟨-, hnc⟩ | ⟨-, hs⟩) hc
        · exact hnc hc
        · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hC_int hc⟩
    rw [heq]
    exact (hRest_cl.union hSide_cl).preimage (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨h1, isClosed_compl_iff.mp h2⟩

/-- If a subtracted 2-handle site attaches inside `C ⊆ interiorStratum U`, its placement is `.interior`. -/
theorem placement_eq_interior_of_attach_in_interiorStratum
    {X C : Set (W U)} {N : NeatFrontier U X} (S : HandleSiteR2 X N .subtract)
    (hk : S.k = 2) (hC_int : C ⊆ interiorStratum U)
    (hsub : S.core '' attachArc S.placement S.k ⊆ C) :
    S.placement = .interior := by
  rcases S with ⟨k, _, _, p, core, _, _, _, hstr, _, _, _, _⟩
  dsimp only at hk hsub ⊢
  subst hk
  cases p with
  | interior => rfl
  | half s =>
    exfalso
    obtain ⟨v, hv⟩ := (isConnected_attachArc_two (.half s)).nonempty
    have hvDom : v ∈ coreDom (.half s) 2 := sphere_subset_closedBall hv
    exact (sideSet_disjoint_interiorStratum s).le_bot
      ⟨hstr ⟨v, hvDom, rfl⟩, hC_int (hsub ⟨v, hv, rfl⟩)⟩
  | mixed s =>
    exfalso
    let v0 : Disk 2 := circleParam (Real.pi / 2)
    have hv0_sph : v0 ∈ sphere (0 : Disk 2) 1 := circleParam_mem_sphere (Real.pi / 2)
    have hv0_fc : fc v0 = 0 := by
      simp [fc, v0, circleParam_apply0, Real.cos_pi_div_two]
    have hv0_att : v0 ∈ attachArc (.mixed s) 2 := ⟨hv0_sph, by change 0 ≤ fc v0; rw [hv0_fc]⟩
    have hv0_face : v0 ∈ coreFace (.mixed s) 2 := ⟨sphere_subset_closedBall hv0_sph, hv0_fc⟩
    exact (sideSet_disjoint_interiorStratum s).le_bot
      ⟨hstr.2 ⟨v0, hv0_face, rfl⟩, hC_int (hsub ⟨v0, hv0_att, rfl⟩)⟩

/-- The identity `HandleResultR2` for an empty batch (`j = 0`), with `tail = X` and `neat = N`. -/
def emptyHandleResultR2 {X : Set (W U)} (N : NeatFrontier U X) (mode : Mode)
    (S : Fin 0 → HandleSiteR2 X N mode) (O : Set (W U)) : HandleResultR2 X N mode S O := by
  have htr : trace mode X X = frontier X := by
    have hcl : closure X = X := (neat_isClosed N).closure_eq
    cases mode <;> simp [trace, frontier, hcl]
  have hret : StratRetract U (trace mode X X) (frontier X) := by
    rw [htr]
    exact ⟨Subset.rfl, ⟨fun q => q.2.val, continuous_subtype_val.comp continuous_snd⟩,
      fun _ => rfl, fun _ x => x.property, fun x => x.property, fun _ _ _ => rfl,
      fun _ _ h => h, fun _ _ h => h⟩
  exact {
    tail := X
    closed := neat_isClosed N
    neat := N
    outside := rfl
    nested := by cases mode <;> exact Subset.rfl
    core_done := fun i => Fin.elim0 i
    cocore := fun i => Fin.elim0 i
    retract_core := by simpa using hret
    retract_cocore := by simpa using hret }

end Poincare4D.H1.Handle.I4C
