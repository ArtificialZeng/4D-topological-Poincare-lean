import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B_ContractionAndCrossGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Direct Seal (`04G + 04H_ThinF + 06C + 07 + 08 + 09B`), Part 1:
# Pre-Collar Canonical `G'–G'` Filling Discs & Embedded Sub-Discs in Box/Point-Deleted `OpenD2`

Provides two completely self-contained foundational engines for the direct `Stage3 → 07` seal of
`P1AWhitneyCompletionHyp_v4_canon`:

1. **Section 1 — Two-Path Loops, Annular Disc Gluing, & Pre-Collar `G'–G'` Filling Discs**:
   - `swarmW11TwoPathLoop`: canonical `BoundaryS1` loop matching `whitneySegLoop` verbatim.
   - `swarmW11GlueAnnularHomotopy`: glues a continuous annular homotopy onto a `ClosedD2` filling disc.
   - `swarmW11PuncSpherePath`: canonical stereographic straight-line path in `SphereS2 \ {u₀}`.
   - `SwarmW11CanonicalGFillings` & `swarmW11_exists_canonicalGFillings`: unconditionally builds a
     **locally finite** family of `(chainControlRadius η_fill 3)`-controlled filling discs in
     `M \ stage3WhitneyObstacle P A.F` for EVERY paired `A.G i ∩ A.G j` (`i ≠ j`) and `A.G i ∩ A.G i`
     opposite-sign pair, yielding a **CLOSED** set `Z_fill` disjoint from `stage3WhitneyObstacle P A.F`
     strictly BEFORE choosing any corner chart scale `ε_c k` or outer collar radius `r_e k`!

2. **Section 2 — Path-Connectedness of Box/Point-Deleted `OpenD2`, Ball-Slide Diffeomorphisms, &
   Pairwise-Disjoint Embedded Framed Sub-Discs**:
   - `swarmW11_isPathConnected_sdiff_rect` & `swarmW11_isPathConnected_sdiff_finset_rects`: removing
     finitely many compact axis-aligned rectangles (including degenerate single-point rectangles
     and horizontal Whitney strip segments) contained in `U` from an open path-connected `U ⊆ Euc 2`
     leaves an open path-connected set.
   - `swarmW11_exists_ball_slide_diffeo` & `swarmW11_exists_open_move_diffeo`: `SmoothEucDiffeo 2`
     fixing `Uᶜ` pointwise and moving `a ↦ b` in any open path-connected `U ⊆ Euc 2`.
   - `swarmW11_exists_multi_disjoint_subdiscs_in_open`: builds `m` **pairwise-disjoint** globally
     embedded `CInfFramedDisc` sub-discs of `F` strictly inside an open path-connected `V ⊆ OpenD2`
     carrying prescribed pairwise-distinct pairs `(x_start r, x_end r)` to `(0, u_end r)` for
     zero-duplication obstacle-avoiding pipe tubing!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators unitInterval

/-! ## Section 1: Two-Path Loops, Annular Disc Gluing, & Pre-Collar Canonical `G'–G'` Filling Discs -/

section PreCollarCanonicalFillings

/-- Boundary semicircle parameter `t(z) = (1 - z 0) / 2 ∈ [0, 1]` matching `whitneySegLoop`. -/
def swarmW11LoopParam (z : BoundaryS1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 - (z : Euc 2) 0) / 2, by
    have hz : |(z : Euc 2) 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
      rw [mem_sphere_zero_iff_norm.mp z.2, Real.norm_eq_abs] at h
      exact h
    constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]⟩

lemma continuous_swarmW11LoopParam : Continuous swarmW11LoopParam :=
  ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    continuous_subtype_val)).div_const 2).subtype_mk _

/-- Canonical `BoundaryS1` loop built from two paths `α, β : [0, 1] → X` with matching endpoints,
agreeing pointwise with `whitneySegLoop` when `α = f ∘ seg(x₁, x₂)` and `β = g ∘ seg(y₁, y₂)`. -/
def swarmW11TwoPathLoop {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X))
    (h0 : α swarmUnitI0 = β swarmUnitI0)
    (h1 : α swarmUnitI1 = β swarmUnitI1) : C(BoundaryS1, X) where
  toFun z := if 0 ≤ (z : Euc 2) 1 then α (swarmW11LoopParam z) else β (swarmW11LoopParam z)
  continuous_toFun := by
    let C₁ : Set BoundaryS1 := {z : BoundaryS1 | 0 ≤ (z : Euc 2) 1}
    let C₂ : Set BoundaryS1 := {z : BoundaryS1 | (z : Euc 2) 1 ≤ 0}
    have hC₁ : IsClosed C₁ :=
      isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
    have hC₂ : IsClosed C₂ :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val) continuous_const
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext z; simp only [mem_union, mem_univ, iff_true, C₁, C₂, mem_ofPred_eq]; exact le_total 0 _
    have hagree : ∀ z ∈ C₁ ∩ C₂, α (swarmW11LoopParam z) = β (swarmW11LoopParam z) := by
      intro z ⟨h1z, h2z⟩
      have hz1 : (z : Euc 2) 1 = 0 := le_antisymm h2z h1z
      have hsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
        rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [hz1] at hsq
      have h0sq : (z : Euc 2) 0 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp h0sq with hpos | hneg
      · have hp : swarmW11LoopParam z = swarmUnitI0 := Subtype.ext (by simp [swarmW11LoopParam, hpos])
        rw [hp]; exact h0
      · have hp : swarmW11LoopParam z = swarmUnitI1 := Subtype.ext (by simp [swarmW11LoopParam, hneg])
        rw [hp]; exact h1
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂
    · exact (α.continuous.comp continuous_swarmW11LoopParam).continuousOn.congr fun z hz => by
        dsimp only; split_ifs with h
        · rfl
        · exact absurd hz h
    · exact (β.continuous.comp continuous_swarmW11LoopParam).continuousOn.congr fun z hz => by
        dsimp only; split_ifs with h
        · exact hagree z ⟨h, hz⟩
        · rfl

lemma swarmW11TwoPathLoop_range_subset {X : Type*} [TopologicalSpace X]
    (α β : C(Set.Icc (0 : ℝ) 1, X))
    (h0 : α swarmUnitI0 = β swarmUnitI0)
    (h1 : α swarmUnitI1 = β swarmUnitI1) :
    Set.range (swarmW11TwoPathLoop α β h0 h1) ⊆ Set.range α ∪ Set.range β := by
  rintro _ ⟨z, rfl⟩
  dsimp only [swarmW11TwoPathLoop, ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨swarmW11LoopParam z, rfl⟩
  · exact Or.inr ⟨swarmW11LoopParam z, rfl⟩

lemma swarmW11TwoPathLoop_eq_whitneySegLoop {X : Type} [TopologicalSpace X]
    (f g : C(ClosedD2, X)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂) (z : BoundaryS1) :
    swarmW11TwoPathLoop (f.comp (closedD2SegPath x₁ x₂)) (g.comp (closedD2SegPath y₁ y₂))
      (by simp [closedD2SegPath, closedD2Seg, h₁])
      (by simp [closedD2SegPath, closedD2Seg, h₂]) z =
    whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z :=
  rfl

/-- **Annular Homotopy Gluing**: glues a continuous homotopy `H : [0, 1] × BoundaryS1 → X`
from `γ₀` (at `0`) to `γ₁` (at `1`) onto a filling disc `D₀` of `γ₀`, producing a filling disc
`D : C(ClosedD2, X)` of `γ₁` with `Set.range D ⊆ Set.range D₀ ∪ Set.range H`! -/
def swarmW11GlueAnnularHomotopy {X : Type*} [TopologicalSpace X]
    (D₀ : C(ClosedD2, X)) (γ₀ γ₁ : C(BoundaryS1, X))
    (hD₀ : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = γ₀ z)
    (H : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, X))
    (hH0 : ∀ z : BoundaryS1, H (swarmUnitI0, z) = γ₀ z)
    (hH1 : ∀ z : BoundaryS1, H (swarmUnitI1, z) = γ₁ z) :
    {D : C(ClosedD2, X) //
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ₁ z) ∧
      Set.range D ⊆ Set.range D₀ ∪ Set.range H} := by
  let C_in : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}
  let C_out : Set ClosedD2 := {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}
  have hCin : IsClosed C_in :=
    isClosed_le continuous_subtype_val.norm continuous_const
  have hCout : IsClosed C_out :=
    isClosed_le continuous_const continuous_subtype_val.norm
  have hcov : C_in ∪ C_out = Set.univ := by
    ext u; simp only [mem_union, mem_univ, iff_true, C_in, C_out, mem_ofPred_eq]; exact le_total _ _
  let innerScale : C(ClosedD2, ClosedD2) :=
    ⟨fun u => ⟨(2 / max (1 : ℝ) (2 * ‖(u : Euc 2)‖)) • (u : Euc 2), by
      have hm_pos : 0 < max (1 : ℝ) (2 * ‖(u : Euc 2)‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_le_one hm_pos]
      exact le_max_right _ _⟩,
      continuous_induced_rng.mpr
        ((continuous_const.div (continuous_const.max (continuous_const.mul continuous_subtype_val.norm))
          fun u => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul
          continuous_subtype_val)⟩
  let uDir : ClosedD2 → BoundaryS1 := fun u =>
    ⟨if h : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ then ‖(u : Euc 2)‖⁻¹ • (u : Euc 2) else WithLp.toLp 2 ![1, 0], by
      split_ifs with h
      · have hpos : 0 < ‖(u : Euc 2)‖ := by linarith
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
          inv_mul_cancel₀ hpos.ne']
      · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have huDir_cont : ContinuousOn uDir C_out := by
    have hval : ContinuousOn (fun u : ClosedD2 => ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)) C_out := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_subtype_val.norm.continuousOn fun u hu => ?_)
        continuous_subtype_val.continuousOn
      have hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu
      linarith
    have hsub : ContinuousOn (fun u : ClosedD2 => (uDir u : Euc 2)) C_out :=
      hval.congr fun u hu => by
        have hu' : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu
        simp only [uDir, hu', ↓reduceDIte]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hsub).subtype_mk _)
  let f_in : ClosedD2 → X := fun u => D₀ (innerScale u)
  let f_out : ClosedD2 → X := fun u => H (swarmClampIcc (2 * ‖(u : Euc 2)‖ - 1), uDir u)
  let F : ClosedD2 → X := fun u => if ‖(u : Euc 2)‖ ≤ 1 / 2 then f_in u else f_out u
  have hagree : ∀ u ∈ C_in ∩ C_out, f_in u = f_out u := by
    intro u ⟨h1, h2⟩
    have hnorm : ‖(u : Euc 2)‖ = 1 / 2 := le_antisymm h1 h2
    have hcl : swarmClampIcc (2 * ‖(u : Euc 2)‖ - 1) = swarmUnitI0 := Subtype.ext (by
      rw [hnorm, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, swarmClampIcc_eq_of_mem le_rfl zero_le_one])
    have hpt : innerScale u = boundaryS1ToD2 (uDir u) := by
      apply Subtype.ext
      change (2 / max (1 : ℝ) (2 * ‖(u : Euc 2)‖)) • (u : Euc 2) =
        if (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ then ‖(u : Euc 2)‖⁻¹ • (u : Euc 2) else WithLp.toLp 2 ![1, 0]
      split_ifs with h
      · rw [hnorm]; norm_num
      · exact absurd h2 h
    change D₀ (innerScale u) = H (swarmClampIcc (2 * ‖(u : Euc 2)‖ - 1), uDir u)
    rw [hpt, hD₀, hcl, hH0]
  have hf_in_cont : ContinuousOn f_in C_in := (D₀.continuous.comp innerScale.continuous).continuousOn
  have hf_out_cont : ContinuousOn f_out C_out :=
    H.continuous.comp_continuousOn
      ((continuous_swarmClampIcc.comp ((continuous_const.mul continuous_subtype_val.norm).sub
        continuous_const)).continuousOn.prodMk huDir_cont)
  have hF_cont : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCin hCout
    · exact hf_in_cont.congr fun u hu => by
        have hu' : ‖(u : Euc 2)‖ ≤ 1 / 2 := hu
        simp only [F, hu', ↓reduceIte]
    · exact hf_out_cont.congr fun u hu => by
        dsimp only [F]
        by_cases hle : ‖(u : Euc 2)‖ ≤ 1 / 2
        · simp only [hle, ↓reduceIte]; exact hagree u ⟨hle, hu⟩
        · simp only [hle, ↓reduceIte]
  refine ⟨⟨F, hF_cont⟩, fun z => ?_, ?_⟩
  · have hnorm : ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hnot : ¬ ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ ≤ 1 / 2 := by rw [hnorm]; norm_num
    have hge : (1 / 2 : ℝ) ≤ ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ := by rw [hnorm]; norm_num
    change F (boundaryS1ToD2 z) = γ₁ z
    simp only [F, hnot, ↓reduceIte]
    dsimp only [f_out]
    have hcl : swarmClampIcc (2 * ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ - 1) = swarmUnitI1 :=
      Subtype.ext (by rw [hnorm, show (2 : ℝ) * 1 - 1 = 1 by norm_num, swarmClampIcc_eq_of_mem zero_le_one le_rfl])
    have hdir : uDir (boundaryS1ToD2 z) = z := by
      apply Subtype.ext
      change (if (1 / 2 : ℝ) ≤ ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ then
        ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)
        else WithLp.toLp 2 ![1, 0]) = (z : Euc 2)
      split_ifs
      rw [hnorm, inv_one, one_smul]; rfl
    rw [hcl, hdir, hH1]
  · rintro _ ⟨u, rfl⟩
    dsimp only [ContinuousMap.coe_mk, F]
    split_ifs
    · exact Or.inl ⟨innerScale u, rfl⟩
    · exact Or.inr ⟨(swarmClampIcc (2 * ‖(u : Euc 2)‖ - 1), uDir u), rfl⟩

/-- Canonical stereographic straight-line path in `SphereS2 \ {u₀}` connecting `a ≠ u₀` to `b ≠ u₀`. -/
def swarmW11PuncSpherePath (u₀ a b : SphereS2) : C(Set.Icc (0 : ℝ) 1, SphereS2) where
  toFun t := swarmW09B_sphereChart u₀
    ((1 - t.1) • swarmW09B_sphereChartInv u₀ a + t.1 • swarmW09B_sphereChartInv u₀ b)
  continuous_toFun :=
    (swarmW09B_sphereChart_continuous u₀).comp
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))

lemma swarmW11PuncSpherePath_zero (u₀ a b : SphereS2) (ha : a ≠ u₀) :
    swarmW11PuncSpherePath u₀ a b swarmUnitI0 = a := by
  change swarmW09B_sphereChart u₀ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = a
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  exact swarmW09B_sphereChart_inv_right u₀ ha

lemma swarmW11PuncSpherePath_one (u₀ a b : SphereS2) (hb : b ≠ u₀) :
    swarmW11PuncSpherePath u₀ a b swarmUnitI1 = b := by
  change swarmW09B_sphereChart u₀ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • _) = b
  simp only [sub_self, zero_smul, one_smul, zero_add]
  exact swarmW09B_sphereChart_inv_right u₀ hb

lemma swarmW11PuncSpherePath_ne_pole (u₀ a b : SphereS2) (t : Set.Icc (0 : ℝ) 1) :
    swarmW11PuncSpherePath u₀ a b t ≠ u₀ :=
  swarmW09B_sphereChart_ne_pole u₀ _

/-- Helper: fixed-point-free opposite-sign involution directly from `IsAlgebraicallyBalanced`. -/
lemma swarmW11_exists_involution_of_balanced {α : Type*} {S : Set α} {sgn : α → ℤ}
    (hB : IsAlgebraicallyBalanced S sgn) :
    ∃ inv : S → S, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧ ∀ p, sgn (inv p).1 = -sgn p.1 := by
  classical
  obtain ⟨_, hpm, ⟨e⟩⟩ := hB
  let inv : S → S := fun p =>
    if h : sgn p.1 = 1 then
      ⟨(e ⟨p.1, p.2, h⟩).1, (e ⟨p.1, p.2, h⟩).2.1⟩
    else
      ⟨(e.symm ⟨p.1, p.2, (hpm p.1 p.2).resolve_left h⟩).1,
        (e.symm ⟨p.1, p.2, (hpm p.1 p.2).resolve_left h⟩).2.1⟩
  have hsgn : ∀ p : S, sgn (inv p).1 = -sgn p.1 := fun p => by
    dsimp only [inv]
    split_ifs with h
    · have he := (e ⟨p.1, p.2, h⟩).2.2
      change sgn (e ⟨p.1, p.2, h⟩).1 = -sgn p.1
      rw [he, h]
    · have hm : sgn p.1 = -1 := (hpm p.1 p.2).resolve_left h
      have he := (e.symm ⟨p.1, p.2, hm⟩).2.2
      change sgn (e.symm ⟨p.1, p.2, hm⟩).1 = -sgn p.1
      rw [he, hm]; norm_num
  refine ⟨inv, fun p => ?_, fun p hp => ?_, hsgn⟩
  · dsimp only [inv]
    by_cases h : sgn p.1 = 1
    · simp only [h, ↓reduceDIte]
      have hneg : sgn (e ⟨p.1, p.2, h⟩).1 ≠ 1 := by
        rw [(e ⟨p.1, p.2, h⟩).2.2]; norm_num
      simp only [hneg, ↓reduceDIte]
      apply Subtype.ext
      change (e.symm (e ⟨p.1, p.2, h⟩)).1 = p.1
      rw [e.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
      have hm : sgn p.1 = -1 := (hpm p.1 p.2).resolve_left h
      have hpos : sgn (e.symm ⟨p.1, p.2, hm⟩).1 = 1 := (e.symm ⟨p.1, p.2, hm⟩).2.2
      simp only [hpos, ↓reduceDIte]
      apply Subtype.ext
      change (e (e.symm ⟨p.1, p.2, hm⟩)).1 = p.1
      rw [e.apply_symm_apply]
  · have h1 := hsgn p
    rw [hp] at h1
    rcases hpm p.1 p.2 with h | h <;> linarith

/-- **Pre-Collar Canonical `G'–G'` Filling Disc Bundle**:
Constructed strictly from `A : Stage3CassonGeometricData` BEFORE choosing any corner chart scales
`ε_c k` or outer collar radii `r_e k`! Carries:
- the unique `A.diag i` pole `u₀ i : SphereS2` on each `A.G i`,
- fixed-point-free opposite-sign involutions `inv_ne` (`i ≠ j`) and `inv_self` (`i = j`) on
  `A.G i ∩ A.G j`,
- `(chainControlRadius η_fill 3)`-controlled filling discs in `M \ stage3WhitneyObstacle P A.F`
  for every paired canonical punctured-sphere loop,
- a **CLOSED** locally finite union `Z_fill` disjoint from `stage3WhitneyObstacle P A.F`! -/
structure SwarmW11CanonicalGFillings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  x₀ : ι → ClosedD2
  u₀ : ι → SphereS2
  diag_eq : ∀ i, (A.F i).core (x₀ i) = (A.G i).core (u₀ i)
  ne_u₀_of_G_inter : ∀ i j (u v : SphereS2), (i, u) ≠ (j, v) →
    (A.G i).core u = (A.G j).core v → u ≠ u₀ i ∧ v ≠ u₀ j
  inv_ne : ∀ i j, i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}
  inv_ne_invol : ∀ i j h, Function.Involutive (inv_ne i j h)
  inv_ne_nofix : ∀ i j h p, inv_ne i j h p ≠ p
  inv_ne_opp : ∀ i j h p,
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (A.G i) (inv_ne i j h p).1.1)
      (sphereLocalCoreMap4D (A.G j) (inv_ne i j h p).1.2)
      (sphereLocalCoord4D (inv_ne i j h p).1.1) (sphereLocalCoord4D (inv_ne i j h p).1.2) =
    -manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (A.G i) p.1.1) (sphereLocalCoreMap4D (A.G j) p.1.2)
      (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  inv_self : ∀ i,
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} →
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
  inv_self_invol : ∀ i, Function.Involutive (inv_self i)
  inv_self_nofix : ∀ i p, inv_self i p ≠ p
  inv_self_opp : ∀ i p,
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (A.G i) (inv_self i p).1.1)
      (sphereLocalCoreMap4D (A.G i) (inv_self i p).1.2)
      (sphereLocalCoord4D (inv_self i p).1.1) (sphereLocalCoord4D (inv_self i p).1.2) =
    -manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (A.G i) p.1.1) (sphereLocalCoreMap4D (A.G i) p.1.2)
      (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  fill_ne : ∀ (i j : ι), i ≠ j →
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} → C(ClosedD2, M)
  fill_ne_bdry : ∀ i j h p (z : BoundaryS1),
    fill_ne i j h p (boundaryS1ToD2 z) =
      swarmW11TwoPathLoop
        ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_ne i j h p).1.1))
        ((A.G j).core.comp (swarmW11PuncSpherePath (u₀ j) p.1.2 (inv_ne i j h p).1.2))
        (by
          have hp := ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [h]) p.2
          simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
            swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2)
        (by
          have hq := ne_u₀_of_G_inter i j (inv_ne i j h p).1.1 (inv_ne i j h p).1.2 (by simp [h]) (inv_ne i j h p).2
          simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
            swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_ne i j h p).2) z
  fill_ne_small : ∀ i j h p,
    HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (Set.range (fill_ne i j h p))
  fill_self : ∀ (i : ι),
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} → C(ClosedD2, M)
  fill_self_bdry : ∀ i p (z : BoundaryS1),
    fill_self i p (boundaryS1ToD2 z) =
      swarmW11TwoPathLoop
        ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_self i p).1.1))
        ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.2 (inv_self i p).1.2))
        (by
          have hp := ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2
          simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
            swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2.2)
        (by
          have hq := ne_u₀_of_G_inter i i (inv_self i p).1.1 (inv_self i p).1.2
            (by simp [(inv_self i p).2.1]) (inv_self i p).2.2
          simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
            swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_self i p).2.2) z
  fill_self_small : ∀ i p,
    HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (Set.range (fill_self i p))
  Z_fill : Set M
  isClosed_Z_fill : IsClosed Z_fill
  disjoint_Z_fill_obs : Disjoint Z_fill (stage3WhitneyObstacle P A.F)
  fill_ne_sub_Z_fill : ∀ i j h p, Set.range (fill_ne i j h p) ⊆ Z_fill
  fill_self_sub_Z_fill : ∀ i p, Set.range (fill_self i p) ⊆ Z_fill

/-- **Unconditional Pre-Collar Canonical `G'–G'` Filling Theorem**:
Uses `04G`'s unconditional `swarmW04G_exists_stage3CleanDualOutput` + `one_connected_compl_cores_of_P`
at `chainControlRadius η_fill 3` + `swarmW08_locallyFinite_fillingDiscs_of_anchors` to construct
`SwarmW11CanonicalGFillings A` with zero extra hypotheses! -/
theorem swarmW11_exists_canonicalGFillings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW11CanonicalGFillings A) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  -- Step 1: One-connectedness of `M \ stage3WhitneyObstacle P A.F` at `(p1aRebasedOuterRadius η_fill, chainControlRadius η_fill 3)`!
  obtain ⟨S0, hS0F, _⟩ := swarmW04G_exists_stage3CleanDualOutput η_fill P A
  have hobs_eq : stage3WhitneyObstacle P S0.F' = stage3WhitneyObstacle P A.F := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp [hS0F]
  have h1c_S0 : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P S0.F'} => r x.1)
      (p1aRebasedOuterRadius η_fill) (chainControlRadius η_fill 3 (by omega)) :=
    S0.one_connected_compl_cores_of_P
      (fun t => (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t))
      (fun t => (p1aPieceInputRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t))
      (fun _ => le_rfl)
  have h1c : IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P A.F} => r x.1)
      (p1aRebasedOuterRadius η_fill) (chainControlRadius η_fill 3 (by omega)) := by
    rwa [hobs_eq] at h1c_S0
  -- Step 2: Unique `A.diag i` poles `u₀ i` and avoidance of `stage3WhitneyObstacle P A.F` on `SphereS2 \ {u₀ i}`.
  choose x₀ u₀ hdiag using A.diag
  have hG_avoid_obs : ∀ (i : ι) (u : SphereS2), u ≠ u₀ i → (A.G i).core u ∉ stage3WhitneyObstacle P A.F := by
    intro i u hne hmem
    rcases hmem with (hK | hbdy) | hFs
    · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨u, rfl⟩) hK
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
      exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨u, rfl⟩) hj
    · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
      by_cases hji : j = i
      · subst j; exact hne (A.diag_unique i x (x₀ i) u (u₀ i) hx (hdiag i)).2
      · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨u, rfl⟩
  have hne_u₀ : ∀ i j (u v : SphereS2), (i, u) ≠ (j, v) →
      (A.G i).core u = (A.G j).core v → u ≠ u₀ i ∧ v ≠ u₀ j := by
    intro i j u v hne hEq
    constructor
    · intro hu; subst hu
      exact A.no_triple (Sum.inr (i, u₀ i)) (Sum.inr (j, v)) (Sum.inl (i, x₀ i))
        (fun h => hne (Sum.inr.inj h)) (by simp) (by simp) hEq (hdiag i).symm
    · intro hv; subst hv
      exact A.no_triple (Sum.inr (j, u₀ j)) (Sum.inr (i, u)) (Sum.inl (j, x₀ j))
        (fun h => hne (Sum.inr.inj h).symm) (by simp) (by simp) hEq.symm (hdiag j).symm
  -- Step 3: Opposite-sign involutions from `A.GG_ne_balanced` and `A.GG_self_balanced`.
  have hinv_ne_ex := fun i j (h : i ≠ j) => swarmW11_exists_involution_of_balanced (A.GG_ne_balanced i j h)
  choose inv_ne hinv_ne_invol hinv_ne_nofix hinv_ne_opp using hinv_ne_ex
  have hinv_self_ex := fun i => swarmW11_exists_involution_of_balanced (A.GG_self_balanced i)
  choose inv_self hinv_self_invol hinv_self_nofix hinv_self_opp using hinv_self_ex
  -- Step 4: Scale helper — every `A.G i` has diameter `≤ chainControlRadius (p1aRebasedOuterRadius η_fill) 3`.
  have hG_le_chain : ∀ t : HalfLine,
      p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
        chainControlRadius (p1aRebasedOuterRadius η_fill) 3 (by omega) t := fun t =>
    (swarmW02_cassonRadius_le_piece η_fill t).trans (swarmW08_stage4PieceRadius_le_chain3_outer η_fill t)
  -- Helper: fill any `p1aRebasedOuterRadius`-small loop in `M \ stage3WhitneyObstacle P A.F`.
  have hfill_loop : ∀ (γ : C(BoundaryS1, M)),
      HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range γ) →
      Disjoint (Set.range γ) (stage3WhitneyObstacle P A.F) →
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
        Disjoint (Set.range D) (stage3WhitneyObstacle P A.F) ∧
        HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (Set.range D) := by
    intro γ hsm hav
    let γSub : C(BoundaryS1, {y : M // y ∉ stage3WhitneyObstacle P A.F}) :=
      ⟨fun z => ⟨γ z, Set.disjoint_left.mp hav ⟨z, rfl⟩⟩, γ.continuous.subtype_mk _⟩
    have hγSub : HasControlDiameter (fun x : {y : M // y ∉ stage3WhitneyObstacle P A.F} => r x.1)
        (p1aRebasedOuterRadius η_fill) (Set.range γSub) := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩; exact hsm (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
    obtain ⟨Dsub, hDb, hDs⟩ := h1c γSub hγSub
    refine ⟨⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩,
      fun z => congrArg Subtype.val (hDb z), ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem; exact (Dsub u).2 hmem
    · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩; exact hDs (Dsub u₁) ⟨u₁, rfl⟩ (Dsub u₂) ⟨u₂, rfl⟩
  -- Step 5: Fill all distinct-pair and self-pair canonical loops.
  have hfill_ne_ex : ∀ (i j : ι) (h : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          swarmW11TwoPathLoop
            ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_ne i j h p).1.1))
            ((A.G j).core.comp (swarmW11PuncSpherePath (u₀ j) p.1.2 (inv_ne i j h p).1.2))
            (by
              have hp := hne_u₀ i j p.1.1 p.1.2 (by simp [h]) p.2
              simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
                swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2)
            (by
              have hq := hne_u₀ i j (inv_ne i j h p).1.1 (inv_ne i j h p).1.2 (by simp [h]) (inv_ne i j h p).2
              simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
                swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_ne i j h p).2) z) ∧
        Disjoint (Set.range D) (stage3WhitneyObstacle P A.F) ∧
        HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (Set.range D) := by
    intro i j h p
    let γ := swarmW11TwoPathLoop
      ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_ne i j h p).1.1))
      ((A.G j).core.comp (swarmW11PuncSpherePath (u₀ j) p.1.2 (inv_ne i j h p).1.2))
      (by
        have hp := hne_u₀ i j p.1.1 p.1.2 (by simp [h]) p.2
        simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
          swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2)
      (by
        have hq := hne_u₀ i j (inv_ne i j h p).1.1 (inv_ne i j h p).1.2 (by simp [h]) (inv_ne i j h p).2
        simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
          swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_ne i j h p).2)
    have hγ_sub : Set.range γ ⊆ Set.range (A.G i).framing ∪ Set.range (A.G j).framing := by
      refine (swarmW11TwoPathLoop_range_subset _ _ _ _).trans (Set.union_subset_union ?_ ?_)
      · rintro _ ⟨t, rfl⟩; exact (A.G i).range_core_subset ⟨_, rfl⟩
      · rintro _ ⟨t, rfl⟩; exact (A.G j).range_core_subset ⟨_, rfl⟩
    have hγ_sm : HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range γ) := by
      have hstar := hasControlDiameter_star_union
        (A := Set.range (A.G i).framing) (B := fun _ : Unit => Set.range (A.G j).framing)
        (hasControlDiameter_mono_radius hG_le_chain (A.G_small i))
        (fun _ => hasControlDiameter_mono_radius hG_le_chain (A.G_small j))
        (fun _ => ⟨(A.G i).core p.1.1, (A.G i).range_core_subset ⟨p.1.1, rfl⟩,
          p.2 ▸ (A.G j).range_core_subset ⟨p.1.2, rfl⟩⟩)
      simp only [Set.iUnion_const] at hstar
      exact hstar.mono hγ_sub
    have hγ_av : Disjoint (Set.range γ) (stage3WhitneyObstacle P A.F) := by
      rw [Set.disjoint_left]
      intro y hy
      rcases swarmW11TwoPathLoop_range_subset _ _ _ _ hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact hG_avoid_obs i _ (swarmW11PuncSpherePath_ne_pole _ _ _ t)
      · exact hG_avoid_obs j _ (swarmW11PuncSpherePath_ne_pole _ _ _ t)
    exact hfill_loop γ hγ_sm hγ_av
  choose fill_ne hfill_ne_bdry hfill_ne_av hfill_ne_sm using hfill_ne_ex
  have hfill_self_ex : ∀ (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          swarmW11TwoPathLoop
            ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_self i p).1.1))
            ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.2 (inv_self i p).1.2))
            (by
              have hp := hne_u₀ i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2
              simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
                swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2.2)
            (by
              have hq := hne_u₀ i i (inv_self i p).1.1 (inv_self i p).1.2
                (by simp [(inv_self i p).2.1]) (inv_self i p).2.2
              simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
                swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_self i p).2.2) z) ∧
        Disjoint (Set.range D) (stage3WhitneyObstacle P A.F) ∧
        HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (Set.range D) := by
    intro i p
    let γ := swarmW11TwoPathLoop
      ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.1 (inv_self i p).1.1))
      ((A.G i).core.comp (swarmW11PuncSpherePath (u₀ i) p.1.2 (inv_self i p).1.2))
      (by
        have hp := hne_u₀ i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2
        simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_zero _ _ _ hp.1,
          swarmW11PuncSpherePath_zero _ _ _ hp.2]; exact p.2.2)
      (by
        have hq := hne_u₀ i i (inv_self i p).1.1 (inv_self i p).1.2
          (by simp [(inv_self i p).2.1]) (inv_self i p).2.2
        simp only [ContinuousMap.comp_apply, swarmW11PuncSpherePath_one _ _ _ hq.1,
          swarmW11PuncSpherePath_one _ _ _ hq.2]; exact (inv_self i p).2.2)
    have hγ_sub : Set.range γ ⊆ Set.range (A.G i).framing := by
      refine (swarmW11TwoPathLoop_range_subset _ _ _ _).trans (Set.union_subset ?_ ?_)
      · rintro _ ⟨t, rfl⟩; exact (A.G i).range_core_subset ⟨_, rfl⟩
      · rintro _ ⟨t, rfl⟩; exact (A.G i).range_core_subset ⟨_, rfl⟩
    have hγ_sm : HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range γ) :=
      (hasControlDiameter_mono_radius
        (fun t => (swarmW02_cassonRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t))
        (A.G_small i)).mono hγ_sub
    have hγ_av : Disjoint (Set.range γ) (stage3WhitneyObstacle P A.F) := by
      rw [Set.disjoint_left]
      intro y hy
      rcases swarmW11TwoPathLoop_range_subset _ _ _ _ hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact hG_avoid_obs i _ (swarmW11PuncSpherePath_ne_pole _ _ _ t)
      · exact hG_avoid_obs i _ (swarmW11PuncSpherePath_ne_pole _ _ _ t)
    exact hfill_loop γ hγ_sm hγ_av
  choose fill_self hfill_self_bdry hfill_self_av hfill_self_sm using hfill_self_ex
  -- Step 6: Package all filling discs into ONE locally finite anchored family → closed `Z_fill`!
  let J_ne := Σ i : ι, Σ j : ι, Σ _h : PLift (i ≠ j),
    {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}
  let J_self := Σ i : ι,
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}
  let D_all : J_ne ⊕ J_self → C(ClosedD2, M) := fun idx =>
    match idx with
    | Sum.inl ⟨i, j, ⟨h⟩, p⟩ => fill_ne i j h p
    | Sum.inr ⟨i, p⟩ => fill_self i p
  let anchor : J_ne ⊕ J_self → ι := fun idx =>
    match idx with
    | Sum.inl ⟨i, _, _, _⟩ => i
    | Sum.inr ⟨i, _⟩ => i
  have hG_lf : LocallyFinite (fun i => Set.range (A.G i).framing) :=
    A.FG_lf.subset fun _ => Set.subset_union_right
  have hfin_fiber : ∀ i : ι, (anchor ⁻¹' {i}).Finite := by
    intro i
    have hNbr_fin : {j : ι | (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty}.Finite :=
      hG_lf.finite_nonempty_inter_compact (isCompact_range (A.G i).framing.continuous)
    have hL_fin : ({idx : J_ne | idx.1 = i} : Set J_ne).Finite := by
      have hsub : {idx : J_ne | idx.1 = i} ⊆
          ⋃ j ∈ {j : ι | (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty},
            ⋃ (h : PLift (i ≠ j)),
              (fun p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} =>
                (⟨i, j, h, p⟩ : J_ne)) '' Set.univ := by
        rintro ⟨i', j, ⟨h⟩, p⟩ hi'
        change i' = i at hi'; subst i'
        refine mem_iUnion₂.mpr ⟨j, ⟨(A.G i).core p.1.1,
          p.2 ▸ (A.G j).range_core_subset ⟨p.1.2, rfl⟩,
          (A.G i).range_core_subset ⟨p.1.1, rfl⟩⟩, mem_iUnion.mpr ⟨⟨h⟩, ⟨p, trivial, rfl⟩⟩⟩
      refine Set.Finite.subset ?_ hsub
      refine hNbr_fin.biUnion fun j _ => Set.finite_iUnion fun ⟨h⟩ => ?_
      have : Finite {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} :=
        (A.GG_ne_balanced i j h).1.to_subtype
      exact Set.toFinite _
    have hR_fin : ({idx : J_self | idx.1 = i} : Set J_self).Finite := by
      have hsub : {idx : J_self | idx.1 = i} ⊆
          (fun p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} =>
            (⟨i, p⟩ : J_self)) '' Set.univ := by
        rintro ⟨i', p⟩ hi'; change i' = i at hi'; subst i'; exact ⟨p, trivial, rfl⟩
      have : Finite {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} :=
        (A.GG_self_balanced i).1.to_subtype
      exact (Set.toFinite _).subset hsub
    refine ((hL_fin.image Sum.inl).union (hR_fin.image Sum.inr)).subset ?_
    rintro (a | b) h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨b, h, rfl⟩
  let zE : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have hmeet : ∀ idx : J_ne ⊕ J_self, (Set.range (D_all idx) ∩ Set.range (A.G (anchor idx)).framing).Nonempty := by
    rintro (⟨i, j, ⟨h⟩, p⟩ | ⟨i, p⟩)
    · refine ⟨fill_ne i j h p (boundaryS1ToD2 zE), ⟨_, rfl⟩, ?_⟩
      rw [hfill_ne_bdry i j h p zE]
      have hzE0 : (0 : ℝ) ≤ (zE : Euc 2) 1 := by simp [zE]
      simp only [swarmW11TwoPathLoop, ContinuousMap.coe_mk, hzE0, ↓reduceIte]
      exact (A.G i).range_core_subset ⟨_, rfl⟩
    · refine ⟨fill_self i p (boundaryS1ToD2 zE), ⟨_, rfl⟩, ?_⟩
      rw [hfill_self_bdry i p zE]
      have hzE0 : (0 : ℝ) ≤ (zE : Euc 2) 1 := by simp [zE]
      simp only [swarmW11TwoPathLoop, ContinuousMap.coe_mk, hzE0, ↓reduceIte]
      exact (A.G i).range_core_subset ⟨_, rfl⟩
  have hD_all_lf : LocallyFinite (fun idx => Set.range (D_all idx)) :=
    swarmW08_locallyFinite_fillingDiscs_of_anchors P.continuous_r P.proper_r
      hG_lf anchor hfin_fiber D_all hmeet fun idx => by
        rcases idx with ⟨i, j, ⟨h⟩, p⟩ | ⟨i, p⟩
        · exact hfill_ne_sm i j h p
        · exact hfill_self_sm i p
  let Z_fill : Set M := ⋃ idx : J_ne ⊕ J_self, Set.range (D_all idx)
  have hZ_cl : IsClosed Z_fill :=
    hD_all_lf.isClosed_iUnion fun idx => (isCompact_range (D_all idx).continuous).isClosed
  have hZ_disj : Disjoint Z_fill (stage3WhitneyObstacle P A.F) := by
    rw [Set.disjoint_iUnion_left]
    rintro (⟨i, j, ⟨h⟩, p⟩ | ⟨i, p⟩)
    · exact hfill_ne_av i j h p
    · exact hfill_self_av i p
  exact ⟨{
    x₀ := x₀
    u₀ := u₀
    diag_eq := hdiag
    ne_u₀_of_G_inter := hne_u₀
    inv_ne := inv_ne
    inv_ne_invol := hinv_ne_invol
    inv_ne_nofix := hinv_ne_nofix
    inv_ne_opp := hinv_ne_opp
    inv_self := inv_self
    inv_self_invol := hinv_self_invol
    inv_self_nofix := hinv_self_nofix
    inv_self_opp := hinv_self_opp
    fill_ne := fill_ne
    fill_ne_bdry := hfill_ne_bdry
    fill_ne_small := hfill_ne_sm
    fill_self := fill_self
    fill_self_bdry := hfill_self_bdry
    fill_self_small := hfill_self_sm
    Z_fill := Z_fill
    isClosed_Z_fill := hZ_cl
    disjoint_Z_fill_obs := hZ_disj
    fill_ne_sub_Z_fill := fun i j h p => Set.subset_iUnion (fun idx => Set.range (D_all idx)) (Sum.inl ⟨i, j, ⟨h⟩, p⟩)
    fill_self_sub_Z_fill := fun i p => Set.subset_iUnion (fun idx => Set.range (D_all idx)) (Sum.inr ⟨i, p⟩) }⟩

end PreCollarCanonicalFillings

/-! ## Section 2: Path-Connectedness of Box/Point-Deleted `OpenD2` & Pairwise-Disjoint Sub-Discs -/

section BoxDeletedOpenD2AndSubdiscs

/-- Axis-aligned closed rectangle `[a, b] × [c, d]` in `Euc 2`. -/
def swarmW11Rect (a b c d : ℝ) : Set (Euc 2) :=
  {x : Euc 2 | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d}

lemma swarmW11Rect_isClosed (a b c d : ℝ) : IsClosed (swarmW11Rect a b c d) := by
  have h0 : Continuous (fun x : Euc 2 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : Euc 2 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

lemma swarmW11Rect_isCompact (a b c d : ℝ) : IsCompact (swarmW11Rect a b c d) := by
  let R : ℝ := max (max |a| |b|) (max |c| |d|) + 1
  refine (isCompact_closedBall (0 : Euc 2) (2 * R)).of_isClosed_subset (swarmW11Rect_isClosed a b c d) ?_
  intro x ⟨ha, hb, hc, hd⟩
  have h0 : |x 0| ≤ R := by
    rw [abs_le]
    have hR1 : |a| ≤ R - 1 := by simp only [R, add_sub_cancel_right]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hR2 : |b| ≤ R - 1 := by simp only [R, add_sub_cancel_right]; exact (le_max_right _ _).trans (le_max_left _ _)
    constructor <;> linarith [(abs_le.mp hR1).1, (abs_le.mp hR2).2, abs_nonneg a, abs_nonneg b]
  have h1 : |x 1| ≤ R := by
    rw [abs_le]
    have hR1 : |c| ≤ R - 1 := by simp only [R, add_sub_cancel_right]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hR2 : |d| ≤ R - 1 := by simp only [R, add_sub_cancel_right]; exact (le_max_right _ _).trans (le_max_right _ _)
    constructor <;> linarith [(abs_le.mp hR1).1, (abs_le.mp hR2).2, abs_nonneg c, abs_nonneg d]
  have hR0 : 0 ≤ R := by
    have : 0 ≤ max (max |a| |b|) (max |c| |d|) := le_trans (abs_nonneg a) ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  nlinarith [norm_nonneg x]

lemma swarmW11Rect_singleton (z : Euc 2) : swarmW11Rect (z 0) (z 0) (z 1) (z 1) = {z} := by
  ext x; simp only [swarmW11Rect, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; ext i; fin_cases i <;> dsimp <;> linarith
  · rintro rfl; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- **Deleting a compact axis-aligned rectangle from an open path-connected `U ⊆ Euc 2` preserves
path-connectedness** (handles points `a = b, c = d`, horizontal segments `c = d`, and closed boxes
in a single unified 50-line proof!). -/
theorem swarmW11_isPathConnected_sdiff_rect {U : Set (Euc 2)}
    (hU_open : IsOpen U) (hU_pc : IsPathConnected U)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsub : swarmW11Rect a b c d ⊆ U) :
    IsOpen (U \ swarmW11Rect a b c d) ∧ IsPathConnected (U \ swarmW11Rect a b c d) := by
  have hR_cl : IsClosed (swarmW11Rect a b c d) := swarmW11Rect_isClosed a b c d
  have hR_cpt : IsCompact (swarmW11Rect a b c d) := swarmW11Rect_isCompact a b c d
  refine ⟨hU_open.sdiff hR_cl, ?_⟩
  obtain ⟨δ, hδ0, hδsub⟩ := hR_cpt.exists_thickening_subset_open hU_open hsub
  have hRect_sub_thick : ∀ η : ℝ, 0 < η → η < δ / 2 →
      swarmW11Rect (a - η) (b + η) (c - η) (d + η) ⊆ U := by
    intro η hη0 hηδ x ⟨hx0l, hx0r, hx1l, hx1r⟩
    let q : Euc 2 := WithLp.toLp 2 ![max a (min b (x 0)), max c (min d (x 1))]
    have hqR : q ∈ swarmW11Rect a b c d := by
      refine ⟨le_max_left _ _, max_le hab (min_le_left _ _), le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    have hdx0 : |x 0 - q 0| ≤ η := by
      change |x 0 - max a (min b (x 0))| ≤ η
      rcases le_total (x 0) a with h1 | h1
      · rw [min_eq_right (h1.trans hab), max_eq_left h1, abs_le]; constructor <;> linarith
      · rcases le_total (x 0) b with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; linarith
        · rw [min_eq_left h2, max_eq_right hab, abs_le]; constructor <;> linarith
    have hdx1 : |x 1 - q 1| ≤ η := by
      change |x 1 - max c (min d (x 1))| ≤ η
      rcases le_total (x 1) c with h1 | h1
      · rw [min_eq_right (h1.trans hcd), max_eq_left h1, abs_le]; constructor <;> linarith
      · rcases le_total (x 1) d with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; linarith
        · rw [min_eq_left h2, max_eq_right hcd, abs_le]; constructor <;> linarith
    refine hδsub (Metric.mem_thickening_iff.mpr ⟨q, hqR, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖x - q‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (x 0 - q 0), sq_abs (x 1 - q 1), abs_nonneg (x 0 - q 0), abs_nonneg (x 1 - q 1)]
    nlinarith [norm_nonneg (x - q)]
  -- Nonemptiness: `(b + δ / 4, d + δ / 4) ∈ U \ R`.
  let basePt : Euc 2 := WithLp.toLp 2 ![b + δ / 4, d + δ / 4]
  have hbase : basePt ∈ U \ swarmW11Rect a b c d := by
    refine ⟨hRect_sub_thick (δ / 4) (by linarith) (by linarith)
      ⟨by change a - δ / 4 ≤ b + δ / 4; linarith, by change b + δ / 4 ≤ b + δ / 4; linarith,
       by change c - δ / 4 ≤ d + δ / 4; linarith, by change d + δ / 4 ≤ d + δ / 4; linarith⟩, ?_⟩
    intro hmem; have := hmem.2.1; change b + δ / 4 ≤ b at this; linarith
  refine ⟨basePt, hbase, fun p hp => ?_⟩
  -- For any `p ∈ U \ R`, join `basePt` to `p` in `U \ R`.
  have hjoin_any : ∀ x ∈ U \ swarmW11Rect a b c d, ∀ y ∈ U \ swarmW11Rect a b c d,
      JoinedIn (U \ swarmW11Rect a b c d) x y := by
    intro x hx y hy
    obtain ⟨η₁, hη₁0, hη₁x⟩ := Metric.isOpen_iff.mp hR_cl.isOpen_compl x hx.2
    obtain ⟨η₂, hη₂0, hη₂y⟩ := Metric.isOpen_iff.mp hR_cl.isOpen_compl y hy.2
    let η : ℝ := min (δ / 4) (min (η₁ / 4) (η₂ / 4))
    have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hηδ : η < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
    let Rη := swarmW11Rect (a - η) (b + η) (c - η) (d + η)
    have hRη_sub : Rη ⊆ U := hRect_sub_thick η hη0 hηδ
    have hR_sub_Rη : swarmW11Rect a b c d ⊆ Rη := fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    have hnot_in_Rη : ∀ w : Euc 2, (∀ q ∈ swarmW11Rect a b c d, 2 * η < dist w q) → w ∉ Rη := by
      intro w hw ⟨hw0l, hw0r, hw1l, hw1r⟩
      let q : Euc 2 := WithLp.toLp 2 ![max a (min b (w 0)), max c (min d (w 1))]
      have hqR : q ∈ swarmW11Rect a b c d :=
        ⟨le_max_left _ _, max_le hab (min_le_left _ _), le_max_left _ _, max_le hcd (min_le_left _ _)⟩
      have hdx0 : |w 0 - q 0| ≤ η := by
        change |w 0 - max a (min b (w 0))| ≤ η
        rcases le_total (w 0) a with h1 | h1
        · rw [min_eq_right (h1.trans hab), max_eq_left h1, abs_le]; constructor <;> linarith
        · rcases le_total (w 0) b with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; linarith
          · rw [min_eq_left h2, max_eq_right hab, abs_le]; constructor <;> linarith
      have hdx1 : |w 1 - q 1| ≤ η := by
        change |w 1 - max c (min d (w 1))| ≤ η
        rcases le_total (w 1) c with h1 | h1
        · rw [min_eq_right (h1.trans hcd), max_eq_left h1, abs_le]; constructor <;> linarith
        · rcases le_total (w 1) d with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; linarith
          · rw [min_eq_left h2, max_eq_right hcd, abs_le]; constructor <;> linarith
      have hdist := hw q hqR
      rw [dist_eq_norm] at hdist
      have hsq : ‖w - q‖ ^ 2 ≤ 2 * η ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs (w 0 - q 0), sq_abs (w 1 - q 1), abs_nonneg (w 0 - q 0), abs_nonneg (w 1 - q 1)]
      nlinarith [norm_nonneg (w - q)]
    have hx_not_Rη : x ∉ Rη := hnot_in_Rη x fun q hq => by
      have hge : η₁ ≤ dist q x := not_lt.mp fun hlt => hη₁x (Metric.mem_ball.mpr hlt) hq
      rw [dist_comm] at hge
      have : η ≤ η₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hy_not_Rη : y ∉ Rη := hnot_in_Rη y fun q hq => by
      have hge : η₂ ≤ dist q y := not_lt.mp fun hlt => hη₂y (Metric.mem_ball.mpr hlt) hq
      rw [dist_comm] at hge
      have : η ≤ η₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    -- Boundary `Bdry` of `Rη` is a path-connected subset of `U \ R`.
    let E_bot := swarmW11Rect (a - η) (b + η) (c - η) (c - η)
    let E_top := swarmW11Rect (a - η) (b + η) (d + η) (d + η)
    let E_left := swarmW11Rect (a - η) (a - η) (c - η) (d + η)
    let E_right := swarmW11Rect (b + η) (b + η) (c - η) (d + η)
    let Bdry := (E_bot ∪ E_left) ∪ (E_top ∪ E_right)
    have hRect_convex : ∀ a' b' c' d' : ℝ, Convex ℝ (swarmW11Rect a' b' c' d') := by
      intro a' b' c' d' u hu v hv s t hs ht hst
      rcases hu with ⟨hu1, hu2, hu3, hu4⟩
      rcases hv with ⟨hv1, hv2, hv3, hv4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change a' ≤ s * u 0 + t * v 0
        calc a' = s * a' + t * a' := by linear_combination -a' * hst
          _ ≤ s * u 0 + t * v 0 := add_le_add (mul_le_mul_of_nonneg_left hu1 hs) (mul_le_mul_of_nonneg_left hv1 ht)
      · change s * u 0 + t * v 0 ≤ b'
        calc s * u 0 + t * v 0 ≤ s * b' + t * b' := add_le_add (mul_le_mul_of_nonneg_left hu2 hs) (mul_le_mul_of_nonneg_left hv2 ht)
          _ = b' := by linear_combination b' * hst
      · change c' ≤ s * u 1 + t * v 1
        calc c' = s * c' + t * c' := by linear_combination -c' * hst
          _ ≤ s * u 1 + t * v 1 := add_le_add (mul_le_mul_of_nonneg_left hu3 hs) (mul_le_mul_of_nonneg_left hv3 ht)
      · change s * u 1 + t * v 1 ≤ d'
        calc s * u 1 + t * v 1 ≤ s * d' + t * d' := add_le_add (mul_le_mul_of_nonneg_left hu4 hs) (mul_le_mul_of_nonneg_left hv4 ht)
          _ = d' := by linear_combination d' * hst
    have hpc_union : ∀ {A B : Set (Euc 2)}, IsPathConnected A → IsPathConnected B →
        (A ∩ B).Nonempty → IsPathConnected (A ∪ B) := by
      intro A B hA hB ⟨w, hwA, hwB⟩
      refine ⟨w, Or.inl hwA, fun z hz => ?_⟩
      rcases hz with hzA | hzB
      · exact (hA.joinedIn w hwA z hzA).mono Set.subset_union_left
      · exact (hB.joinedIn w hwB z hzB).mono Set.subset_union_right
    let pBL : Euc 2 := WithLp.toLp 2 ![a - η, c - η]
    let pTL : Euc 2 := WithLp.toLp 2 ![a - η, d + η]
    let pBR : Euc 2 := WithLp.toLp 2 ![b + η, c - η]
    let pTR : Euc 2 := WithLp.toLp 2 ![b + η, d + η]
    have hpBL_bot : pBL ∈ E_bot := ⟨by simp [pBL], by simp [pBL]; linarith, by simp [pBL], by simp [pBL]⟩
    have hpTL_top : pTL ∈ E_top := ⟨by simp [pTL], by simp [pTL]; linarith, by simp [pTL], by simp [pTL]⟩
    have hpBL_left : pBL ∈ E_left := ⟨by simp [pBL], by simp [pBL], by simp [pBL], by simp [pBL]; linarith⟩
    have hpTL_left : pTL ∈ E_left := ⟨by simp [pTL], by simp [pTL], by simp [pTL]; linarith, by simp [pTL]⟩
    have hpTR_top : pTR ∈ E_top := ⟨by simp [pTR]; linarith, by simp [pTR], by simp [pTR], by simp [pTR]⟩
    have hpTR_right : pTR ∈ E_right := ⟨by simp [pTR], by simp [pTR], by simp [pTR]; linarith, by simp [pTR]⟩
    have hpc_bot : IsPathConnected E_bot := (hRect_convex _ _ _ _).isPathConnected ⟨pBL, hpBL_bot⟩
    have hpc_top : IsPathConnected E_top := (hRect_convex _ _ _ _).isPathConnected ⟨pTL, hpTL_top⟩
    have hpc_left : IsPathConnected E_left := (hRect_convex _ _ _ _).isPathConnected ⟨pBL, hpBL_left⟩
    have hpc_right : IsPathConnected E_right := (hRect_convex _ _ _ _).isPathConnected ⟨pTR, hpTR_right⟩
    have hpc_Bdry : IsPathConnected Bdry :=
      hpc_union
        (hpc_union hpc_bot hpc_left ⟨pBL, hpBL_bot, hpBL_left⟩)
        (hpc_union hpc_top hpc_right ⟨pTR, hpTR_top, hpTR_right⟩)
        ⟨pTL, Or.inr hpTL_left, Or.inl hpTL_top⟩
    have hBdry_sub : Bdry ⊆ U \ swarmW11Rect a b c d := by
      rintro z ((hz | hz) | (hz | hz))
      · exact ⟨hRη_sub ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩, fun h => by linarith [hz.2.2.2, h.2.2.1]⟩
      · exact ⟨hRη_sub ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩, fun h => by linarith [hz.2.1, h.1]⟩
      · exact ⟨hRη_sub ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩, fun h => by linarith [hz.2.2.1, h.2.2.2]⟩
      · exact ⟨hRη_sub ⟨by linarith [hz.1], hz.2.1, hz.2.2.1, hz.2.2.2⟩, fun h => by linarith [hz.1, h.2.1]⟩
    -- Take any path `γ` in `U` from `x` to `y`.
    obtain ⟨γ, hγU⟩ := hU_pc.joinedIn x hx.1 y hy.1
    by_cases hhit : ∃ t : unitInterval, γ t ∈ Rη
    · let S : Set ℝ := Subtype.val '' {t : unitInterval | γ t ∈ Rη}
      have hS_ne : S.Nonempty := by obtain ⟨t, ht⟩ := hhit; exact ⟨t.1, t, ht, rfl⟩
      have hS_cpt : IsCompact S :=
        ((swarmW11Rect_isClosed _ _ _ _).preimage γ.continuous).isCompact.image continuous_subtype_val
      have hS_cl : IsClosed S := hS_cpt.isClosed
      let t₁ : ℝ := sInf S
      let t₂ : ℝ := sSup S
      have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem hS_ne hS_cpt.bddBelow
      have ht₂_mem : t₂ ∈ S := hS_cl.csSup_mem hS_ne hS_cpt.bddAbove
      obtain ⟨u₁, hu₁R, hu₁eq⟩ := ht₁_mem
      obtain ⟨u₂, hu₂R, hu₂eq⟩ := ht₂_mem
      have hu₁_pos : 0 < u₁.1 := lt_of_le_of_ne u₁.2.1 fun h0 => by
        have hzero : u₁ = 0 := Subtype.ext h0.symm
        change γ u₁ ∈ Rη at hu₁R
        rw [hzero, γ.source] at hu₁R; exact hx_not_Rη hu₁R
      have hu₂_lt1 : u₂.1 < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
        have hone : u₂ = 1 := Subtype.ext h1
        change γ u₂ ∈ Rη at hu₂R
        rw [hone, γ.target] at hu₂R; exact hy_not_Rη hu₂R
      -- `γ u₁` and `γ u₂` lie on `Bdry`:
      have hbdry_of_not_int : ∀ w ∈ Rη,
          ¬ (a - η < w 0 ∧ w 0 < b + η ∧ c - η < w 1 ∧ w 1 < d + η) → w ∈ Bdry := by
        intro w hw hnot
        rcases eq_or_lt_of_le hw.1 with h0l | h0l
        · exact Or.inl (Or.inr ⟨h0l.le, h0l.symm.le, hw.2.2.1, hw.2.2.2⟩)
        · rcases eq_or_lt_of_le hw.2.1 with h0r | h0r
          · exact Or.inr (Or.inr ⟨h0r.symm.le, h0r.le, hw.2.2.1, hw.2.2.2⟩)
          · rcases eq_or_lt_of_le hw.2.2.1 with h1l | h1l
            · exact Or.inl (Or.inl ⟨hw.1, hw.2.1, h1l.le, h1l.symm.le⟩)
            · rcases eq_or_lt_of_le hw.2.2.2 with h1r | h1r
              · exact Or.inr (Or.inl ⟨hw.1, hw.2.1, h1r.symm.le, h1r.le⟩)
              · exact False.elim (hnot ⟨h0l, h0r, h1l, h1r⟩)
      have hInt_open : IsOpen {w : Euc 2 | a - η < w 0 ∧ w 0 < b + η ∧ c - η < w 1 ∧ w 1 < d + η} := by
        have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        exact (isOpen_lt continuous_const h0).inter
          ((isOpen_lt h0 continuous_const).inter
            ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
      have hγu₁_Bdry : γ u₁ ∈ Bdry := hbdry_of_not_int (γ u₁) hu₁R fun hint => by
        obtain ⟨εu, hεu0, hεu⟩ := Metric.isOpen_iff.mp (hInt_open.preimage γ.continuous) u₁ hint
        let s_val : ℝ := max 0 (u₁.1 - εu / 2)
        have hs_mem : s_val ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [u₁.2.2])⟩
        have hs_lt : s_val < u₁.1 := max_lt hu₁_pos (by linarith)
        have hs_dist : dist (⟨s_val, hs_mem⟩ : unitInterval) u₁ < εu := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
          have : u₁.1 - εu / 2 ≤ s_val := le_max_right _ _
          linarith
        have hs_Rη : γ ⟨s_val, hs_mem⟩ ∈ Rη := by
          have hi := hεu hs_dist
          exact ⟨hi.1.le, hi.2.1.le, hi.2.2.1.le, hi.2.2.2.le⟩
        have hle : t₁ ≤ s_val := csInf_le hS_cpt.bddBelow ⟨⟨s_val, hs_mem⟩, hs_Rη, rfl⟩
        linarith [hu₁eq]
      have hγu₂_Bdry : γ u₂ ∈ Bdry := hbdry_of_not_int (γ u₂) hu₂R fun hint => by
        obtain ⟨εu, hεu0, hεu⟩ := Metric.isOpen_iff.mp (hInt_open.preimage γ.continuous) u₂ hint
        let s_val : ℝ := min 1 (u₂.1 + εu / 2)
        have hs_mem : s_val ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [u₂.2.1]), min_le_left _ _⟩
        have hs_gt : u₂.1 < s_val := lt_min hu₂_lt1 (by linarith)
        have hs_dist : dist (⟨s_val, hs_mem⟩ : unitInterval) u₂ < εu := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
          have : s_val ≤ u₂.1 + εu / 2 := min_le_right _ _
          linarith
        have hs_Rη : γ ⟨s_val, hs_mem⟩ ∈ Rη := by
          have hi := hεu hs_dist
          exact ⟨hi.1.le, hi.2.1.le, hi.2.2.1.le, hi.2.2.2.le⟩
        have hge : s_val ≤ t₂ := le_csSup hS_cpt.bddAbove ⟨⟨s_val, hs_mem⟩, hs_Rη, rfl⟩
        linarith [hu₂eq]
      -- Prefix path `x → γ u₁` in `U \ R`, middle path `γ u₁ → γ u₂` in `Bdry`, suffix `γ u₂ → y` in `U \ R`!
      let γ₁ : Path x (γ u₁) :=
        { toFun := fun s => γ ⟨s.1 * u₁.1, mul_nonneg s.2.1 u₁.2.1, by nlinarith [s.2.1, s.2.2, u₁.2.1, u₁.2.2]⟩
          continuous_toFun := γ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp
          target' := by simp }
      have hγ₁_in : ∀ s : unitInterval, γ₁ s ∈ U \ swarmW11Rect a b c d := fun s => by
        by_cases hs1 : s.1 = 1
        · have heq : γ₁ s = γ u₁ := by
            change γ ⟨s.1 * u₁.1, _⟩ = γ u₁; congr 1; apply Subtype.ext; simp [hs1]
          rw [heq]; exact hBdry_sub hγu₁_Bdry
        · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs1
          refine ⟨hγU _, fun hR => ?_⟩
          have hmem : s.1 * u₁.1 ∈ S := ⟨⟨s.1 * u₁.1, mul_nonneg s.2.1 u₁.2.1,
            by nlinarith [s.2.1, s.2.2, u₁.2.1, u₁.2.2]⟩, hR_sub_Rη hR, rfl⟩
          have hle : t₁ ≤ s.1 * u₁.1 := csInf_le hS_cpt.bddBelow hmem
          nlinarith [hu₁eq, hu₁_pos]
      let γ₂ : Path (γ u₂) y :=
        { toFun := fun s => γ ⟨u₂.1 + s.1 * (1 - u₂.1),
            by nlinarith [u₂.2.1, u₂.2.2, s.2.1], by nlinarith [u₂.2.1, u₂.2.2, s.2.2]⟩
          continuous_toFun := γ.continuous.comp
            ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)
          source' := by simp
          target' := by
            change γ ⟨u₂.1 + 1 * (1 - u₂.1), _⟩ = y
            have : (⟨u₂.1 + 1 * (1 - u₂.1), by nlinarith [u₂.2.1, u₂.2.2], by nlinarith [u₂.2.1, u₂.2.2]⟩ :
              unitInterval) = 1 := Subtype.ext (by simp)
            rw [this, γ.target] }
      have hγ₂_in : ∀ s : unitInterval, γ₂ s ∈ U \ swarmW11Rect a b c d := fun s => by
        by_cases hs0 : s.1 = 0
        · have heq : γ₂ s = γ u₂ := by
            change γ ⟨u₂.1 + s.1 * (1 - u₂.1), _⟩ = γ u₂; congr 1; apply Subtype.ext; simp [hs0]
          rw [heq]; exact hBdry_sub hγu₂_Bdry
        · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
          refine ⟨hγU _, fun hR => ?_⟩
          have hmem : u₂.1 + s.1 * (1 - u₂.1) ∈ S :=
            ⟨⟨u₂.1 + s.1 * (1 - u₂.1), by nlinarith [u₂.2.1, u₂.2.2, s.2.1],
              by nlinarith [u₂.2.1, u₂.2.2, s.2.2]⟩, hR_sub_Rη hR, rfl⟩
          have hge : u₂.1 + s.1 * (1 - u₂.1) ≤ t₂ := le_csSup hS_cpt.bddAbove hmem
          nlinarith [hu₂eq, hu₂_lt1]
      have hmid : JoinedIn (U \ swarmW11Rect a b c d) (γ u₁) (γ u₂) :=
        (hpc_Bdry.joinedIn (γ u₁) hγu₁_Bdry (γ u₂) hγu₂_Bdry).mono hBdry_sub
      exact (JoinedIn.trans ⟨γ₁, hγ₁_in⟩ hmid).trans ⟨γ₂, hγ₂_in⟩
    · push Not at hhit
      exact ⟨γ, fun t => ⟨hγU t, fun hR => hhit t (hR_sub_Rη hR)⟩⟩
  exact hjoin_any basePt hbase p hp

/-- Finite-list induction: removing finitely many compact axis-aligned rectangles contained in `U`
(pairwise-disjoint) from an open path-connected `U ⊆ Euc 2` leaves an open path-connected set! -/
theorem swarmW11_isPathConnected_sdiff_list_rects {U : Set (Euc 2)}
    (hU_open : IsOpen U) (hU_pc : IsPathConnected U) :
    ∀ (L : List (ℝ × ℝ × ℝ × ℝ)),
      (∀ r ∈ L, r.1 ≤ r.2.1 ∧ r.2.2.1 ≤ r.2.2.2 ∧ swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2 ⊆ U) →
      L.Pairwise (fun r₁ r₂ =>
        Disjoint (swarmW11Rect r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2) (swarmW11Rect r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2)) →
      IsOpen (U \ ⋃ r ∈ L, swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2) ∧
      IsPathConnected (U \ ⋃ r ∈ L, swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    simpa using And.intro hU_open hU_pc
  | cons r tl ih =>
    intro hmem hpw
    rw [List.pairwise_cons] at hpw
    have htl := ih (fun s hs => hmem s (List.mem_cons_of_mem r hs)) hpw.2
    have hr := hmem r (List.mem_cons_self ..)
    have hr_sub : swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2 ⊆
        U \ ⋃ s ∈ tl, swarmW11Rect s.1 s.2.1 s.2.2.1 s.2.2.2 := by
      intro x hx
      refine ⟨hr.2.2 hx, ?_⟩
      intro hu
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hu
      exact Set.disjoint_left.mp (hpw.1 s hs) hx hxs
    have hstep := swarmW11_isPathConnected_sdiff_rect htl.1 htl.2 hr.1 hr.2.1 hr_sub
    have heq : (U \ ⋃ s ∈ tl, swarmW11Rect s.1 s.2.1 s.2.2.1 s.2.2.2) \
        swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2 =
        U \ ⋃ s ∈ r :: tl, swarmW11Rect s.1 s.2.1 s.2.2.1 s.2.2.2 := by
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, List.mem_cons, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨⟨hU, htl'⟩, hr'⟩
        exact ⟨hU, fun s hs => hs.elim (fun h => h ▸ hr') (htl' s)⟩
      · rintro ⟨hU, hall⟩
        exact ⟨⟨hU, fun s hs => hall s (Or.inr hs)⟩, hall r (Or.inl rfl)⟩
    rwa [heq] at hstep

/-- **Single-Ball `SmoothEucDiffeo 2` Slide**:
Given `closedBall c R ⊆ U` (`R > 0`) and `a, b ∈ Metric.ball c (R / 2)`, builds a `SmoothEucDiffeo 2`
fixing `(Metric.ball c R)ᶜ` pointwise and sending `a ↦ b` (direct conjugation of
`exists_2d_disc_moving_diffeo`). -/
theorem swarmW11_exists_ball_slide_diffeo {c a b : Euc 2} {R : ℝ} (hR : 0 < R)
    (ha : a ∈ Metric.ball c (R / 2)) (hb : b ∈ Metric.ball c (R / 2)) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ z : Euc 2, z ∉ Metric.ball c R → φ.toEquiv z = z) ∧
      φ.toEquiv a = b := by
  let u₀ : Euc 2 := R⁻¹ • (b - c)
  let v₀ : Euc 2 := R⁻¹ • (a - c)
  have hu₀ : ‖u₀‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR]
    have := Metric.mem_ball.mp hb; rw [dist_eq_norm] at this; linarith
  have hv₀ : ‖v₀‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR]
    have := Metric.mem_ball.mp ha; rw [dist_eq_norm] at this; linarith
  obtain ⟨ψ, hψ_fix, hψ_mv⟩ := exists_2d_disc_moving_diffeo (m := 1) (η := 1 / 4)
    (by norm_num) (by norm_num)
    (fun _ => u₀) (fun _ => v₀) (fun _ => 1 / 8) (fun _ => 1 / 8)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by linarith) (fun _ => by linarith)
    (fun j₁ j₂ h => absurd (Subsingleton.elim j₁ j₂) h)
    (fun j₁ j₂ h => absurd (Subsingleton.elim j₁ j₂) h)
  let A : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun z => R⁻¹ • (z - c)
          invFun := fun w => c + R • w
          left_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
          right_inv := fun w => by dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul] }
      contDiff_toFun := (contDiff_id.sub contDiff_const).const_smul R⁻¹
      contDiff_invFun := contDiff_const.add (contDiff_id.const_smul R) }
  let φ : SmoothEucDiffeo 2 := (A.trans ψ).trans A.symm
  refine ⟨φ, fun z hz => ?_, ?_⟩
  · have hge : R ≤ ‖z - c‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz; exact hz
    have hA_ge : 1 - (1 / 4 : ℝ) / 4 ≤ ‖A.toEquiv z‖ := by
      change 1 - (1 / 4 : ℝ) / 4 ≤ ‖R⁻¹ • (z - c)‖
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
      have h1 : 1 ≤ R⁻¹ * ‖z - c‖ := by
        rw [← inv_mul_cancel₀ hR.ne']
        exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hR.le)
      linarith
    change A.toEquiv.symm (ψ.toEquiv (A.toEquiv z)) = z
    rw [hψ_fix (A.toEquiv z) hA_ge, A.toEquiv.symm_apply_apply]
  · change c + R • ψ.toEquiv v₀ = b
    have hmv := hψ_mv 0 0 (by simp)
    simp only [smul_zero, add_zero] at hmv
    rw [hmv]
    change c + R • (R⁻¹ • (b - c)) = b
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- **Open Path-Connected Point-Moving `SmoothEucDiffeo 2`**:
For ANY open path-connected `U ⊆ Euc 2` and `a, b ∈ U`, constructs a `SmoothEucDiffeo 2` fixing
`Uᶜ` pointwise (hence mapping `U` onto `U`) and sending `a ↦ b`! -/
theorem swarmW11_exists_open_move_diffeo {U : Set (Euc 2)}
    (hU_open : IsOpen U) (hU_pc : IsPathConnected U) {a b : Euc 2} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ z : Euc 2, z ∉ U → φ.toEquiv z = z) ∧
      φ.toEquiv a = b := by
  classical
  -- Connectedness/clopenness of the orbit `{y ∈ U | ∃ φ fixing Uᶜ, φ a = y}` inside `U`!
  let Orb : Set (Euc 2) := {y : Euc 2 | y ∈ U ∧ ∃ φ : SmoothEucDiffeo 2,
    (∀ z : Euc 2, z ∉ U → φ.toEquiv z = z) ∧ φ.toEquiv a = y}
  have hOrb_open : IsOpen Orb := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, φ, hφ_fix, hφa⟩
    obtain ⟨R, hR0, hRsub⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨R / 2, half_pos hR0, fun w hw => ⟨hRsub (Metric.ball_subset_ball (by linarith) hw), ?_⟩⟩
    obtain ⟨ψ, hψ_fix, hψ_mv⟩ := swarmW11_exists_ball_slide_diffeo hR0
      (Metric.mem_ball_self (half_pos hR0)) hw
    refine ⟨φ.trans ψ, fun z hz => ?_, ?_⟩
    · change ψ.toEquiv (φ.toEquiv z) = z
      rw [hφ_fix z hz, hψ_fix z (fun hball => hz (hRsub hball))]
    · change ψ.toEquiv (φ.toEquiv a) = w; rw [hφa, hψ_mv]
  have hCompl_open : IsOpen (U \ Orb) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyNot⟩
    obtain ⟨R, hR0, hRsub⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨R / 2, half_pos hR0, fun w hw => ⟨hRsub (Metric.ball_subset_ball (by linarith) hw), fun hwOrb => ?_⟩⟩
    obtain ⟨_, φ, hφ_fix, hφa⟩ := hwOrb
    obtain ⟨ψ, hψ_fix, hψ_mv⟩ := swarmW11_exists_ball_slide_diffeo hR0 hw
      (Metric.mem_ball_self (half_pos hR0))
    refine hyNot ⟨hyU, φ.trans ψ, fun z hz => ?_, ?_⟩
    · change ψ.toEquiv (φ.toEquiv z) = z
      rw [hφ_fix z hz, hψ_fix z (fun hball => hz (hRsub hball))]
    · change ψ.toEquiv (φ.toEquiv a) = y; rw [hφa, hψ_mv]
  have ha_mem : a ∈ Orb := ⟨ha, SmoothEucDiffeo.refl 2, fun _ _ => rfl, rfl⟩
  have hU_conn : IsConnected U := hU_pc.isConnected
  have hb_mem : b ∈ Orb := by
    by_contra hbNot
    have hcov : U ⊆ Orb ∪ (U \ Orb) := fun z hz => by
      by_cases h : z ∈ Orb; exact Or.inl h; exact Or.inr ⟨hz, h⟩
    have hne1 : (U ∩ Orb).Nonempty := ⟨a, ha, ha_mem⟩
    have hne2 : (U ∩ (U \ Orb)).Nonempty := ⟨b, hb, hb, hbNot⟩
    obtain ⟨z, _, hz1, _, hz2⟩ := hU_conn.2 Orb (U \ Orb) hOrb_open hCompl_open hcov hne1 hne2
    exact hz2 hz1
  exact hb_mem.2

private lemma swarmW11_finset_fold_min_spec {α : Type*} [DecidableEq α]
    (s : Finset α) (c : ℝ) (f : α → ℝ) (hc : 0 < c) (hf : ∀ x ∈ s, 0 < f x) :
    0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ x ∈ s, s.fold min c f ≤ f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨hc, le_rfl, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
  | insert a s ha ih =>
    have ⟨hpos, hlec, hlem⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.fold_insert ha]
    refine ⟨lt_min (hf a (Finset.mem_insert_self a s)) hpos, (min_le_right _ _).trans hlec, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hlem x hxs)

set_option maxHeartbeats 600000 in
/-- **Pairwise-Disjoint Globally Embedded Framed Sub-Discs inside an Open Path-Connected `V ⊆ OpenD2`**:
Given `F : CInfFramedDisc b_F` (`hF_bij`), an open path-connected `V ⊆ OpenD2` with `Set.InjOn F.core V`,
and `m` pairs `(x_start r, x_end r)` in `V` such that ALL `2m` points are pairwise distinct, constructs
`m` **pairwise-disjoint** globally embedded framed sub-discs `F_sub r : CInfFramedDisc (b_sub r)` with:
- `Set.range (F_sub r).core ⊆ F.core '' V`,
- `Set.range (F_sub r).framing ⊆ F.framing '' handleInterior`,
- `(F_sub r).core 0 = F.core (x_start r)` and `(F_sub r).core (u_end r) = F.core (x_end r)`
  for `u_end r ∈ OpenD2`, `u_end r ≠ 0`,
- `Function.Injective (F_sub r).framing`,
- `Pairwise (fun r s => Disjoint (Set.range (F_sub r).framing) (Set.range (F_sub s).framing))`,
- full `bij_fderiv`! -/
theorem swarmW11_exists_multi_disjoint_subdiscs_in_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_F : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    {V : Set (Euc 2)} (hV_open : IsOpen V) (hV_pc : IsPathConnected V) (hV_sub : V ⊆ OpenD2)
    (hF_injV : Set.InjOn (fun u : Euc 2 => F.extMap (euc2ProdToEuc4 (u, 0))) V)
    (m : ℕ) (x_start x_end : Fin m → Euc 2)
    (hxs : ∀ r, x_start r ∈ V) (hxe : ∀ r, x_end r ∈ V)
    (hxs_inj : Function.Injective x_start) (hxe_inj : Function.Injective x_end)
    (hx_disj : ∀ r s, x_start r ≠ x_end s) :
    ∃ (b_sub : Fin m → FramedDiskBoundary M K)
      (F_sub : ∀ r : Fin m, CInfFramedDisc (b_sub r))
      (u_end : Fin m → ClosedD2),
      (∀ r, (u_end r : Euc 2) ∈ OpenD2 ∧ (u_end r : Euc 2) ≠ 0) ∧
      (∀ r, (F_sub r).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        F.core ⟨x_start r, Metric.ball_subset_closedBall (hV_sub (hxs r))⟩) ∧
      (∀ r, (F_sub r).core (u_end r) =
        F.core ⟨x_end r, Metric.ball_subset_closedBall (hV_sub (hxe r))⟩) ∧
      (∀ r, Set.range (F_sub r).core ⊆
        (fun u : Euc 2 => F.extMap (euc2ProdToEuc4 (u, 0))) '' V) ∧
      (∀ r, Set.range (F_sub r).framing ⊆ F.framing '' handleInterior) ∧
      (∀ r, Function.Injective (F_sub r).framing) ∧
      Pairwise (fun r s => Disjoint (Set.range (F_sub r).framing) (Set.range (F_sub s).framing)) ∧
      (∀ r (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((F_sub r).extMap (handleToEuc4 p)) ∘ (F_sub r).extMap) (handleToEuc4 p))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Choose tiny pairwise-disjoint closed squares `Sq r = [x₀ - ρ, x₀ + ρ] × [x₁ - ρ, x₁ + ρ] ⊆ V`
  -- around `x_start r`, avoiding all other `x_start s` and all `x_end s`.
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧
      (∀ r : Fin m, swarmW11Rect (x_start r 0 - ρ) (x_start r 0 + ρ) (x_start r 1 - ρ) (x_start r 1 + ρ) ⊆ V) ∧
      (∀ r s : Fin m, r ≠ s →
        Disjoint (swarmW11Rect (x_start r 0 - ρ) (x_start r 0 + ρ) (x_start r 1 - ρ) (x_start r 1 + ρ))
          (swarmW11Rect (x_start s 0 - ρ) (x_start s 0 + ρ) (x_start s 1 - ρ) (x_start s 1 + ρ))) ∧
      (∀ r s : Fin m,
        x_end s ∉ swarmW11Rect (x_start r 0 - ρ) (x_start r 0 + ρ) (x_start r 1 - ρ) (x_start r 1 + ρ)) := by
    have h_each : ∀ r : Fin m, ∃ ρ_r : ℝ, 0 < ρ_r ∧
        Metric.closedBall (x_start r) (2 * ρ_r) ⊆ V ∧
        (∀ s : Fin m, s ≠ r → 4 * ρ_r < dist (x_start r) (x_start s)) ∧
        (∀ s : Fin m, 4 * ρ_r < dist (x_start r) (x_end s)) := by
      intro r
      obtain ⟨δV, hδV0, hδV⟩ := Metric.isOpen_iff.mp hV_open (x_start r) (hxs r)
      let P_other : Finset (Euc 2) :=
        ((Finset.univ.erase r).image x_start) ∪ (Finset.univ.image x_end)
      have hr_not : x_start r ∉ P_other := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_erase.mp hs).1 (hxs_inj hEq)
        · obtain ⟨s, _, hEq⟩ := Finset.mem_image.mp h2
          exact hx_disj r s hEq.symm
      let ρ_r := P_other.fold min (δV / 4) (fun q : Euc 2 => dist (x_start r) q / 8)
      obtain ⟨hρ0, hρV, hρP⟩ := swarmW11_finset_fold_min_spec P_other (δV / 4)
        (fun q : Euc 2 => dist (x_start r) q / 8)
        (by linarith) (fun q hq => div_pos (dist_pos.mpr fun h => hr_not (h ▸ hq)) (by norm_num))
      refine ⟨ρ_r, hρ0, (Metric.closedBall_subset_ball (by linarith : 2 * ρ_r < δV)).trans hδV,
        fun s hs => ?_, fun s => ?_⟩
      · have hq : x_start s ∈ P_other :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩)
        have hle := hρP (x_start s) hq
        have hpos : 0 < dist (x_start r) (x_start s) := dist_pos.mpr fun h => hs (hxs_inj h).symm
        linarith
      · have hq : x_end s ∈ P_other :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
        have hle := hρP (x_end s) hq
        have hpos : 0 < dist (x_start r) (x_end s) := dist_pos.mpr (hx_disj r s)
        linarith
    choose ρ_f hρ_pos hρ_V hρ_ss hρ_se using h_each
    let ρ := Finset.univ.fold min (1 : ℝ) ρ_f
    obtain ⟨hρ0, _, hρle_univ⟩ := swarmW11_finset_fold_min_spec (Finset.univ : Finset (Fin m))
      (1 : ℝ) ρ_f zero_lt_one (fun r _ => hρ_pos r)
    have hρle : ∀ r : Fin m, ρ ≤ ρ_f r := fun r => hρle_univ r (Finset.mem_univ r)
    have hsq_sub_ball : ∀ (r : Fin m) (z : Euc 2),
        z ∈ swarmW11Rect (x_start r 0 - ρ) (x_start r 0 + ρ) (x_start r 1 - ρ) (x_start r 1 + ρ) →
        dist z (x_start r) ≤ 2 * ρ := by
      intro r z ⟨h0l, h0r, h1l, h1r⟩
      rw [dist_eq_norm]
      have hsq : ‖z - x_start r‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have a0 : |z 0 - x_start r 0| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
        have a1 : |z 1 - x_start r 1| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (z 0 - x_start r 0), sq_abs (z 1 - x_start r 1),
          abs_nonneg (z 0 - x_start r 0), abs_nonneg (z 1 - x_start r 1)]
      nlinarith [norm_nonneg (z - x_start r)]
    refine ⟨ρ, hρ0, fun r z hz => hρ_V r (Metric.mem_closedBall.mpr ((hsq_sub_ball r z hz).trans (by linarith [hρle r]))),
      fun r s hrs => Set.disjoint_left.mpr fun z hzr hzs => ?_,
      fun r s hmem => ?_⟩
    · have h1 := hsq_sub_ball r z hzr
      have h2 := hsq_sub_ball s z hzs
      have htri := dist_triangle_left (x_start r) (x_start s) z
      linarith [hρ_ss r s hrs.symm, hρle r, hρle s]
    · have h1 := hsq_sub_ball r (x_end s) hmem
      rw [dist_comm] at h1
      linarith [hρ_se r s, hρle r]
  obtain ⟨ρ, hρ0, hSq_V, hSq_disj, hSq_end⟩ := hρ_ex
  let Sq (r : Fin m) : ℝ × ℝ × ℝ × ℝ :=
    (x_start r 0 - ρ, x_start r 0 + ρ, x_start r 1 - ρ, x_start r 1 + ρ)
  let PtRect (z : Euc 2) : ℝ × ℝ × ℝ × ℝ := (z 0, z 0, z 1, z 1)
  -- Step 2: By induction on `k ≤ m`, build `φ : SmoothEucDiffeo 2` fixing `Vᶜ` pointwise, fixing all
  -- `x_start r` and moving each `x_end r` (`r < k`) into `ball (x_start r) (ρ / 2) \ {x_start r}`!
  have hmove_ind : ∀ k : ℕ, k ≤ m →
      ∃ φ : SmoothEucDiffeo 2,
        (∀ z : Euc 2, z ∉ V → φ.toEquiv z = z) ∧
        (∀ r : Fin m, φ.toEquiv (x_start r) = x_start r) ∧
        (∀ r : Fin m, r.1 < k →
          φ.toEquiv (x_end r) ∈ Metric.ball (x_start r) (ρ / 2) ∧ φ.toEquiv (x_end r) ≠ x_start r) ∧
        (∀ r : Fin m, k ≤ r.1 → φ.toEquiv (x_end r) = x_end r) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨SmoothEucDiffeo.refl 2, fun _ _ => rfl, fun _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ k ih =>
      intro hkm
      obtain ⟨φ, hφV, hφxs, hφlt, hφge⟩ := ih (Nat.le_of_succ_le hkm)
      let rk : Fin m := ⟨k, hkm⟩
      -- Delete: `Sq i` (`i < k`), `{x_start j}` (`j ≥ k`), `{x_end j}` (`j > k`).
      let L_sq : List (ℝ × ℝ × ℝ × ℝ) := ((List.finRange m).filter (fun i : Fin m => i.1 < k)).map Sq
      let L_xs : List (ℝ × ℝ × ℝ × ℝ) := ((List.finRange m).filter (fun i : Fin m => k ≤ i.1)).map (fun i => PtRect (x_start i))
      let L_xe : List (ℝ × ℝ × ℝ × ℝ) := ((List.finRange m).filter (fun i : Fin m => k < i.1)).map (fun i => PtRect (x_end i))
      let L_all : List (ℝ × ℝ × ℝ × ℝ) := L_sq ++ L_xs ++ L_xe
      have hL_valid : ∀ r ∈ L_all, r.1 ≤ r.2.1 ∧ r.2.2.1 ≤ r.2.2.2 ∧
          swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2 ⊆ V := by
        intro r hr
        simp only [L_all, L_sq, L_xs, L_xe, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hr
        rcases hr with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
        · exact ⟨by linarith, by linarith, hSq_V i⟩
        · exact ⟨le_rfl, le_rfl, by rw [swarmW11Rect_singleton]; exact Set.singleton_subset_iff.mpr (hxs i)⟩
        · exact ⟨le_rfl, le_rfl, by rw [swarmW11Rect_singleton]; exact Set.singleton_subset_iff.mpr (hxe i)⟩
      have hL_pw : L_all.Pairwise (fun r₁ r₂ =>
          Disjoint (swarmW11Rect r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2) (swarmW11Rect r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2)) := by
        have hnd : (List.finRange m).Pairwise (· ≠ ·) := List.nodup_finRange m
        have hpw_sq : L_sq.Pairwise (fun r₁ r₂ =>
            Disjoint (swarmW11Rect r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2) (swarmW11Rect r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2)) :=
          List.pairwise_map.mpr ((hnd.filter _).imp fun h => hSq_disj _ _ h)
        have hpw_xs : L_xs.Pairwise (fun r₁ r₂ =>
            Disjoint (swarmW11Rect r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2) (swarmW11Rect r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2)) :=
          List.pairwise_map.mpr ((hnd.filter _).imp fun h => by
            rw [swarmW11Rect_singleton, swarmW11Rect_singleton]; exact Set.disjoint_singleton.mpr (hxs_inj.ne h))
        have hpw_xe : L_xe.Pairwise (fun r₁ r₂ =>
            Disjoint (swarmW11Rect r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2) (swarmW11Rect r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2)) :=
          List.pairwise_map.mpr ((hnd.filter _).imp fun h => by
            rw [swarmW11Rect_singleton, swarmW11Rect_singleton]; exact Set.disjoint_singleton.mpr (hxe_inj.ne h))
        refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hpw_sq, hpw_xs, ?_⟩, hpw_xe, ?_⟩
        · intro r₁ hr₁ r₂ hr₂
          simp only [L_sq, L_xs, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr₁ hr₂
          obtain ⟨i, hi, rfl⟩ := hr₁; obtain ⟨j, hj, rfl⟩ := hr₂
          rw [swarmW11Rect_singleton]
          refine Set.disjoint_singleton_right.mpr fun hmem => ?_
          have hne : i ≠ j := fun h => by subst h; omega
          exact Set.disjoint_left.mp (hSq_disj i j hne) hmem
            ⟨by linarith, by linarith, by linarith, by linarith⟩
        · intro r₁ hr₁ r₂ hr₂
          simp only [L_sq, L_xs, L_xe, List.mem_append, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq] at hr₁ hr₂
          obtain ⟨j, hj, rfl⟩ := hr₂
          rw [swarmW11Rect_singleton]
          rcases hr₁ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · exact Set.disjoint_singleton_right.mpr (hSq_end i j)
          · rw [swarmW11Rect_singleton]; exact Set.disjoint_singleton.mpr (hx_disj i j)
      let Vk : Set (Euc 2) := V \ ⋃ r ∈ L_all, swarmW11Rect r.1 r.2.1 r.2.2.1 r.2.2.2
      obtain ⟨hVk_open, hVk_pc⟩ := swarmW11_isPathConnected_sdiff_list_rects hV_open hV_pc L_all hL_valid hL_pw
      -- Target point `p_tgt = x_start rk + (ρ / 4, 0)` lies in `ball (x_start rk) (ρ / 2) \ {x_start rk}` AND in `Vk`!
      let p_tgt : Euc 2 := x_start rk + WithLp.toLp 2 ![ρ / 4, 0]
      have hpt_ball : p_tgt ∈ Metric.ball (x_start rk) (ρ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hsq : ‖(WithLp.toLp 2 ![ρ / 4, (0 : ℝ)] : Euc 2)‖ ^ 2 = (ρ / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [abs_of_pos hρ0]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ / 4, (0 : ℝ)] : Euc 2)]
      have hpt_ne : p_tgt ≠ x_start rk := fun h => by
        have h0 := congrArg (fun z : Euc 2 => z 0) h
        simp [p_tgt] at h0; linarith
      have hpt_in_Sqk : p_tgt ∈ swarmW11Rect (Sq rk).1 (Sq rk).2.1 (Sq rk).2.2.1 (Sq rk).2.2.2 :=
        ⟨by simp [p_tgt, Sq]; linarith, by simp [p_tgt, Sq]; linarith,
         by simp [p_tgt, Sq]; linarith, by simp [p_tgt, Sq]; linarith⟩
      have hpt_Vk : p_tgt ∈ Vk := by
        refine ⟨hSq_V rk hpt_in_Sqk, fun hu => ?_⟩
        obtain ⟨r, hr, hmem⟩ := mem_iUnion₂.mp hu
        simp only [L_all, L_sq, L_xs, L_xe, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hr
        rcases hr with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
        · exact Set.disjoint_left.mp (hSq_disj i rk (fun h => by rw [h] at hi; exact lt_irrefl k hi))
            hmem hpt_in_Sqk
        · rw [swarmW11Rect_singleton, mem_singleton_iff] at hmem
          by_cases hik : i = rk
          · subst hik; exact hpt_ne hmem
          · exact Set.disjoint_left.mp (hSq_disj i rk hik)
              (hmem ▸ ⟨by linarith, by linarith, by linarith, by linarith⟩) hpt_in_Sqk
        · rw [swarmW11Rect_singleton, mem_singleton_iff] at hmem
          exact hSq_end rk i (hmem ▸ hpt_in_Sqk)
      have hxe_Vk : x_end rk ∈ Vk := by
        refine ⟨hxe rk, fun hu => ?_⟩
        obtain ⟨r, hr, hmem⟩ := mem_iUnion₂.mp hu
        simp only [L_all, L_sq, L_xs, L_xe, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hr
        rcases hr with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, hi, rfl⟩
        · exact hSq_end i rk hmem
        · rw [swarmW11Rect_singleton, mem_singleton_iff] at hmem
          exact hx_disj i rk hmem.symm
        · rw [swarmW11Rect_singleton, mem_singleton_iff] at hmem
          have hne : i ≠ rk := fun h => by rw [h] at hi; exact lt_irrefl k hi
          exact hne (hxe_inj hmem.symm)
      obtain ⟨ψ, hψ_fix, hψ_mv⟩ := swarmW11_exists_open_move_diffeo hVk_open hVk_pc hxe_Vk hpt_Vk
      have hψ_fix_sq : ∀ (i : Fin m), i.1 < k → ∀ z ∈ swarmW11Rect (Sq i).1 (Sq i).2.1 (Sq i).2.2.1 (Sq i).2.2.2,
          ψ.toEquiv z = z := fun i hi z hz => hψ_fix z fun hVk => hVk.2 (mem_iUnion₂.mpr ⟨Sq i, by
            simp only [L_all, L_sq, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]; exact Or.inl (Or.inl ⟨i, hi, rfl⟩), hz⟩)
      have hψ_fix_xs : ∀ i : Fin m, ψ.toEquiv (x_start i) = x_start i := fun i => by
        by_cases hi : i.1 < k
        · exact hψ_fix_sq i hi _ ⟨by linarith, by linarith, by linarith, by linarith⟩
        · push Not at hi
          exact hψ_fix _ fun hVk => hVk.2 (mem_iUnion₂.mpr ⟨PtRect (x_start i), by
            simp only [L_all, L_xs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩),
            by rw [swarmW11Rect_singleton]; rfl⟩)
      have hψ_fix_xe_gt : ∀ i : Fin m, k < i.1 → ψ.toEquiv (x_end i) = x_end i := fun i hi =>
        hψ_fix _ fun hVk => hVk.2 (mem_iUnion₂.mpr ⟨PtRect (x_end i), by
          simp only [L_all, L_xe, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]; exact Or.inr ⟨i, hi, rfl⟩,
          by rw [swarmW11Rect_singleton]; rfl⟩)
      refine ⟨φ.trans ψ, fun z hz => ?_, fun r => ?_, fun r hr => ?_, fun r hr => ?_⟩
      · change ψ.toEquiv (φ.toEquiv z) = z
        rw [hφV z hz, hψ_fix z (fun hVk => hz hVk.1)]
      · change ψ.toEquiv (φ.toEquiv (x_start r)) = x_start r
        rw [hφxs r, hψ_fix_xs r]
      · change ψ.toEquiv (φ.toEquiv (x_end r)) ∈ Metric.ball (x_start r) (ρ / 2) ∧
          ψ.toEquiv (φ.toEquiv (x_end r)) ≠ x_start r
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hmem := hφlt r hlt
          have hsq_mem : φ.toEquiv (x_end r) ∈ swarmW11Rect (Sq r).1 (Sq r).2.1 (Sq r).2.2.1 (Sq r).2.2.2 := by
            have hd := Metric.mem_ball.mp hmem.1; rw [dist_eq_norm] at hd
            have h0 : |(φ.toEquiv (x_end r) - x_start r) 0| < ρ / 2 :=
              lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ.toEquiv (x_end r) - x_start r) 0) hd
            have h1 : |(φ.toEquiv (x_end r) - x_start r) 1| < ρ / 2 :=
              lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ.toEquiv (x_end r) - x_start r) 1) hd
            simp only [PiLp.sub_apply, abs_lt] at h0 h1
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          rw [hψ_fix_sq r hlt _ hsq_mem]; exact hmem
        · have hrk : r = rk := Fin.ext heq
          subst hrk
          rw [hφge rk le_rfl, hψ_mv]
          exact ⟨hpt_ball, hpt_ne⟩
      · change ψ.toEquiv (φ.toEquiv (x_end r)) = x_end r
        rw [hφge r (by omega), hψ_fix_xe_gt r (by omega)]
  obtain ⟨φ, hφV, hφxs, hφend, _⟩ := hmove_ind m le_rfl
  -- Step 3: Pull back `closedBall (x_start r) (ρ / 2)` along `φ⁻¹` and thin the normal fiber!
  have hφ_maps_V : ∀ z ∈ V, φ.toEquiv.symm z ∈ V := fun z hz => by
    by_contra hnot
    have h1 := hφV (φ.toEquiv.symm z) hnot
    rw [φ.toEquiv.apply_symm_apply] at h1
    exact hnot (h1 ▸ hz)
  have hball_sub_Sq : ∀ (r : Fin m) (z : Euc 2), z ∈ Metric.closedBall (x_start r) (ρ / 2) →
      z ∈ swarmW11Rect (Sq r).1 (Sq r).2.1 (Sq r).2.2.1 (Sq r).2.2.2 := fun r z hz => by
    have hd := Metric.mem_closedBall.mp hz; rw [dist_eq_norm] at hd
    have h0 : |(z - x_start r) 0| ≤ ρ / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x_start r) 0) hd
    have h1 : |(z - x_start r) 1| ≤ ρ / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x_start r) 1) hd
    simp only [PiLp.sub_apply, abs_le] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let g_base (r : Fin m) (u : Euc 2) : Euc 2 := φ.toEquiv.symm (x_start r + (ρ / 2) • u)
  have hg_cd : ∀ r, ContDiff ℝ ∞ (g_base r) := fun r =>
    φ.contDiff_invFun.comp (contDiff_const.add (contDiff_id.const_smul (ρ / 2 : ℝ)))
  have hg_bij : ∀ r u, Function.Bijective (fderiv ℝ (g_base r) u) := fun r u => by
    have hsc : Function.Bijective ((ρ / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) := by
      refine ⟨fun x y h => smul_right_injective (Euc 2) (half_pos hρ0).ne' (by simpa using h),
        fun y => ⟨(2 / ρ) • y, by simp [smul_smul]; field_simp [hρ0.ne']; simp⟩⟩
    have hd1 : DifferentiableAt ℝ φ.toEquiv.symm (x_start r + (ρ / 2) • u) :=
      φ.contDiff_invFun.differentiable (by simp) _
    have hd2 : HasFDerivAt (fun w : Euc 2 => x_start r + (ρ / 2) • w)
        ((ρ / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) u := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) (x_start r) u).add
        ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (ρ / 2 : ℝ))
      rwa [zero_add] at h
    have hcomp := hd1.hasFDerivAt.comp u hd2
    rw [show g_base r = φ.toEquiv.symm ∘ (fun w : Euc 2 => x_start r + (ρ / 2) • w) from rfl,
      hcomp.fderiv, ContinuousLinearMap.coe_comp]
    exact (φ.symm.bijective_fderiv _).comp hsc
  have hg_mem_V : ∀ r (u : ClosedD2), g_base r u.1 ∈ V := fun r u => by
    refine hφ_maps_V _ (hSq_V r (hball_sub_Sq r _ ?_))
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_le_one_of_closedD2 u]
  have hg_disj : ∀ r s : Fin m, r ≠ s → ∀ u v : ClosedD2, g_base r u.1 ≠ g_base s v.1 := by
    intro r s hrs u v hEq
    have h1 := φ.toEquiv.symm.injective hEq
    have hr_mem : x_start r + (ρ / 2) • u.1 ∈ swarmW11Rect (Sq r).1 (Sq r).2.1 (Sq r).2.2.1 (Sq r).2.2.2 :=
      hball_sub_Sq r _ (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith)]; nlinarith [norm_le_one_of_closedD2 u])
    have hs_mem : x_start s + (ρ / 2) • v.1 ∈ swarmW11Rect (Sq s).1 (Sq s).2.1 (Sq s).2.2.1 (Sq s).2.2.2 :=
      hball_sub_Sq s _ (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith)]; nlinarith [norm_le_one_of_closedD2 v])
    exact Set.disjoint_left.mp (hSq_disj r s hrs) hr_mem (h1 ▸ hs_mem)
  have hg_inj_self : ∀ r, Function.Injective (g_base r) := fun r u v h => by
    have h1 := add_left_cancel (φ.toEquiv.symm.injective h)
    exact smul_right_injective (Euc 2) (by linarith) h1
  -- Compactness + `hF_injV` + `F.locally_injective`: choose ONE tiny fiber scale `ε_f ∈ (0, 1/2]` making
  -- `((r, u, v) ↦ F.extMap (g_base r u, ε_f • v))` GLOBALLY INJECTIVE on `Fin m × StandardHandle`!
  let Φ_all (r : Fin m) (z : Euc4) : M :=
    F.extMap (euc2ProdToEuc4 (g_base r (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hΦ_cont : ∀ r, Continuous (Φ_all r) := fun r =>
    F.contMDiff_extMap.continuous.comp (euc4ProdCLE.symm.continuous.comp
      (((hg_cd r).continuous.comp (continuous_fst.comp euc4ProdCLE.continuous)).prodMk
        (continuous_snd.comp euc4ProdCLE.continuous)))
  have hcore_inj : Function.Injective (fun p : Fin m × ClosedD2 =>
      Φ_all p.1 (euc2ProdToEuc4 (p.2.1, 0))) := by
    rintro ⟨r, u⟩ ⟨s, v⟩ hEq
    have huV := hg_mem_V r u
    have hvV := hg_mem_V s v
    simp only [Φ_all, euc4ToEuc2Prod_euc2ProdToEuc4] at hEq
    have hg_eq : g_base r u.1 = g_base s v.1 := hF_injV huV hvV hEq
    by_cases hrs : r = s
    · subst hrs; exact Prod.ext rfl (Subtype.ext (hg_inj_self r hg_eq))
    · exact False.elim (hg_disj r s hrs u v hg_eq)
  have hε_ex : ∃ ε_f : ℝ, 0 < ε_f ∧ ε_f ≤ 1 / 2 ∧
      Function.Injective (fun q : Fin m × StandardHandle =>
        F.extMap (euc2ProdToEuc4 (g_base q.1 q.2.1.1, ε_f • q.2.2.1))) := by
    have hloc_r : ∀ r : Fin m, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ (u₁ u₂ : ClosedD2) (v₁ v₂ : ClosedD2),
          dist u₁ u₂ < δ → ‖(v₁ : Euc 2)‖ < δ → ‖(v₂ : Euc 2)‖ < δ →
          Φ_all r (euc2ProdToEuc4 (u₁.1, v₁.1)) = Φ_all r (euc2ProdToEuc4 (u₂.1, v₂.1)) →
          u₁ = u₂ ∧ v₁ = v₂ := by
      intro r
      let mapH : StandardHandle → StandardHandle := fun p =>
        (⟨g_base r p.1.1, Metric.ball_subset_closedBall (hV_sub (hg_mem_V r p.1))⟩, p.2)
      have hmapH_cont : Continuous mapH :=
        (((hg_cd r).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
      have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
        have h1 : g_base r p₁.1.1 = g_base r p₂.1.1 := by
          simpa [mapH] using congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h
        have h2 : p₁.2 = p₂.2 := by simpa [mapH] using congrArg Prod.snd h
        exact Prod.ext (Subtype.ext (hg_inj_self r h1)) h2
      have hpt : ∀ u : ClosedD2, ∃ η_u : ℝ, 0 < η_u ∧ η_u ≤ 1 / 2 ∧
          ∀ (u₁ u₂ : ClosedD2) (v₁ v₂ : ClosedD2),
            u₁ ∈ Metric.ball u (2 * η_u) → u₂ ∈ Metric.ball u (2 * η_u) →
            ‖(v₁ : Euc 2)‖ < 2 * η_u → ‖(v₂ : Euc 2)‖ < 2 * η_u →
            Φ_all r (euc2ProdToEuc4 (u₁.1, v₁.1)) = Φ_all r (euc2ProdToEuc4 (u₂.1, v₂.1)) →
            u₁ = u₂ ∧ v₁ = v₂ := fun u => by
        let p₀ : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        obtain ⟨U, hU_nhds, hU_inj⟩ := F.locally_injective (mapH p₀)
        have hpre : mapH ⁻¹' U ∈ 𝓝 p₀ := hmapH_cont.continuousAt.preimage_mem_nhds hU_nhds
        obtain ⟨η₀, hη₀0, hη₀sub⟩ := Metric.mem_nhds_iff.mp hpre
        refine ⟨min (η₀ / 4) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
          fun u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hEq => ?_⟩
        have hlt1 : dist (u₁, v₁) p₀ < η₀ := by
          rw [Prod.dist_eq]
          have h1 : dist u₁ u < η₀ := (Metric.mem_ball.mp hu₁).trans_le (by linarith [min_le_left (η₀ / 4) (1 / 2)])
          have h2 : dist v₁ ⟨0, mem_closedBall_self zero_le_one⟩ < η₀ := by
            rw [Subtype.dist_eq, dist_zero_right]
            exact hv₁.trans_le (by linarith [min_le_left (η₀ / 4) (1 / 2)])
          exact max_lt h1 h2
        have hlt2 : dist (u₂, v₂) p₀ < η₀ := by
          rw [Prod.dist_eq]
          have h1 : dist u₂ u < η₀ := (Metric.mem_ball.mp hu₂).trans_le (by linarith [min_le_left (η₀ / 4) (1 / 2)])
          have h2 : dist v₂ ⟨0, mem_closedBall_self zero_le_one⟩ < η₀ := by
            rw [Subtype.dist_eq, dist_zero_right]
            exact hv₂.trans_le (by linarith [min_le_left (η₀ / 4) (1 / 2)])
          exact max_lt h1 h2
        have hEqF : F.framing (mapH (u₁, v₁)) = F.framing (mapH (u₂, v₂)) := by
          rw [← F.extMap_eq (mapH (u₁, v₁)), ← F.extMap_eq (mapH (u₂, v₂))]
          simpa [Φ_all, mapH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq
        have hpEq := hmapH_inj (hU_inj (hη₀sub hlt1) (hη₀sub hlt2) hEqF)
        exact ⟨congrArg Prod.fst hpEq, congrArg Prod.snd hpEq⟩
      choose η_u hη_pos hη_le hη_spec using hpt
      obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).elim_finite_subcover
        (fun u => Metric.ball u (η_u u)) (fun _ => Metric.isOpen_ball)
        (fun u _ => mem_iUnion.mpr ⟨u, Metric.mem_ball_self (hη_pos u)⟩)
      let δ := t.fold min (1 / 2 : ℝ) η_u
      obtain ⟨hδ_pos, hδ_le_half, hδ_le_mem⟩ :=
        swarmW11_finset_fold_min_spec t (1 / 2 : ℝ) η_u (by norm_num) (fun u _ => hη_pos u)
      refine ⟨δ, hδ_pos, hδ_le_half, fun u₁ u₂ v₁ v₂ hd hv₁ hv₂ hEq => ?_⟩
      obtain ⟨c, hct, hu₁c⟩ := mem_iUnion₂.mp (ht_cov (Set.mem_univ u₁))
      have hδc := hδ_le_mem c hct
      have hu₁b : u₁ ∈ Metric.ball c (2 * η_u c) := Metric.ball_subset_ball (by linarith [hη_pos c]) hu₁c
      have hu₂b : u₂ ∈ Metric.ball c (2 * η_u c) := by
        rw [Metric.mem_ball] at hu₁c ⊢
        calc dist u₂ c ≤ dist u₂ u₁ + dist u₁ c := dist_triangle _ _ _
          _ = dist u₁ u₂ + dist u₁ c := by rw [dist_comm u₂ u₁]
          _ < δ + η_u c := add_lt_add hd hu₁c
          _ ≤ 2 * η_u c := by linarith
      exact hη_spec c u₁ u₂ v₁ v₂ hu₁b hu₂b (by linarith) (by linarith) hEq
    choose δ_r hδr_pos hδr_le hδr_spec using hloc_r
    let δ_min := Finset.univ.fold min (1 / 2 : ℝ) δ_r
    obtain ⟨hδm_pos, hδm_half, hδm_le_univ⟩ := swarmW11_finset_fold_min_spec (Finset.univ : Finset (Fin m))
      (1 / 2 : ℝ) δ_r (by norm_num) (fun r _ => hδr_pos r)
    have hδm_le : ∀ r : Fin m, δ_min ≤ δ_r r := fun r => hδm_le_univ r (Finset.mem_univ r)
    -- Compact off-diagonal pair set `K_far`:
    let K_far : Set ((Fin m × ClosedD2) × (Fin m × ClosedD2)) :=
      {pq | pq.1.1 ≠ pq.2.1 ∨ δ_min ≤ dist pq.1.2 pq.2.2}
    have hK_far_cl : IsClosed K_far :=
      ((isClosed_discrete {pq : Fin m × Fin m | pq.1 ≠ pq.2}).preimage
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).union
        (isClosed_le continuous_const ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)))
    have hK_far_cpt : IsCompact K_far := hK_far_cl.isCompact
    -- Continuous distance function on `K_far × closedBall 0 1 × closedBall 0 1` at `v = 0` is strictly positive:
    have hfar_open : IsOpen {z : ((Fin m × ClosedD2) × (Fin m × ClosedD2)) × (Euc 2 × Euc 2) |
        Φ_all z.1.1.1 (euc2ProdToEuc4 (z.1.1.2.1, z.2.1)) ≠
        Φ_all z.1.2.1 (euc2ProdToEuc4 (z.1.2.2.1, z.2.2))} := by
      have hΦ_prod : Continuous (fun p : Fin m × (ClosedD2 × Euc 2) =>
          Φ_all p.1 (euc2ProdToEuc4 (p.2.1.1, p.2.2))) := by
        rw [continuous_def]; intro s hs
        have hslice : ∀ r : Fin m, IsOpen ((fun x : ClosedD2 × Euc 2 =>
            Φ_all r (euc2ProdToEuc4 (x.1.1, x.2))) ⁻¹' s) := fun r =>
          hs.preimage ((hΦ_cont r).comp (euc4ProdCLE.symm.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        have heq : (fun p : Fin m × (ClosedD2 × Euc 2) =>
            Φ_all p.1 (euc2ProdToEuc4 (p.2.1.1, p.2.2))) ⁻¹' s =
            ⋃ r : Fin m, ({r} : Set (Fin m)) ×ˢ ((fun x : ClosedD2 × Euc 2 =>
              Φ_all r (euc2ProdToEuc4 (x.1.1, x.2))) ⁻¹' s) := by
          ext ⟨r, x⟩; simp
        rw [heq]; exact isOpen_iUnion fun r => (isOpen_discrete {r}).prod (hslice r)
      have hc1 : Continuous (fun z : ((Fin m × ClosedD2) × (Fin m × ClosedD2)) × (Euc 2 × Euc 2) =>
          Φ_all z.1.1.1 (euc2ProdToEuc4 (z.1.1.2.1, z.2.1))) :=
        hΦ_prod.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_fst.comp continuous_snd)))
      have hc2 : Continuous (fun z : ((Fin m × ClosedD2) × (Fin m × ClosedD2)) × (Euc 2 × Euc 2) =>
          Φ_all z.1.2.1 (euc2ProdToEuc4 (z.1.2.2.1, z.2.2))) :=
        hΦ_prod.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd)))
      exact isOpen_ne_fun hc1 hc2
    have hK_zero_sub : K_far ×ˢ ({((0 : Euc 2), (0 : Euc 2))} : Set (Euc 2 × Euc 2)) ⊆
        {z : ((Fin m × ClosedD2) × (Fin m × ClosedD2)) × (Euc 2 × Euc 2) |
          Φ_all z.1.1.1 (euc2ProdToEuc4 (z.1.1.2.1, z.2.1)) ≠
          Φ_all z.1.2.1 (euc2ProdToEuc4 (z.1.2.2.1, z.2.2))} := by
      rintro ⟨⟨p, q⟩, ⟨v₁, v₂⟩⟩ ⟨hpq, hv⟩
      rw [mem_singleton_iff, Prod.mk.injEq] at hv
      rw [hv.1, hv.2]
      intro hEq
      have hpq_eq := hcore_inj hEq
      rcases hpq with hne | hd
      · exact hne (congrArg Prod.fst hpq_eq)
      · rw [congrArg Prod.snd hpq_eq, dist_self] at hd; linarith
    obtain ⟨U₁, U₂, _, hU₂_open, hK_sub_U₁, h0_in_U₂, hU_prod⟩ :=
      generalized_tube_lemma hK_far_cpt isCompact_singleton hfar_open hK_zero_sub
    obtain ⟨ε_far, hεfar_pos, hεfar_ball⟩ :=
      Metric.isOpen_iff.mp hU₂_open ((0 : Euc 2), (0 : Euc 2)) (h0_in_U₂ (mem_singleton _))
    let ε_f : ℝ := min (1 / 2) (min (δ_min / 2) (ε_far / 2))
    have hεf_pos : 0 < ε_f := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hεf_half : ε_f ≤ 1 / 2 := min_le_left _ _
    have hεf_δ : ε_f < δ_min := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδm_pos)
    have hεf_far : ε_f < ε_far := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hεfar_pos)
    refine ⟨ε_f, hεf_pos, hεf_half, ?_⟩
    rintro ⟨r₁, ⟨u₁, v₁⟩⟩ ⟨r₂, ⟨u₂, v₂⟩⟩ hEq
    have hv₁_lt_δ : ‖ε_f • v₁.1‖ < δ_min := by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₁]
    have hv₂_lt_δ : ‖ε_f • v₂.1‖ < δ_min := by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₂]
    have hv₁_lt_f : ‖ε_f • v₁.1‖ < ε_far := by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₁]
    have hv₂_lt_f : ‖ε_f • v₂.1‖ < ε_far := by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₂]
    have hEq' : Φ_all r₁ (euc2ProdToEuc4 (u₁.1, ε_f • v₁.1)) =
        Φ_all r₂ (euc2ProdToEuc4 (u₂.1, ε_f • v₂.1)) := by
      simpa [Φ_all, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq
    by_cases hfar : r₁ ≠ r₂ ∨ δ_min ≤ dist u₁ u₂
    · exfalso
      have hmem1 : ((r₁, u₁), (r₂, u₂)) ∈ U₁ := hK_sub_U₁ hfar
      have hmem2 : (ε_f • v₁.1, ε_f • v₂.1) ∈ U₂ := hεfar_ball (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt hv₁_lt_f hv₂_lt_f)
      have hne := hU_prod (Set.mk_mem_prod hmem1 hmem2)
      exact hne hEq'
    · push Not at hfar
      rcases hfar with ⟨rfl, hd⟩
      let w₁ : ClosedD2 := ⟨ε_f • v₁.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₁])⟩
      let w₂ : ClosedD2 := ⟨ε_f • v₂.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 v₂])⟩
      have hres := hδr_spec r₁ u₁ u₂ w₁ w₂ (hd.trans_le (hδm_le r₁))
        (hv₁_lt_δ.trans_le (hδm_le r₁)) (hv₂_lt_δ.trans_le (hδm_le r₁)) hEq'
      have hv_eq : v₁ = v₂ := Subtype.ext (smul_right_injective (Euc 2) hεf_pos.ne' (congrArg Subtype.val hres.2))
      exact Prod.ext rfl (Prod.ext hres.1 hv_eq)
  obtain ⟨ε_f, hεf_pos, hεf_half, hAll_inj⟩ := hε_ex
  -- Step 4: Construct the `m` pairwise-disjoint globally embedded framed sub-discs `F_sub r`!
  let subMap (r : Fin m) (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (g_base r (euc4ToEuc2Prod z).1, ε_f • (euc4ToEuc2Prod z).2)
  have hsubMap_cd : ∀ r, ContDiff ℝ ∞ (subMap r) := fun r =>
    euc4ProdCLE.symm.contDiff.comp (((hg_cd r).comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ε_f))
  have hsubMap_bij : ∀ r z, Function.Bijective (fderiv ℝ (subMap r) z) := fun r z => by
    let p1 : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2)
    let p2 : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2)
    have hF1 := (((hg_cd r).differentiable (by simp) (p1 z)).hasFDerivAt).comp z (p1.hasFDerivAt (x := z))
    have hF2 := (p2.hasFDerivAt (x := z)).const_smul ε_f
    have hcomp : HasFDerivAt (subMap r)
        ((euc4ProdCLE.symm : Euc 2 × Euc 2 →L[ℝ] Euc4).comp
          (((fderiv ℝ (g_base r) (p1 z)).comp p1).prod (ε_f • p2))) z :=
      (euc4ProdCLE.symm : Euc 2 × Euc 2 →L[ℝ] Euc4).hasFDerivAt.comp z (hF1.prodMk hF2)
    rw [hcomp.fderiv]
    have hprod_eq : ((fderiv ℝ (g_base r) (p1 z)).comp p1).prod (ε_f • p2) =
        ((fderiv ℝ (g_base r) (p1 z)).prodMap (ε_f • ContinuousLinearMap.id ℝ (Euc 2))).comp
          (euc4ProdCLE : Euc4 →L[ℝ] Euc 2 × Euc 2) := by
      ext v <;> simp [p1, p2]
    have hε_bij : Function.Bijective (ε_f • ContinuousLinearMap.id ℝ (Euc 2)) :=
      ⟨fun x y h => smul_right_injective (Euc 2) hεf_pos.ne' (by simpa using h),
        fun y => ⟨ε_f⁻¹ • y, by
          change ε_f • (ε_f⁻¹ • y) = y
          rw [smul_smul, mul_inv_cancel₀ hεf_pos.ne', one_smul]⟩⟩
    rw [hprod_eq, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_prodMap']
    exact euc4ProdCLE.symm.bijective.comp (((hg_bij r _).prodMap hε_bij).comp euc4ProdCLE.bijective)
  have hsub_to_int : ∀ r (p : StandardHandle),
      F.extMap (subMap r (handleToEuc4 p)) ∈ F.framing '' handleInterior := fun r p => by
    let u' : ClosedD2 := ⟨g_base r p.1.1, Metric.ball_subset_closedBall (hV_sub (hg_mem_V r p.1))⟩
    let v' : ClosedD2 := ⟨ε_f • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 p.2])⟩
    have hv'_open : (v' : Euc 2) ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff]
      change ‖ε_f • p.2.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 p.2]
    refine ⟨(u', v'), ⟨hV_sub (hg_mem_V r p.1), hv'_open⟩, ?_⟩
    rw [← F.extMap_eq (u', v')]
    simp only [subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, u', v']
  let extSub (r : Fin m) (z : Euc4) : M := F.extMap (subMap r z)
  have hextSub_sm : ∀ r, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extSub r) := fun r =>
    F.contMDiff_extMap.comp (hsubMap_cd r).contMDiff
  have hfrSub_inj : ∀ r, Function.Injective (fun p : StandardHandle => extSub r (handleToEuc4 p)) := fun r p₁ p₂ h => by
    have h' : F.extMap (euc2ProdToEuc4 (g_base r p₁.1.1, ε_f • p₁.2.1)) =
        F.extMap (euc2ProdToEuc4 (g_base r p₂.1.1, ε_f • p₂.2.1)) := by
      simpa [extSub, subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    exact congrArg Prod.snd (hAll_inj (a₁ := (r, p₁)) (a₂ := (r, p₂)) h')
  have hb_sub_emb : ∀ r, IsEmbedding (fun p : attachingRegion => extSub r (handleToEuc4 p.1)) := fun r => by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    exact (((hextSub_sm r).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
      fun p₁ p₂ h => Subtype.ext (hfrSub_inj r h)).isEmbedding
  let b_sub : Fin m → FramedDiskBoundary M K := fun r =>
    { map := fun p => extSub r (handleToEuc4 p.1)
      isEmbedding := hb_sub_emb r
      disjoint_obstacle := F.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; exact Set.image_subset_range _ _ (hsub_to_int r p.1)) }
  let F_sub : ∀ r : Fin m, CInfFramedDisc (b_sub r) := fun r =>
    { framing := ⟨fun p => extSub r (handleToEuc4 p),
        (hextSub_sm r).continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := F.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; exact Set.image_subset_range _ _ (hsub_to_int r p))
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hfrSub_inj r h⟩
      extMap := extSub r
      contMDiff_extMap := hextSub_sm r
      extMap_eq := fun _ => rfl }
  let u_end : Fin m → ClosedD2 := fun r =>
    ⟨(ρ / 2)⁻¹ • (φ.toEquiv (x_end r) - x_start r), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ0),
        inv_mul_le_iff₀ (half_pos hρ0), mul_one]
      have hd := Metric.mem_ball.mp (hφend r r.2).1
      rw [dist_eq_norm] at hd; exact hd.le⟩
  refine ⟨b_sub, F_sub, u_end, ?_, ?_, ?_, ?_, ?_, hfrSub_inj, ?_, ?_⟩
  · intro r
    constructor
    · rw [OpenD2, mem_ball_zero_iff]
      change ‖(ρ / 2)⁻¹ • (φ.toEquiv (x_end r) - x_start r)‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ0),
        inv_mul_lt_iff₀ (half_pos hρ0), mul_one]
      have hd := Metric.mem_ball.mp (hφend r r.2).1; rwa [dist_eq_norm] at hd
    · intro h0
      have h1 := smul_eq_zero.mp h0
      rcases h1 with hi | hsub
      · exact (inv_ne_zero (half_pos hρ0).ne') hi
      · exact (hφend r r.2).2 (sub_eq_zero.mp hsub)
  · intro r
    have h0eq : (F_sub r).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        F.extMap (euc2ProdToEuc4 (x_start r, 0)) := by
      change F.extMap (subMap r (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩))) = _
      simp only [subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, g_base]
      have hfix0 : φ.toEquiv.symm (x_start r) = x_start r := by
        conv_lhs => rw [← hφxs r]
        exact φ.toEquiv.symm_apply_apply _
      rw [smul_zero, add_zero, smul_zero, hfix0]
    rw [h0eq]
    exact F.extMap_eq (⟨x_start r, Metric.ball_subset_closedBall (hV_sub (hxs r))⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro r
    have h1eq : (F_sub r).core (u_end r) =
        F.extMap (euc2ProdToEuc4 (x_end r, 0)) := by
      change F.extMap (subMap r (handleToEuc4 (u_end r, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
      simp only [subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, g_base, u_end]
      rw [smul_smul, mul_inv_cancel₀ (half_pos hρ0).ne', one_smul, add_sub_cancel, smul_zero,
        φ.toEquiv.symm_apply_apply]
    rw [h1eq]
    exact F.extMap_eq (⟨x_end r, Metric.ball_subset_closedBall (hV_sub (hxe r))⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro r
    rintro _ ⟨u, rfl⟩
    refine ⟨g_base r u.1, hg_mem_V r u, ?_⟩
    change F.extMap (euc2ProdToEuc4 (g_base r u.1, 0)) =
      F.extMap (subMap r (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))
    simp only [subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · intro r; rintro _ ⟨p, rfl⟩; exact hsub_to_int r p
  · intro r s hrs
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : F.extMap (euc2ProdToEuc4 (g_base r p.1.1, ε_f • p.2.1)) =
        F.extMap (euc2ProdToEuc4 (g_base s q.1.1, ε_f • q.2.1)) := by
      simpa [F_sub, extSub, subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq.symm
    exact hrs (congrArg Prod.fst (hAll_inj (a₁ := (r, p)) (a₂ := (s, q)) hq'))
  · intro r p
    let u' : ClosedD2 := ⟨g_base r p.1.1, Metric.ball_subset_closedBall (hV_sub (hg_mem_V r p.1))⟩
    let v' : ClosedD2 := ⟨ε_f • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hεf_pos.le]; nlinarith [norm_le_one_of_closedD2 p.2])⟩
    have hsub_eq : subMap r (handleToEuc4 p) = handleToEuc4 (u', v') := by
      simp [subMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, u', v']
    exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt (hsub_eq ▸ hF_bij (u', v'))
      ((hsubMap_cd r).differentiable (by simp) _) (hsubMap_bij r _)

end BoxDeletedOpenD2AndSubdiscs

#print axioms swarmW11TwoPathLoop
#print axioms swarmW11GlueAnnularHomotopy
#print axioms swarmW11_exists_canonicalGFillings
#print axioms swarmW11_isPathConnected_sdiff_rect
#print axioms swarmW11_exists_open_move_diffeo
#print axioms swarmW11_exists_multi_disjoint_subdiscs_in_open

end Poincare4DModern.Core
