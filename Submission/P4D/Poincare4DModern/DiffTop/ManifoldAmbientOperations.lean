import Submission.P4D.Port436
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyFinite
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldMorse
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface
import Submission.P4D.Poincare4DModern.Outer.ParallelCancellation
import Submission.P4D.Poincare4DModern.Outer.Handlebody5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Manifold Chart-Lifting & Controlled Ambient Isotopy Engine

This module lifts the Euclidean differential-topological machinery (`SmoothFlow`,
`FourManifoldOperations`) onto arbitrary Hausdorff `ChartedSpace (Euc n) M` manifolds with
continuous `[0, ∞)` control (`r : M → HalfLine`, `ε : ControlRadius`):

1. **Global Isotopy Algebra & Control-Track Bounds**:
   - `GlobalIsotopy.symm`, `GlobalIsotopy.comp`.
   - `GlobalIsotopy.HasControlTracks r ε F`: every isotopy track `t ↦ F.homeo t x` stays within
     `ε` in `[0, ∞)`-control coordinates.
   - `hasControlTracks_of_support_small`: any global isotopy fixed outside `U` with
     `HasControlDiameter r ε U` automatically has `< ε` control tracks everywhere on `M`.
   - `hasControlTracks_paste_locallyFinite`: locally finite parallel pasting of disjoint
     `< ε`-supported isotopies automatically has `< ε` control tracks everywhere on `M`.
2. **Chart-Lifting Across Arbitrary `OpenPartialHomeomorph M (Euc n)`**:
   - `isOpenEmbedding_chart_symm_restrict`: `e.symm ∘ Subtype.val : e.target → M` is an open
     embedding into `M`.
   - `extendIsotopyOfChart`: lifts ANY compactly supported `AmbientIsotopy n U` with
     `U ⊆ e.target` to a global `GlobalIsotopy M` fixing `(e.symm '' U)ᶜ` pointwise for all `t`.
3. **Controlled Small Chart Balls & Path-Isotopy (Point-Push) on Manifolds**:
   - `exists_small_chart_ball_at`: at any `x ∈ M`, any open neighborhood `W ∋ x`, and any
     continuous control `(r, ε)`, there is a chart ball `e.symm '' Metric.ball (e x) ρ ⊆ W` of
     `r`-diameter `< ε` (with `closedBall (e x) ρ ⊆ e.target`).
   - `exists_ball_point_push`: inside any Euclidean ball `Metric.ball c ρ`, any point `a` can be
     pushed to any point `b` by a compactly supported `AmbientIsotopy n (Metric.ball c ρ)`.
   - `exists_controlled_path_isotopy`: along ANY continuous path `α : [0, 1] → M` inside an open
     neighborhood `W`, there exists a `GlobalIsotopy M` fixing `Wᶜ` pointwise carrying `α 0` to
     `α 1`; if `HasControlDiameter r ε W`, it automatically has `< ε` control tracks!
4. **Controlled 4D Finger & Whitney Isotopies on General 4-Manifolds**:
   - `exists_controlled_finger_isotopy_4d` & `exists_controlled_whitney_isotopy_4d`: chart-lifted
     4D finger and Whitney moves as `GlobalIsotopy M` with automatic `HasControlTracks r ε` and
     exact intersection update formulas.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Outer
open scoped Manifold ContDiff

/-! ### Part 1: Global Isotopy Algebra and Control-Track Preservation -/

section GlobalIsotopyControl

variable {M : Type*} [TopologicalSpace M]

/-- Inverse of a `GlobalIsotopy M`: `t ↦ (F.homeo t).symm`. -/
def _root_.Poincare4DModern.Outer.GlobalIsotopy.symm (F : GlobalIsotopy M) : GlobalIsotopy M where
  homeo t := (F.homeo t).symm
  homeo_zero := by rw [F.homeo_zero]; rfl
  continuous_fwd := F.continuous_bwd
  continuous_bwd := F.continuous_fwd

/-- Pointwise-in-time composition of two global isotopies:
`(F₂.comp F₁).homeo t x = F₂.homeo t (F₁.homeo t x)`. -/
def _root_.Poincare4DModern.Outer.GlobalIsotopy.comp (F₂ F₁ : GlobalIsotopy M) : GlobalIsotopy M where
  homeo t := (F₁.homeo t).trans (F₂.homeo t)
  homeo_zero := by
    ext x
    simp [F₁.homeo_zero, F₂.homeo_zero]
  continuous_fwd :=
    F₂.continuous_fwd.comp (continuous_fst.prodMk F₁.continuous_fwd)
  continuous_bwd :=
    F₁.continuous_bwd.comp (continuous_fst.prodMk F₂.continuous_bwd)

lemma _root_.Poincare4DModern.Outer.GlobalIsotopy.comp_apply
    (F₂ F₁ : GlobalIsotopy M) (t : unitInterval) (x : M) :
    (F₂.comp F₁).homeo t x = F₂.homeo t (F₁.homeo t x) := rfl

lemma _root_.Poincare4DModern.Outer.GlobalIsotopy.symm_apply
    (F : GlobalIsotopy M) (t : unitInterval) (x : M) :
    F.symm.homeo t x = (F.homeo t).symm x := rfl

lemma _root_.Poincare4DModern.Outer.GlobalIsotopy.eq_self_of_fixed_outside_symm
    (F : GlobalIsotopy M) {U : Set M}
    (hfix : ∀ t x, x ∉ U → F.homeo t x = x) (t : unitInterval) {x : M} (hx : x ∉ U) :
    (F.homeo t).symm x = x := by
  have h := hfix t x hx
  calc (F.homeo t).symm x = (F.homeo t).symm (F.homeo t x) := by rw [h]
    _ = x := (F.homeo t).symm_apply_apply x

lemma _root_.Poincare4DModern.Outer.GlobalIsotopy.mem_support_iff
    (F : GlobalIsotopy M) {U : Set M}
    (hfix : ∀ t x, x ∉ U → F.homeo t x = x) (t : unitInterval) (x : M) :
    F.homeo t x ∈ U ↔ x ∈ U := by
  constructor
  · intro hmem
    by_contra hx
    rw [hfix t x hx] at hmem
    exact hx hmem
  · intro hx
    by_contra hnot
    have hsym := F.eq_self_of_fixed_outside_symm hfix t hnot
    rw [(F.homeo t).symm_apply_apply] at hsym
    exact hnot (hsym ▸ hx)

lemma _root_.Poincare4DModern.Outer.GlobalIsotopy.comp_fixed_outside
    (F₂ F₁ : GlobalIsotopy M) {U : Set M}
    (h₁ : ∀ t x, x ∉ U → F₁.homeo t x = x)
    (h₂ : ∀ t x, x ∉ U → F₂.homeo t x = x)
    (t : unitInterval) {x : M} (hx : x ∉ U) :
    (F₂.comp F₁).homeo t x = x := by
  rw [GlobalIsotopy.comp_apply, h₁ t x hx, h₂ t x hx]

/-- A `GlobalIsotopy M` has `< ε` control tracks with respect to `r : M → HalfLine` if for every
point `x : M` and all times `t₁, t₂ ∈ [0, 1]`, `dist (r (F_t₁ x)) (r (F_t₂ x)) < ε (r (F_t₁ x))`. -/
def _root_.Poincare4DModern.Outer.GlobalIsotopy.HasControlTracks
    (r : M → HalfLine) (ε : ControlRadius) (F : GlobalIsotopy M) : Prop :=
  ∀ (x : M) (t₁ t₂ : unitInterval),
    dist (r (F.homeo t₁ x)) (r (F.homeo t₂ x)) < ε (r (F.homeo t₁ x))

/-- Any global isotopy fixed outside a subset `U` of `r`-diameter `< ε` automatically has
`< ε` control tracks at EVERY point of `M`. -/
theorem hasControlTracks_of_support_small {r : M → HalfLine} {ε : ControlRadius}
    {U : Set M} (F : GlobalIsotopy M)
    (hfix : ∀ t x, x ∉ U → F.homeo t x = x)
    (hsmall : HasControlDiameter r ε U) :
    F.HasControlTracks r ε := by
  intro x t₁ t₂
  by_cases hx : x ∈ U
  · have h₁ : F.homeo t₁ x ∈ U := (F.mem_support_iff hfix t₁ x).mpr hx
    have h₂ : F.homeo t₂ x ∈ U := (F.mem_support_iff hfix t₂ x).mpr hx
    exact hsmall (F.homeo t₁ x) h₁ (F.homeo t₂ x) h₂
  · rw [hfix t₁ x hx, hfix t₂ x hx, dist_self]
    exact ε.pos (r x)

/-- Parallel pasting of a locally finite, pairwise disjoint family of global isotopies supported
in sets `{U i}` of `r`-diameter `< ε` automatically has `< ε` control tracks everywhere on `M`. -/
theorem hasControlTracks_paste_locallyFinite
    {ι : Type*} {r : M → HalfLine} {ε : ControlRadius}
    (U : ι → Set M) (F : ι → GlobalIsotopy M)
    (hlf : LocallyFinite U)
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (hsupp : ∀ i (t : unitInterval) x, x ∉ U i → (F i).homeo t x = x)
    (hsmall : ∀ i, HasControlDiameter r ε (U i)) :
    (paste_locallyFinite_isotopies U F hlf hdisj hsupp).HasControlTracks r ε := by
  intro x t₁ t₂
  by_cases hx : ∃ i, x ∈ U i
  · rcases hx with ⟨i, hxi⟩
    rw [paste_locallyFinite_isotopies_apply_mem U F hlf hdisj hsupp t₁ hxi,
        paste_locallyFinite_isotopies_apply_mem U F hlf hdisj hsupp t₂ hxi]
    exact hasControlTracks_of_support_small (F i) (hsupp i) (hsmall i) x t₁ t₂
  · push Not at hx
    rw [paste_locallyFinite_isotopies_apply_outside U F hlf hdisj hsupp t₁ hx,
        paste_locallyFinite_isotopies_apply_outside U F hlf hdisj hsupp t₂ hx,
        dist_self]
    exact ε.pos (r x)

/-- Endpoint control bound for a finite chain of `k` controlled global isotopies:
if `δ` is chosen via `exists_chain_controlRadius ε k hk` and each `F j` has `< δ` control tracks,
then the composite homeomorphism `H = F_{k-1}(1) ∘ ... ∘ F_0(1)` moves every `x : M` by
`< ε (r x)` in `[0, ∞)`-control coordinates! -/
theorem controlled_displacement_of_isotopy_chain
    {r : M → HalfLine} {ε : ControlRadius} {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ : ControlRadius,
      ∀ (F : Fin k → GlobalIsotopy M),
        (∀ j, (F j).HasControlTracks r δ) →
        ∀ x : M,
          let orbit : Fin (k + 1) → M := fun j =>
            Nat.rec x (fun m cur => if hm : m < k then (F ⟨m, hm⟩).homeo 1 cur else cur) j.1
          dist (r x) (r (orbit ⟨k, Nat.lt_succ_self k⟩)) < ε (r x) := by
  obtain ⟨δ, hchain⟩ := exists_chain_controlRadius ε k hk
  refine ⟨δ, fun F hF x => ?_⟩
  let orbit : Fin (k + 1) → M := fun j =>
    Nat.rec x (fun m cur => if hm : m < k then (F ⟨m, hm⟩).homeo 1 cur else cur) j.1
  have horb_zero : orbit ⟨0, Nat.zero_lt_succ k⟩ = x := rfl
  have horb_step : ∀ (j : Fin k),
      orbit ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = (F j).homeo 1 (orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
    intro j
    change (if h : j.1 < k then (F ⟨j.1, h⟩).homeo 1 (orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩) else _) = _
    rw [dite_eq_left j.2]
  let A : Fin k → Set M := fun j =>
    {orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩, orbit ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩}
  have hA_diam : ∀ j : Fin k, HasControlDiameter r δ (A j) := by
    intro j u hu v hv
    have hstep := horb_step j
    have h0 : (F j).homeo 0 (orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
        orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
      rw [(F j).homeo_zero]; rfl
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [dist_self]; exact δ.pos _
    · simpa [hstep, h0] using hF j (orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩) 0 1
    · simpa [hstep, h0] using hF j (orbit ⟨j.1, Nat.lt_succ_of_lt j.2⟩) 1 0
    · rw [dist_self]; exact δ.pos _
  have hA_conn : ∀ (j : ℕ) (hj : j + 1 < k),
      (A ⟨j, by omega⟩ ∩ A ⟨j + 1, hj⟩).Nonempty := by
    intro j hj
    refine ⟨orbit ⟨j + 1, Nat.lt_succ_of_lt hj⟩, Or.inr rfl, Or.inl rfl⟩
  have hU := hchain r A hA_diam hA_conn
  have hx_mem : x ∈ ⋃ j, A j := by
    refine mem_iUnion.mpr ⟨⟨0, by omega⟩, Or.inl ?_⟩
    exact horb_zero.symm
  have hend_mem : orbit ⟨k, Nat.lt_succ_self k⟩ ∈ ⋃ j, A j := by
    refine mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
    have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨k - 1 + 1, by omega⟩ :=
      Fin.ext (by show k = k - 1 + 1; omega)
    exact congrArg orbit hfin
  exact hU x hx_mem (orbit ⟨k, Nat.lt_succ_self k⟩) hend_mem

end GlobalIsotopyControl

/-! ### Part 2: Chart-Lifting Across Arbitrary `OpenPartialHomeomorph M (Euc n)` -/

section ChartLifting

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
/-- For any chart `e : OpenPartialHomeomorph M (Euc n)`, the restriction
`e.symm ∘ Subtype.val : e.target → M` is an open embedding! -/
lemma isOpenEmbedding_chart_symm_restrict (e : OpenPartialHomeomorph M (Euc n)) :
    Topology.IsOpenEmbedding (fun z : e.target => e.symm z.1) := by
  have hcont : Continuous (fun z : e.target => e.symm z.1) :=
    e.continuousOn_symm.comp_continuous continuous_subtype_val fun z => z.2
  have hinj : Function.Injective (fun z : e.target => e.symm z.1) := fun z₁ z₂ h => by
    apply Subtype.ext
    have h1 := e.right_inv z₁.2
    have h2 := e.right_inv z₂.2
    have h' : e.symm z₁.1 = e.symm z₂.1 := h
    rw [← h1, ← h2, h']
  have hopen : IsOpenMap (fun z : e.target => e.symm z.1) := by
    intro s hs
    rcases isOpen_induced_iff.mp hs with ⟨V, hV_open, rfl⟩
    have himg : (fun z : e.target => e.symm z.1) '' ((Subtype.val : e.target → Euc n) ⁻¹' V) =
        e.source ∩ e ⁻¹' (e.target ∩ V) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, hxV, rfl⟩
        refine ⟨e.map_target hx, ?_, ?_⟩
        · rwa [e.right_inv hx]
        · rwa [e.right_inv hx]
      · rintro ⟨hy, hyT, hyV⟩
        refine ⟨⟨e y, hyT⟩, hyV, e.left_inv hy⟩
    rw [himg]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source (e.open_target.inter hV_open)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- Restrict a Euclidean homeomorphism `g : Euc n ≃ₜ Euc n` supported inside `K ⊆ e.target`
to a self-homeomorphism of the subtype `e.target`. -/
def restrictHomeoToChartTarget (e : OpenPartialHomeomorph M (Euc n))
    (g : Euc n ≃ₜ Euc n) {K : Set (Euc n)} (hK : K ⊆ e.target)
    (hfix : ∀ x ∉ K, g x = x) :
    e.target ≃ₜ e.target := by
  have hfix_symm : ∀ x ∉ K, g.symm x = x := fun x hx => by
    calc g.symm x = g.symm (g x) := by rw [hfix x hx]
      _ = x := g.symm_apply_apply x
  have hmem_fwd : ∀ z : e.target, g z.1 ∈ e.target := fun z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : g z.1 ∉ K := fun h => hnot (hK h)
      have heq := hfix_symm (g z.1) hnotK
      rw [g.symm_apply_apply] at heq
      exact hnot (heq ▸ z.2)
    · rw [hfix z.1 hz]; exact z.2
  have hmem_bwd : ∀ z : e.target, g.symm z.1 ∈ e.target := fun z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : g.symm z.1 ∉ K := fun h => hnot (hK h)
      have heq := hfix (g.symm z.1) hnotK
      rw [g.apply_symm_apply] at heq
      exact hnot (heq ▸ z.2)
    · rw [hfix_symm z.1 hz]; exact z.2
  exact
    { toFun := fun z => ⟨g z.1, hmem_fwd z⟩
      invFun := fun z => ⟨g.symm z.1, hmem_bwd z⟩
      left_inv := fun z => Subtype.ext (g.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (g.apply_symm_apply z.1)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk hmem_fwd
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_bwd }

private lemma isCompact_preimage_subtypeVal_of_subset
    {E : Type*} [TopologicalSpace E] {T K : Set E} (hKT : K ⊆ T) (hKc : IsCompact K) :
    IsCompact ((Subtype.val : T → E) ⁻¹' K) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : T → E) '' ((Subtype.val : T → E) ⁻¹' K) = K := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, hKT hx⟩, hx, rfl⟩
  rwa [himg]

/-- Lift a compactly supported `AmbientIsotopy n U` with `U ⊆ e.target` directly across ANY
chart `e : OpenPartialHomeomorph M (Euc n)` to a `GlobalIsotopy M` fixing `(e.symm '' U)ᶜ`
pointwise for all `t ∈ [0, 1]`! -/
def extendIsotopyOfChart (e : OpenPartialHomeomorph M (Euc n))
    {U : Set (Euc n)} (hU : U ⊆ e.target) (A : AmbientIsotopy n U) :
    GlobalIsotopy M := by
  classical
  let K : Set (Euc n) := A.exists_compact_support.choose
  have hKU : K ⊆ U := A.exists_compact_support.choose_spec.1
  have hKT : K ⊆ e.target := hKU.trans hU
  have hKc : IsCompact K := A.exists_compact_support.choose_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.homeo t x = x := A.exists_compact_support.choose_spec.2.2
  have hKfix_symm : ∀ t x, x ∉ K → (A.homeo t).symm x = x := fun t x hx => by
    calc (A.homeo t).symm x = (A.homeo t).symm (A.homeo t x) := by rw [hKfix t x hx]
      _ = x := (A.homeo t).symm_apply_apply x
  let φ : e.target → M := fun z => e.symm z.1
  have hφ : Topology.IsOpenEmbedding φ := isOpenEmbedding_chart_symm_restrict e
  let K' : Set e.target := (Subtype.val : e.target → Euc n) ⁻¹' K
  have hK'c : IsCompact K' := isCompact_preimage_subtypeVal_of_subset hKT hKc
  let g_fwd : unitInterval → (e.target ≃ₜ e.target) := fun t =>
    restrictHomeoToChartTarget e (A.homeo t.1) hKT (hKfix t.1)
  have hg_fix : ∀ (t : unitInterval) (z : e.target), z ∉ K' → g_fwd t z = z := fun t z hz =>
    Subtype.ext (hKfix t.1 z.1 hz)
  have hg_fix_symm : ∀ (t : unitInterval) (z : e.target), z ∉ K' → (g_fwd t).symm z = z :=
    fun t z hz => Subtype.ext (hKfix_symm t.1 z.1 hz)
  let h : unitInterval → (M ≃ₜ M) := fun t =>
    extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
  have hcont_joint : ∀ (g : unitInterval → (e.target ≃ₜ e.target))
      (hg_cont : Continuous (fun p : unitInterval × e.target => g p.1 p.2))
      (hgf : ∀ t z, z ∉ K' → g t z = z),
      Continuous (fun p : unitInterval × M =>
        extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) := by
    intro g hg_cont hgf
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ Set.range φ
    · rcases hy with ⟨z, rfl⟩
      let eR : e.target ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
      have heR_eq : ∀ w : Set.range φ, φ (eR.symm w) = w.1 := fun w => by
        rw [← hφ.isEmbedding.toHomeomorph_apply_coe (eR.symm w)]
        exact congrArg Subtype.val (eR.apply_symm_apply w)
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ Set.range φ) :=
        isOpen_univ.prod hφ.isOpen_range
      have hcontOn : ContinuousOn
          (fun p : unitInterval × M =>
            extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2)
          ((Set.univ : Set unitInterval) ×ˢ Set.range φ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
            φ (g q.1.1 (eR.symm ⟨q.1.2, q.2.2⟩))) := by
          have h1 : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
              (q.1.1, eR.symm ⟨q.1.2, q.2.2⟩)) :=
            (continuous_fst.comp continuous_subtype_val).prodMk
              (eR.symm.continuous.comp
                (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.2))
          exact hφ.continuous.comp (hg_cont.comp h1)
        refine hcomp.congr fun q => ?_
        have hq_eq : q.1.2 = φ (eR.symm ⟨q.1.2, q.2.2⟩) := (heR_eq ⟨q.1.2, q.2.2⟩).symm
        change φ (g q.1.1 (eR.symm ⟨q.1.2, q.2.2⟩)) =
          extendHomeoOfOpenEmbedding hφ (g q.1.1) hK'c (hgf q.1.1) q.1.2
        exact (extendHomeoOfOpenEmbedding_apply_chart hφ (g q.1.1) hK'c (hgf q.1.1)
          (eR.symm ⟨q.1.2, q.2.2⟩)).symm.trans (congrArg _ hq_eq.symm)
      exact hcontOn.continuousAt (hopen.mem_nhds ⟨trivial, ⟨z, rfl⟩⟩)
    · have hclosed : IsClosed (φ '' K') := (hK'c.image hφ.continuous).isClosed
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (φ '' K')ᶜ) :=
        isOpen_univ.prod hclosed.isOpen_compl
      have hy_compl : y ∈ (φ '' K')ᶜ := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
      have hev : (fun p : unitInterval × M =>
            extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × M => p.2) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, hy_compl⟩) fun p hp => ?_
        exact extendHomeoOfOpenEmbedding_apply_outside hφ (g p.1) hK'c (hgf p.1) hp.2
      exact continuous_snd.continuousAt.congr hev.symm
  refine
    { homeo := h
      homeo_zero := by
        ext y
        change extendHomeoOfOpenEmbedding hφ (g_fwd 0) hK'c (hg_fix 0) y = y
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨z, rfl⟩
          rw [extendHomeoOfOpenEmbedding_apply_chart]
          have h0 : g_fwd 0 z = z := Subtype.ext (by change A.homeo 0 z.1 = z.1; rw [A.homeo_zero]; rfl)
          rw [h0]
        · exact extendHomeoOfOpenEmbedding_apply_outside hφ (g_fwd 0) hK'c (hg_fix 0)
            (fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩)
      continuous_fwd := hcont_joint g_fwd
        (Continuous.subtype_mk
          (A.continuous_apply.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))) _)
        hg_fix
      continuous_bwd := by
        have hsymm_eq : ∀ t : unitInterval, (h t).symm =
            extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) := by
          intro t
          ext y
          apply (h t).injective
          rw [(h t).apply_symm_apply]
          by_cases hy : y ∈ Set.range φ
          · rcases hy with ⟨z, rfl⟩
            symm
            change extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) (φ z)) = φ z
            rw [extendHomeoOfOpenEmbedding_apply_chart, extendHomeoOfOpenEmbedding_apply_chart,
              (g_fwd t).apply_symm_apply]
          · have hnot : y ∉ φ '' K' := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
            symm
            change extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) y) = y
            rw [extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot,
              extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot]
        have hfun : (fun p : unitInterval × M => (h p.1).symm p.2) =
            (fun p : unitInterval × M =>
              extendHomeoOfOpenEmbedding hφ (g_fwd p.1).symm hK'c (hg_fix_symm p.1) p.2) := by
          funext p; rw [hsymm_eq p.1]
        rw [hfun]
        exact hcont_joint (fun t => (g_fwd t).symm)
          (Continuous.subtype_mk
            (A.continuous_symm_apply.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk
                (continuous_subtype_val.comp continuous_snd))) _)
          hg_fix_symm }

lemma extendIsotopyOfChart_apply_chart (e : OpenPartialHomeomorph M (Euc n))
    {U : Set (Euc n)} (hU : U ⊆ e.target) (A : AmbientIsotopy n U)
    (t : unitInterval) {x : Euc n} (hx : x ∈ e.target) :
    (extendIsotopyOfChart e hU A).homeo t (e.symm x) = e.symm (A.homeo t.1 x) := by
  let K' : Set e.target := (Subtype.val : e.target → Euc n) ⁻¹' A.exists_compact_support.choose
  have hKT : A.exists_compact_support.choose ⊆ e.target :=
    A.exists_compact_support.choose_spec.1.trans hU
  have hK'c : IsCompact K' :=
    isCompact_preimage_subtypeVal_of_subset hKT A.exists_compact_support.choose_spec.2.1
  have hfix' : ∀ z : e.target, z ∉ K' →
      restrictHomeoToChartTarget e (A.homeo t.1) hKT
        (A.exists_compact_support.choose_spec.2.2 t.1) z = z :=
    fun z hz => Subtype.ext (A.exists_compact_support.choose_spec.2.2 t.1 z.1 hz)
  exact extendHomeoOfOpenEmbedding_apply_chart (isOpenEmbedding_chart_symm_restrict e)
    (restrictHomeoToChartTarget e (A.homeo t.1) hKT (A.exists_compact_support.choose_spec.2.2 t.1))
    hK'c hfix' ⟨x, hx⟩

lemma extendIsotopyOfChart_apply_source (e : OpenPartialHomeomorph M (Euc n))
    {U : Set (Euc n)} (hU : U ⊆ e.target) (A : AmbientIsotopy n U)
    (t : unitInterval) {y : M} (hy : y ∈ e.source) :
    (extendIsotopyOfChart e hU A).homeo t y = e.symm (A.homeo t.1 (e y)) := by
  have heq : y = e.symm (e y) := (e.left_inv hy).symm
  conv_lhs => rw [heq]
  exact extendIsotopyOfChart_apply_chart e hU A t (e.map_source hy)

lemma extendIsotopyOfChart_apply_outside (e : OpenPartialHomeomorph M (Euc n))
    {U : Set (Euc n)} (hU : U ⊆ e.target) (A : AmbientIsotopy n U)
    (t : unitInterval) {y : M} (hy : y ∉ e.symm '' U) :
    (extendIsotopyOfChart e hU A).homeo t y = y := by
  let K' : Set e.target := (Subtype.val : e.target → Euc n) ⁻¹' A.exists_compact_support.choose
  have hKU : A.exists_compact_support.choose ⊆ U := A.exists_compact_support.choose_spec.1
  have hKT : A.exists_compact_support.choose ⊆ e.target := hKU.trans hU
  have hK'c : IsCompact K' :=
    isCompact_preimage_subtypeVal_of_subset hKT A.exists_compact_support.choose_spec.2.1
  have hfix' : ∀ z : e.target, z ∉ K' →
      restrictHomeoToChartTarget e (A.homeo t.1) hKT
        (A.exists_compact_support.choose_spec.2.2 t.1) z = z :=
    fun z hz => Subtype.ext (A.exists_compact_support.choose_spec.2.2 t.1 z.1 hz)
  refine extendHomeoOfOpenEmbedding_apply_outside (isOpenEmbedding_chart_symm_restrict e)
    (restrictHomeoToChartTarget e (A.homeo t.1) hKT (A.exists_compact_support.choose_spec.2.2 t.1))
    hK'c hfix' ?_
  rintro ⟨z, hzK, rfl⟩
  exact hy ⟨z.1, hKU hzK, rfl⟩

end ChartLifting

/-! ### Part 3: Small Controlled Chart Balls and Manifold Path Point-Pushing -/

section ManifoldPathIsotopy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M]

omit [T2Space M] in
/-- At ANY point `x ∈ M`, any open neighborhood `W ∋ x`, and any continuous control map
`r : M → HalfLine` with `ε : ControlRadius`, there is a positive radius `ρ > 0` for
`e = chartAt (Euc n) x` such that:
1. `Metric.closedBall (e x) ρ ⊆ e.target`,
2. `e.symm '' Metric.ball (e x) ρ ⊆ W`, and
3. `HasControlDiameter r ε (e.symm '' Metric.ball (e x) ρ)`! -/
theorem exists_small_chart_ball_at
    (r : M → HalfLine) (hr : Continuous r) (ε : ControlRadius)
    (x : M) {W : Set M} (hW : IsOpen W) (hxW : x ∈ W) :
    let e := chartAt (Euc n) x
    ∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall (e x) ρ ⊆ e.target ∧
      e.symm '' Metric.ball (e x) ρ ⊆ W ∧
      HasControlDiameter r ε (e.symm '' Metric.ball (e x) ρ) := by
  let e := chartAt (Euc n) x
  have hxs : x ∈ e.source := mem_chart_source (Euc n) x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hεpos : 0 < ε (r x) := ε.pos (r x)
  have hV₁ : IsOpen {y : M | dist (r y) (r x) < ε (r x) / 4} :=
    isOpen_lt (hr.dist continuous_const) continuous_const
  have hV₂ : IsOpen {y : M | ε (r x) / 2 < ε (r y)} :=
    isOpen_lt continuous_const (ε.continuous_toFun.comp hr)
  let V : Set M := W ∩ e.source ∩ {y : M | dist (r y) (r x) < ε (r x) / 4} ∩
    {y : M | ε (r x) / 2 < ε (r y)}
  have hV_open : IsOpen V := ((hW.inter e.open_source).inter hV₁).inter hV₂
  have hxV : x ∈ V := by
    refine ⟨⟨⟨hxW, hxs⟩, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq, dist_self]; linarith
    · simp only [mem_ofPred_eq]; linarith
  have hV_target_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hxt_mem : e x ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨hxt, by simpa [e.left_inv hxs] using hxV⟩
  rcases Metric.isOpen_iff.mp hV_target_open (e x) hxt_mem with ⟨ρ₀, hρ₀_pos, hball⟩
  refine ⟨ρ₀ / 2, by linarith, ?_, ?_, ?_⟩
  · intro z hz
    have hz_ball : z ∈ Metric.ball (e x) ρ₀ := by
      rw [Metric.mem_ball]
      have := Metric.mem_closedBall.mp hz
      linarith
    exact (hball hz_ball).1
  · rintro _ ⟨z, hz, rfl⟩
    have hz_ball : z ∈ Metric.ball (e x) ρ₀ :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hball hz_ball).2.1.1.1
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have h1 := (hball (Metric.ball_subset_ball (by linarith) hz₁)).2
    have h2 := (hball (Metric.ball_subset_ball (by linarith) hz₂)).2
    have hd1 : dist (r (e.symm z₁)) (r x) < ε (r x) / 4 := h1.1.2
    have hd2 : dist (r (e.symm z₂)) (r x) < ε (r x) / 4 := h2.1.2
    have hε1 : ε (r x) / 2 < ε (r (e.symm z₁)) := h1.2
    have htri : dist (r (e.symm z₁)) (r (e.symm z₂)) ≤
        dist (r (e.symm z₁)) (r x) + dist (r (e.symm z₂)) (r x) := by
      simpa [dist_comm (r (e.symm z₂)) (r x)] using
        dist_triangle (r (e.symm z₁)) (r x) (r (e.symm z₂))
    linarith

/-- Inside ANY Euclidean open ball `Metric.ball c ρ`, ANY point `a ∈ ball c ρ` can be pushed to
ANY point `b ∈ ball c ρ` by a compactly supported `AmbientIsotopy n (Metric.ball c ρ)`. -/
theorem exists_ball_point_push {c : Euc n} {ρ : ℝ} {a b : Euc n}
    (ha : a ∈ Metric.ball c ρ) (hb : b ∈ Metric.ball c ρ) :
    ∃ H : AmbientIsotopy n (Metric.ball c ρ), H.homeo 1 a = b := by
  let γ : ℝ → Euc n := fun t => (1 - t) • a + t • b
  have hγ_smooth : ContDiff ℝ 1 γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball c ρ := fun t ht =>
    (convex_ball c ρ) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨H, hH⟩ := exists_point_push_isotopy Metric.isOpen_ball hγ_smooth hγ_ball
  refine ⟨H, ?_⟩
  have h0 : γ 0 = a := by simp [γ]
  have h1 : γ 1 = b := by simp [γ]
  simpa [h0, h1] using hH 1 ⟨zero_le_one, le_rfl⟩

/-- **Global Manifold Path Point-Push Isotopy**:
Along ANY continuous path `α : [0, 1] → M` inside an open subset `W ⊆ M` of a Hausdorff
`ChartedSpace (Euc n) M`, there exists a `GlobalIsotopy M` fixing `Wᶜ` pointwise for all
`t ∈ [0, 1]` such that `F.homeo 1 (α 0) = α 1`! -/
theorem exists_path_isotopy_in_open
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M]
    (α : C(unitInterval, M)) {W : Set M} (hW : IsOpen W)
    (hαW : ∀ t : unitInterval, α t ∈ W) :
    ∃ F : GlobalIsotopy M,
      (∀ t x, x ∉ W → F.homeo t x = x) ∧
      F.homeo 1 (α 0) = α 1 := by
  -- For every `t ∈ [0, 1]`, pick a chart ball `B_t = e_t.symm '' ball (e_t (α t)) ρ_t ⊆ W`
  -- around `α t`; its preimage `α ⁻¹' B_t` is an open neighborhood of `t` in `[0, 1]`.
  have hball_at : ∀ t : unitInterval,
      ∃ (e : OpenPartialHomeomorph M (Euc n)) (ρ : ℝ),
        0 < ρ ∧
        α t ∈ e.source ∧
        Metric.ball (e (α t)) ρ ⊆ e.target ∧
        e.symm '' Metric.ball (e (α t)) ρ ⊆ W := by
    intro t
    let e := chartAt (Euc n) (α t)
    have hs : α t ∈ e.source := mem_chart_source (Euc n) (α t)
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    have hmem : e (α t) ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hs, by simpa [e.left_inv hs] using hαW t⟩
    rcases Metric.isOpen_iff.mp hopen (e (α t)) hmem with ⟨ρ, hρ, hsub⟩
    refine ⟨e, ρ, hρ, hs, fun z hz => (hsub hz).1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  -- By Lebesgue number lemma on compact `[0, 1]`, there exists `N ≥ 1` such that every subinterval
  -- `[k/N, (k+1)/N]` maps into a SINGLE chart ball `e.symm '' ball (e (α t)) ρ ⊆ W`!
  let Ucov : unitInterval → Set unitInterval := fun t =>
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    α ⁻¹' (e.symm '' Metric.ball (e (α t)) ρ)
  have hUcov_open : ∀ t : unitInterval, IsOpen (Ucov t) := by
    intro t
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    have hsubT : Metric.ball (e (α t)) ρ ⊆ e.target := (hball_at t).choose_spec.choose_spec.2.2.1
    have himg_open : IsOpen (e.symm '' Metric.ball (e (α t)) ρ) := by
      have heq : e.symm '' Metric.ball (e (α t)) ρ =
          e.source ∩ e ⁻¹' Metric.ball (e (α t)) ρ := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨e.map_target (hsubT hz), by simpa [e.right_inv (hsubT hz)] using hz⟩
        · rintro ⟨hy, hyb⟩
          exact ⟨e y, hyb, e.left_inv hy⟩
      rw [heq]
      exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    exact himg_open.preimage α.continuous
  have hUcov_mem : ∀ t : unitInterval, t ∈ Ucov t := by
    intro t
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    have hρ : 0 < ρ := (hball_at t).choose_spec.choose_spec.1
    have hs : α t ∈ e.source := (hball_at t).choose_spec.choose_spec.2.1
    exact ⟨e (α t), Metric.mem_ball_self hρ, e.left_inv hs⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUcov_open
    (fun t _ => mem_iUnion.mpr ⟨t, hUcov_mem t⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hNeq : N = 0 := by omega
    rw [hNeq, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ_pos]
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN']
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Helper: push `α t₁` to `α t₂` whenever both lie in one chart ball inside `W`!
  have hsingle_step : ∀ (t₁ t₂ : unitInterval), dist t₁ t₂ < δ →
      ∃ F : GlobalIsotopy M,
        (∀ t x, x ∉ W → F.homeo t x = x) ∧
        F.homeo 1 (α t₁) = α t₂ := by
    intro t₁ t₂ hdist
    obtain ⟨t₀, ht₀⟩ := hleb t₁ trivial
    have h1_mem : t₁ ∈ Ucov t₀ := ht₀ (Metric.mem_ball_self hδ_pos)
    have h2_mem : t₂ ∈ Ucov t₀ := ht₀ (by rw [Metric.mem_ball, dist_comm]; exact hdist)
    let e := (hball_at t₀).choose
    let ρ := (hball_at t₀).choose_spec.choose
    have hsubT : Metric.ball (e (α t₀)) ρ ⊆ e.target :=
      (hball_at t₀).choose_spec.choose_spec.2.2.1
    have hsubW : e.symm '' Metric.ball (e (α t₀)) ρ ⊆ W :=
      (hball_at t₀).choose_spec.choose_spec.2.2.2
    rcases h1_mem with ⟨a, ha_ball, ha_eq⟩
    rcases h2_mem with ⟨b, hb_ball, hb_eq⟩
    obtain ⟨H, hH⟩ := exists_ball_point_push ha_ball hb_ball
    let F : GlobalIsotopy M := extendIsotopyOfChart e hsubT H
    refine ⟨F, ?_, ?_⟩
    · intro t x hxW
      exact extendIsotopyOfChart_apply_outside e hsubT H t fun hxB => hxW (hsubW hxB)
    · rw [← ha_eq, ← hb_eq]
      have hch := extendIsotopyOfChart_apply_chart e hsubT H 1 (hsubT ha_ball)
      change (extendIsotopyOfChart e hsubT H).homeo 1 (e.symm a) = e.symm b
      rw [hch]
      change e.symm (H.homeo 1 a) = e.symm b
      rw [hH]
  -- Induction along the grid `k / N` (`k = 0, 1, ..., N`)!
  let pt : (k : ℕ) → k ≤ N → unitInterval := fun k hk =>
    ⟨(k : ℝ) / (N : ℝ),
      div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
      (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hk)⟩
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ F : GlobalIsotopy M,
        (∀ t x, x ∉ W → F.homeo t x = x) ∧
        F.homeo 1 (α (pt 0 (Nat.zero_le N))) = α (pt k hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨GlobalIsotopy.refl M, fun _ _ _ => rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨F₁, hF₁_fix, hF₁_eq⟩ := ih (Nat.le_of_succ_le hk)
      have hdist : dist (pt k (Nat.le_of_succ_le hk)) (pt (k + 1) hk) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hdiff : (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
          push_cast; ring
        rw [hdiff, abs_neg, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN_pos))]
        exact hstep_lt
      obtain ⟨F₂, hF₂_fix, hF₂_eq⟩ := hsingle_step (pt k (Nat.le_of_succ_le hk)) (pt (k + 1) hk) hdist
      refine ⟨F₂.comp F₁, fun t x hx => F₂.comp_fixed_outside F₁ hF₁_fix hF₂_fix t hx, ?_⟩
      rw [GlobalIsotopy.comp_apply, hF₁_eq, hF₂_eq]
  obtain ⟨F, hF_fix, hF_eq⟩ := hind N le_rfl
  have hpt0 : pt 0 (Nat.zero_le N) = 0 := Subtype.ext (by simp [pt])
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hptN : pt N le_rfl = 1 :=
    Subtype.ext (by simp [pt, div_self hN_ne])
  rw [hpt0, hptN] at hF_eq
  exact ⟨F, hF_fix, hF_eq⟩

/-- Controlled version of `exists_path_isotopy_in_open`: if the open neighborhood `W` of the path
`α` has `r`-diameter `< ε`, the resulting `GlobalIsotopy M` automatically has `< ε` control tracks
everywhere on `M`! -/
theorem exists_controlled_path_isotopy
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M]
    (r : M → HalfLine) (ε : ControlRadius)
    (α : C(unitInterval, M)) {W : Set M} (hW : IsOpen W)
    (hαW : ∀ t : unitInterval, α t ∈ W)
    (hW_small : HasControlDiameter r ε W) :
    ∃ F : GlobalIsotopy M,
      (∀ t x, x ∉ W → F.homeo t x = x) ∧
      F.HasControlTracks r ε ∧
      F.homeo 1 (α 0) = α 1 := by
  obtain ⟨F, hfix, heq⟩ := exists_path_isotopy_in_open (n := n) α hW hαW
  exact ⟨F, hfix, hasControlTracks_of_support_small F hfix hW_small, heq⟩

end ManifoldPathIsotopy

/-! ### Part 4: Controlled 4D Finger & Whitney Moves Lifted to Smooth 4-Manifolds -/

section ControlledFourManifoldMoves

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Controlled 4D Finger Move Isotopy on a 4-Manifold**:
Given an open embedding `φ : Euc 4 ↪ M` whose `ball 0 4` image has `r`-diameter `< ε`, and two
subsets `S₁, S₂ ⊆ M` matching `(modelSheetA, modelSheetB)` inside `U = φ '' ball 0 4`, there is a
`GlobalIsotopy M` fixing `Uᶜ` pointwise with `< ε` control tracks pushing `S₁` across `S₂` to
introduce exactly two opposite-sign transverse intersection points `{φ fingerPosPt, φ fingerNegPt}`! -/
theorem exists_controlled_finger_isotopy_4d
    (r : M → HalfLine) (ε : ControlRadius)
    {φ : Euc 4 → M} (hφ : Topology.IsOpenEmbedding φ)
    {S₁ S₂ : Set M}
    (hS₁ : S₁ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetA ∩ Metric.ball (0 : Euc 4) 4))
    (hS₂ : S₂ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hsmall : HasControlDiameter r ε (φ '' Metric.ball (0 : Euc 4) 4)) :
    ∃ F : GlobalIsotopy M,
      (∀ t y, y ∉ φ '' Metric.ball (0 : Euc 4) 4 → F.homeo t y = y) ∧
      F.HasControlTracks r ε ∧
      (F.homeo 1 '' S₁) ∩ S₂ = (S₁ ∩ S₂) ∪ {φ fingerPosPt, φ fingerNegPt} := by
  let U : Set M := φ '' Metric.ball (0 : Euc 4) 4
  let F : GlobalIsotopy M := extendIsotopyOfOpenEmbedding hφ fingerIsotopy
  have hfix : ∀ t y, y ∉ U → F.homeo t y = y :=
    fun t y hy => extendIsotopyOfOpenEmbedding_apply_outside hφ fingerIsotopy t hy
  have htracks : F.HasControlTracks r ε :=
    hasControlTracks_of_support_small F hfix hsmall
  -- Check that `fingerIsotopy.homeo 1` maps `ball 0 4` onto itself!
  obtain ⟨K, hKU, _, hKfix⟩ := fingerIsotopy.exists_compact_support
  have hg_ball : ∀ x : Euc 4,
      fingerIsotopy.homeo 1 x ∈ Metric.ball (0 : Euc 4) 4 ↔ x ∈ Metric.ball (0 : Euc 4) 4 := by
    intro x
    by_cases hxK : x ∈ K
    · constructor
      · intro _; exact hKU hxK
      · intro _
        by_contra hnot
        have hnotK : fingerIsotopy.homeo 1 x ∉ K := fun h => hnot (hKU h)
        have hsymm : (fingerIsotopy.homeo 1).symm (fingerIsotopy.homeo 1 x) =
            fingerIsotopy.homeo 1 x := by
          have := hKfix 1 (fingerIsotopy.homeo 1 x) hnotK
          calc (fingerIsotopy.homeo 1).symm (fingerIsotopy.homeo 1 x)
              = (fingerIsotopy.homeo 1).symm (fingerIsotopy.homeo 1 (fingerIsotopy.homeo 1 x)) := by
                  rw [this]
            _ = fingerIsotopy.homeo 1 x := (fingerIsotopy.homeo 1).symm_apply_apply _
        rw [(fingerIsotopy.homeo 1).symm_apply_apply] at hsymm
        exact hnot (hsymm ▸ hKU hxK)
    · rw [hKfix 1 x hxK]
  have hF1_U : ∀ y, F.homeo 1 y ∈ U ↔ y ∈ U := F.mem_support_iff hfix 1
  have hpos_ball : fingerPosPt ∈ Metric.ball (0 : Euc 4) 4 :=
    modelWhitneyDisc_subset_ball fingerPosPt_mem_whitneyDisc
  have hneg_ball : fingerNegPt ∈ Metric.ball (0 : Euc 4) 4 :=
    modelWhitneyDisc_subset_ball fingerNegPt_mem_whitneyDisc
  refine ⟨F, hfix, htracks, ?_⟩
  ext y
  by_cases hyU : y ∈ U
  · rcases hyU with ⟨x, hxB, rfl⟩
    have hdisj_AB : Disjoint modelSheetA modelSheetB := model_finger_move_4d.1
    have hnot_old : φ x ∉ S₁ ∩ S₂ := by
      rintro ⟨h1, h2⟩
      have h1' : φ x ∈ φ '' (modelSheetA ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₁]; exact ⟨h1, ⟨x, hxB, rfl⟩⟩
      have h2' : φ x ∈ φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₂]; exact ⟨h2, ⟨x, hxB, rfl⟩⟩
      rcases h1' with ⟨x₁, ⟨hA₁, _⟩, hx₁⟩
      rcases h2' with ⟨x₂, ⟨hB₂, _⟩, hx₂⟩
      have e1 : x₁ = x := hφ.injective hx₁
      have e2 : x₂ = x := hφ.injective hx₂
      exact Set.disjoint_left.mp hdisj_AB (e1 ▸ hA₁) (e2 ▸ hB₂)
    constructor
    · rintro ⟨⟨z, hzS₁, hzEq⟩, hyS₂⟩
      have hzU : z ∈ U := (hF1_U z).mp (hzEq ▸ ⟨x, hxB, rfl⟩)
      have hz' : z ∈ φ '' (modelSheetA ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₁]; exact ⟨hzS₁, hzU⟩
      rcases hz' with ⟨u, ⟨huA, huB⟩, rfl⟩
      have hx_eq : fingerIsotopy.homeo 1 u = x := by
        have := extendIsotopyOfOpenEmbedding_apply_chart hφ fingerIsotopy 1 u
        exact hφ.injective (this.symm.trans hzEq)
      have hy' : φ x ∈ φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₂]; exact ⟨hyS₂, ⟨x, hxB, rfl⟩⟩
      rcases hy' with ⟨v, ⟨hvB, _⟩, hvEq⟩
      have hxB_mem : x ∈ modelSheetB := (hφ.injective hvEq) ▸ hvB
      have hxA'_mem : x ∈ fingerIsotopy.homeo 1 '' modelSheetA := ⟨u, huA, hx_eq⟩
      have hpair : x ∈ ({fingerPosPt, fingerNegPt} : Set (Euc 4)) := by
        rw [← modelSheetA'_inter_B]
        exact ⟨hxA'_mem, hxB_mem⟩
      rcases hpair with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (hold | hpt)
      · exact False.elim (hnot_old hold)
      · have hx_in_inter : x ∈ (fingerIsotopy.homeo 1 '' modelSheetA) ∩ modelSheetB := by
          rw [show (fingerIsotopy.homeo 1 '' modelSheetA) ∩ modelSheetB = {fingerPosPt, fingerNegPt}
              from modelSheetA'_inter_B]
          rcases hpt with heq | heq
          · exact Or.inl (hφ.injective heq)
          · exact Or.inr (hφ.injective heq)
        rcases hx_in_inter.1 with ⟨u, huA, huEq⟩
        have huB : u ∈ Metric.ball (0 : Euc 4) 4 := (hg_ball u).mp (huEq ▸ hxB)
        have huS₁ : φ u ∈ S₁ := by
          have : φ u ∈ S₁ ∩ U := by rw [hS₁]; exact ⟨u, ⟨huA, huB⟩, rfl⟩
          exact this.1
        have hxS₂ : φ x ∈ S₂ := by
          have : φ x ∈ S₂ ∩ U := by rw [hS₂]; exact ⟨x, ⟨hx_in_inter.2, hxB⟩, rfl⟩
          exact this.1
        refine ⟨⟨φ u, huS₁, ?_⟩, hxS₂⟩
        rw [extendIsotopyOfOpenEmbedding_apply_chart]
        change φ (fingerIsotopy.homeo 1 u) = φ x
        rw [huEq]
  · -- Outside `U`, `F.homeo 1` is identity and `y ∉ {φ fingerPosPt, φ fingerNegPt}`!
    have hnot_pos : y ≠ φ fingerPosPt := fun h => hyU (h ▸ ⟨fingerPosPt, hpos_ball, rfl⟩)
    have hnot_neg : y ≠ φ fingerNegPt := fun h => hyU (h ▸ ⟨fingerNegPt, hneg_ball, rfl⟩)
    constructor
    · rintro ⟨⟨z, hzS₁, hzEq⟩, hyS₂⟩
      have hzU : z ∉ U := fun h => hyU (hzEq ▸ (hF1_U z).mpr h)
      rw [hfix 1 z hzU] at hzEq
      subst hzEq
      exact Or.inl ⟨hzS₁, hyS₂⟩
    · rintro (⟨hyS₁, hyS₂⟩ | hpt)
      · exact ⟨⟨y, hyS₁, hfix 1 y hyU⟩, hyS₂⟩
      · rcases hpt with h | h
        · exact False.elim (hnot_pos h)
        · exact False.elim (hnot_neg h)

/-- **Controlled 4D Whitney Move Isotopy on a 4-Manifold**:
Given an open embedding `φ : Euc 4 ↪ M` whose `ball 0 4` image has `r`-diameter `< ε` and maps
`(modelSheetA', modelSheetB)` to `(S₁ ∩ U, S₂ ∩ U)`, there exists a `GlobalIsotopy M` fixing `Uᶜ`
pointwise with `< ε` control tracks canceling `{φ fingerPosPt, φ fingerNegPt}` from `S₁ ∩ S₂`! -/
theorem exists_controlled_whitney_isotopy_4d
    (r : M → HalfLine) (ε : ControlRadius)
    {φ : Euc 4 → M} (hφ : Topology.IsOpenEmbedding φ)
    {S₁ S₂ : Set M}
    (hS₁ : S₁ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hS₂ : S₂ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hsmall : HasControlDiameter r ε (φ '' Metric.ball (0 : Euc 4) 4)) :
    ∃ F : GlobalIsotopy M,
      (∀ t y, y ∉ φ '' Metric.ball (0 : Euc 4) 4 → F.homeo t y = y) ∧
      F.HasControlTracks r ε ∧
      (F.homeo 1 '' S₁) ∩ S₂ = (S₁ ∩ S₂) \ {φ fingerPosPt, φ fingerNegPt} := by
  let U : Set M := φ '' Metric.ball (0 : Euc 4) 4
  let F : GlobalIsotopy M := extendIsotopyOfOpenEmbedding hφ fingerIsotopy.inv
  have hfix : ∀ t y, y ∉ U → F.homeo t y = y :=
    fun t y hy => extendIsotopyOfOpenEmbedding_apply_outside hφ fingerIsotopy.inv t hy
  have htracks : F.HasControlTracks r ε :=
    hasControlTracks_of_support_small F hfix hsmall
  have hF1_U : ∀ y, F.homeo 1 y ∈ U ↔ y ∈ U := F.mem_support_iff hfix 1
  have hpos_ball : fingerPosPt ∈ Metric.ball (0 : Euc 4) 4 :=
    modelWhitneyDisc_subset_ball fingerPosPt_mem_whitneyDisc
  have hneg_ball : fingerNegPt ∈ Metric.ball (0 : Euc 4) 4 :=
    modelWhitneyDisc_subset_ball fingerNegPt_mem_whitneyDisc
  refine ⟨F, hfix, htracks, ?_⟩
  ext y
  by_cases hyU : y ∈ U
  · rcases hyU with ⟨x, hxB, rfl⟩
    have hdisj_AB : Disjoint modelSheetA modelSheetB := model_finger_move_4d.1
    constructor
    · rintro ⟨⟨z, hzS₁, hzEq⟩, hyS₂⟩
      have hzU : z ∈ U := (hF1_U z).mp (hzEq ▸ ⟨x, hxB, rfl⟩)
      have hz' : z ∈ φ '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₁]; exact ⟨hzS₁, hzU⟩
      rcases hz' with ⟨u, ⟨huA', huB⟩, rfl⟩
      have hx_eq : (fingerIsotopy.homeo 1).symm u = x := by
        have := extendIsotopyOfOpenEmbedding_apply_chart hφ fingerIsotopy.inv 1 u
        exact hφ.injective (this.symm.trans hzEq)
      have hxA : x ∈ modelSheetA := by
        rcases huA' with ⟨w, hwA, hwEq⟩
        have : w = x := by rw [← hx_eq, ← hwEq, (fingerIsotopy.homeo 1).symm_apply_apply]
        exact this ▸ hwA
      have hy' : φ x ∈ φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₂]; exact ⟨hyS₂, ⟨x, hxB, rfl⟩⟩
      rcases hy' with ⟨v, ⟨hvB, _⟩, hvEq⟩
      have hxB_mem : x ∈ modelSheetB := (hφ.injective hvEq) ▸ hvB
      exact False.elim (Set.disjoint_left.mp hdisj_AB hxA hxB_mem)
    · rintro ⟨⟨hyS₁, hyS₂⟩, hnot_pair⟩
      have h1' : φ x ∈ φ '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₁]; exact ⟨hyS₁, ⟨x, hxB, rfl⟩⟩
      have h2' : φ x ∈ φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
        rw [← hS₂]; exact ⟨hyS₂, ⟨x, hxB, rfl⟩⟩
      rcases h1' with ⟨x₁, ⟨hA₁, _⟩, hx₁⟩
      rcases h2' with ⟨x₂, ⟨hB₂, _⟩, hx₂⟩
      have hx_inter : x ∈ modelSheetA' ∩ modelSheetB :=
        ⟨(hφ.injective hx₁) ▸ hA₁, (hφ.injective hx₂) ▸ hB₂⟩
      rw [modelSheetA'_inter_B] at hx_inter
      rcases hx_inter with rfl | rfl
      · exact False.elim (hnot_pair (Or.inl rfl))
      · exact False.elim (hnot_pair (Or.inr rfl))
  · have hnot_pos : y ≠ φ fingerPosPt := fun h => hyU (h ▸ ⟨fingerPosPt, hpos_ball, rfl⟩)
    have hnot_neg : y ≠ φ fingerNegPt := fun h => hyU (h ▸ ⟨fingerNegPt, hneg_ball, rfl⟩)
    constructor
    · rintro ⟨⟨z, hzS₁, hzEq⟩, hyS₂⟩
      have hzU : z ∉ U := fun h => hyU (hzEq ▸ (hF1_U z).mpr h)
      rw [hfix 1 z hzU] at hzEq
      subst hzEq
      refine ⟨⟨hzS₁, hyS₂⟩, ?_⟩
      rintro (h | h)
      · exact hnot_pos h
      · exact hnot_neg h
    · rintro ⟨⟨hyS₁, hyS₂⟩, _⟩
      exact ⟨⟨y, hyS₁, hfix 1 y hyU⟩, hyS₂⟩

end ControlledFourManifoldMoves

end Poincare4DModern.DiffTop
