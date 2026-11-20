import I4CWitnessModel

/-!
# Witness tail geometry and global `S¹` retraction (`I4CWitnessGeom`)

Given a closed tail `X_init ⊆ W U` with a product chart `Φ : B⁴(0, 5) × [0, 1] ↪ X_init`,
carves `witnessTail Φ := X_init \ (Φ '' witnessD1 ∪ Φ '' witnessN2)` and proves unconditionally:
- `isClosed_witnessTail`, `witnessTail_subset_above`, `exists_deep_witnessTail`,
- `witnessC0_props`: `witnessC0 Φ = frontier (Φ '' witnessN2)` is clopen in `frontier (witnessTail Φ)`
  and contained in `interiorStratum U`,
- `witnessRetMap`: global continuous retraction `witnessTail Φ → S¹` extending `witnessRetVec`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A product chart `B⁴(0, 5) × [0, 1]` embedded in `X_init ⊆ W U` respecting bottom/top/interior strata. -/
structure ProductChartInTail (U : Opens P) (X_init : Set (W U)) where
  toFun : Euclidean4 × unitInterval → W U
  continuous_toFun : ContinuousOn toFun (closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval))
  injOn : InjOn toFun (closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval))
  isOpen_image : IsOpen (toFun '' (ball (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval)))
  inv : W U → Euclidean4 × unitInterval
  continuous_inv : ContinuousOn inv (toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval)))
  left_inv : ∀ q ∈ closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval), inv (toFun q) = q
  subset_tail : toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval)) ⊆ X_init
  bottom_maps : ∀ p ∈ closedBall (0 : Euclidean4) 5, toFun (p, 0) ∈ sideSet U .bottom
  top_maps : ∀ p ∈ closedBall (0 : Euclidean4) 5, toFun (p, 1) ∈ sideSet U .top
  interiorStratum_maps : ∀ p ∈ closedBall (0 : Euclidean4) 5, ∀ t : unitInterval,
    (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 → toFun (p, t) ∈ interiorStratum U

lemma ProductChartInTail.isOpen_image_of_isOpen {X_init : Set (W U)}
    (Φ : ProductChartInTail U X_init) {V : Set (Euclidean4 × unitInterval)}
    (hV_open : IsOpen V) (hV_sub : V ⊆ ball (0 : Euclidean4) 5 ×ˢ univ) :
    IsOpen (Φ.toFun '' V) := by
  let Uimg := Φ.toFun '' (ball (0 : Euclidean4) 5 ×ˢ univ)
  have heq : Φ.toFun '' V = Uimg ∩ Φ.inv ⁻¹' V := by
    ext w; constructor
    · rintro ⟨q, hqV, rfl⟩
      have hqB : q ∈ ball (0 : Euclidean4) 5 ×ˢ univ := hV_sub hqV
      have hqC : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ := ⟨ball_subset_closedBall hqB.1, trivial⟩
      exact ⟨⟨q, hqB, rfl⟩, by change Φ.inv (Φ.toFun q) ∈ V; rw [Φ.left_inv q hqC]; exact hqV⟩
    · rintro ⟨⟨q, hqB, rfl⟩, hinv⟩
      have hqC : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ := ⟨ball_subset_closedBall hqB.1, trivial⟩
      change Φ.inv (Φ.toFun q) ∈ V at hinv
      rw [Φ.left_inv q hqC] at hinv
      exact ⟨q, hinv, rfl⟩
  rw [heq]
  exact (Φ.continuous_inv.mono (image_mono (prod_mono ball_subset_closedBall Subset.rfl))).isOpen_inter_preimage
    Φ.isOpen_image hV_open

lemma ProductChartInTail.isCompact_image_of_isClosed {X_init : Set (W U)}
    (Φ : ProductChartInTail U X_init) {K : Set (Euclidean4 × unitInterval)}
    (hK_cl : IsClosed K) (hK_sub : K ⊆ closedBall (0 : Euclidean4) 5 ×ˢ univ) :
    IsCompact (Φ.toFun '' K) := by
  have hC : IsCompact (closedBall (0 : Euclidean4) 5 ×ˢ (univ : Set unitInterval)) :=
    (isCompact_closedBall (0 : Euclidean4) 5).prod isCompact_univ
  exact (hC.of_isClosed_subset hK_cl hK_sub).image_of_continuousOn (Φ.continuous_toFun.mono hK_sub)

/-- Explicit witness tail `X_bad = X_init \ (Φ '' D₁ ∪ Φ '' N₂)`. -/
def witnessTail {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) : Set (W U) :=
  X_init \ (Φ.toFun '' witnessD1 ∪ Φ.toFun '' witnessN2)

/-- Clopen interior frontier component `C₀ = frontier (Φ '' N₂)` of `witnessTail`. -/
def witnessC0 {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) : Set (W U) :=
  frontier (Φ.toFun '' witnessN2)

lemma witnessD1Cl_sub_ball5 : witnessD1Cl ⊆ ball (0 : Euclidean4) 5 ×ˢ univ := fun q hq =>
  ⟨by rw [mem_ball_zero_iff]; linarith [witnessD1Cl_norm_lt_three hq], trivial⟩

lemma witnessN2Cl_sub_ball5 : witnessN2Cl ⊆ ball (0 : Euclidean4) 5 ×ˢ univ := fun q hq =>
  ⟨by rw [mem_ball_zero_iff]; linarith [(witnessN2Cl_bounds hq).2.1], trivial⟩

lemma isOpen_image_witnessD1 {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    IsOpen (Φ.toFun '' witnessD1) :=
  Φ.isOpen_image_of_isOpen isOpen_witnessD1 (witnessD1_subset_witnessD1Cl.trans witnessD1Cl_sub_ball5)

lemma isOpen_image_witnessN2 {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    IsOpen (Φ.toFun '' witnessN2) :=
  Φ.isOpen_image_of_isOpen isOpen_witnessN2 (witnessN2_subset_witnessN2Cl.trans witnessN2Cl_sub_ball5)

lemma isClosed_witnessTail {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) : IsClosed (witnessTail Φ) :=
  hX.sdiff ((isOpen_image_witnessD1 Φ).union (isOpen_image_witnessN2 Φ))

lemma witnessTail_subset_above (R : OriginalRealization U) {k : ℕ} {X_init : Set (W U)}
    (hab : X_init ⊆ {x | R.inputs.level k < R.function x}) (Φ : ProductChartInTail U X_init) :
    witnessTail Φ ⊆ {x | R.inputs.level k < R.function x} :=
  sdiff_subset.trans hab

lemma exists_deep_witnessTail (R : OriginalRealization U) {h : ℕ} {X_init : Set (W U)}
    (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ X_init) (Φ : ProductChartInTail U X_init) :
    ∃ h', h ≤ h' ∧ {x | R.inputs.level h' ≤ R.function x} ⊆ witnessTail Φ := by
  have hK : IsCompact (Φ.toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ univ)) :=
    Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ) Subset.rfl
  have hcov : Φ.toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ univ) ⊆ ⋃ n, interior (R.exhaustion n) := by
    intro w _
    have hw : w ∈ ⋃ n, R.exhaustion n := R.exhaustion.iUnion_eq.symm ▸ mem_univ w
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨n + 1, R.exhaustion.subset_interior_succ n hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n => interior (R.exhaustion n))
    (fun _ => isOpen_interior) hcov
  let k : ℕ := s.sup id
  have hk : Φ.toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ univ) ⊆ R.exhaustion k := by
    intro w hw
    obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.mp (hs hw)
    exact R.exhaustion.subset (Finset.le_sup (f := id) hn) (interior_subset hwn)
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun j => (R.inputs.lower j).trans (R.inputs.upper j))
  refine ⟨max h (k + 1), le_max_left _ _, fun w hw => ?_⟩
  have hwX : w ∈ X_init := hdeep (le_trans (hmono.monotone (le_max_left h (k + 1))) hw)
  have hnotC : w ∉ Φ.toFun '' (closedBall (0 : Euclidean4) 5 ×ˢ univ) := by
    intro hmem
    have hle : R.function w ≤ R.inputs.level k := by
      have hm : w ∈ R.exhaustion k := hk hmem
      rw [R.exhaustion_eq k] at hm; exact hm
    have hlt : R.inputs.level k < R.inputs.level (max h (k + 1)) :=
      hmono (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right h (k + 1)))
    have hge : R.inputs.level (max h (k + 1)) ≤ R.function w := hw
    linarith
  refine ⟨hwX, ?_⟩
  rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact hnotC ⟨q, ⟨ball_subset_closedBall (witnessD1Cl_sub_ball5 (witnessD1_subset_witnessD1Cl hq)).1, trivial⟩, rfl⟩
  · exact hnotC ⟨q, ⟨ball_subset_closedBall (witnessN2Cl_sub_ball5 (witnessN2_subset_witnessN2Cl hq)).1, trivial⟩, rfl⟩

lemma closure_image_witnessD1_sub {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    closure (Φ.toFun '' witnessD1) ⊆ Φ.toFun '' witnessD1Cl :=
  closure_minimal (image_mono witnessD1_subset_witnessD1Cl)
    (Φ.isCompact_image_of_isClosed isClosed_witnessD1Cl
      (witnessD1Cl_sub_ball5.trans (prod_mono ball_subset_closedBall Subset.rfl))).isClosed

lemma closure_image_witnessN2_sub {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    closure (Φ.toFun '' witnessN2) ⊆ Φ.toFun '' witnessN2Cl :=
  closure_minimal (image_mono witnessN2_subset_witnessN2Cl)
    (Φ.isCompact_image_of_isClosed isClosed_witnessN2Cl
      (witnessN2Cl_sub_ball5.trans (prod_mono ball_subset_closedBall Subset.rfl))).isClosed

/-- `witnessC0 Φ` is clopen in `frontier (witnessTail Φ)` and lies in `interiorStratum U`. -/
theorem witnessC0_props {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) :
    witnessC0 Φ ⊆ frontier (witnessTail Φ) ∧
    IsClopen {x : frontier (witnessTail Φ) | x.val ∈ witnessC0 Φ} ∧
    witnessC0 Φ ⊆ interiorStratum U := by
  let U1 := Φ.toFun '' witnessD1
  let U2 := Φ.toFun '' witnessN2
  have hC0_cl : witnessC0 Φ ⊆ Φ.toFun '' witnessN2Cl :=
    frontier_subset_closure.trans (closure_image_witnessN2_sub Φ)
  have hC0_int : witnessC0 Φ ⊆ interiorStratum U := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := hC0_cl hw
    have hb := witnessN2Cl_bounds hq
    exact Φ.interiorStratum_maps q.1 (by rw [mem_closedBall_zero_iff]; linarith) q.2
      (by linarith) (by linarith)
  have hC0_disj_D1 : Disjoint (witnessC0 Φ) (closure U1) := by
    rw [disjoint_left]; intro w hw2 hw1
    obtain ⟨q2, hq2, rfl⟩ := hC0_cl hw2
    obtain ⟨q1, hq1, heq⟩ := closure_image_witnessD1_sub Φ hw1
    have hqeq : q1 = q2 := Φ.injOn
      ⟨ball_subset_closedBall (witnessD1Cl_sub_ball5 hq1).1, trivial⟩
      ⟨ball_subset_closedBall (witnessN2Cl_sub_ball5 hq2).1, trivial⟩ heq
    exact disjoint_witnessD1Cl_witnessN2Cl.le_bot ⟨hq1, hqeq ▸ hq2⟩
  have hC0_sub_intX : witnessC0 Φ ⊆ interior X_init := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hC0_cl hw
    exact interior_maximal (Φ.subset_tail.trans' (image_mono (prod_mono ball_subset_closedBall Subset.rfl)))
      Φ.isOpen_image ⟨q, witnessN2Cl_sub_ball5 hq, rfl⟩
  have hC0_sub_fr : witnessC0 Φ ⊆ frontier (witnessTail Φ) := by
    intro w hw
    have hw_not_U2 : w ∉ U2 := by dsimp only [U2]; rw [← (isOpen_image_witnessN2 Φ).interior_eq]; exact hw.2
    have hw_not_U1 : w ∉ U1 := fun h => hC0_disj_D1.le_bot ⟨hw, subset_closure h⟩
    have hw_mem : w ∈ witnessTail Φ := ⟨interior_subset (hC0_sub_intX hw), fun h => h.elim hw_not_U1 hw_not_U2⟩
    refine ⟨subset_closure hw_mem, fun hi => ?_⟩
    have hU2_sub : U2 ⊆ (witnessTail Φ)ᶜ := fun z hz hmem => hmem.2 (Or.inr hz)
    have : w ∈ closure (witnessTail Φ)ᶜ := closure_mono hU2_sub hw.1
    rw [closure_compl] at this; exact this hi
  have hC0_clopen : IsClopen {x : frontier (witnessTail Φ) | x.val ∈ witnessC0 Φ} := by
    have h1 : IsClosed {x : frontier (witnessTail Φ) | x.val ∈ witnessC0 Φ} :=
      isClosed_frontier.preimage continuous_subtype_val
    have h2 : IsClosed ({x : frontier (witnessTail Φ) | x.val ∈ witnessC0 Φ}ᶜ) := by
      have heq : ({x : frontier (witnessTail Φ) | x.val ∈ witnessC0 Φ}ᶜ) =
          {x : frontier (witnessTail Φ) | x.val ∈ frontier X_init ∪ closure U1} := by
        ext x; constructor
        · intro hx
          have hx_mem : x.val ∈ witnessTail Φ := (isClosed_witnessTail hX Φ).frontier_subset x.property
          have hnot_clU2 : x.val ∉ closure U2 := fun hcl =>
            hx ⟨hcl, by rw [(isOpen_image_witnessN2 Φ).interior_eq]; exact fun h => hx_mem.2 (Or.inr h)⟩
          by_contra hneither
          have hneither' : x.val ∉ frontier X_init ∧ x.val ∉ closure U1 := by
            exact ⟨fun h => hneither (Or.inl h), fun h => hneither (Or.inr h)⟩
          have hx_intX : x.val ∈ interior X_init := by
            by_contra hni; exact hneither'.1 ⟨subset_closure hx_mem.1, hni⟩
          have hopen : IsOpen (interior X_init ∩ (closure U1)ᶜ ∩ (closure U2)ᶜ) :=
            (isOpen_interior.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
          have hsub : interior X_init ∩ (closure U1)ᶜ ∩ (closure U2)ᶜ ⊆ witnessTail Φ :=
            fun z ⟨⟨hzX, hz1⟩, hz2⟩ => ⟨interior_subset hzX,
              fun h => h.elim (fun h1 => hz1 (subset_closure h1)) (fun h2 => hz2 (subset_closure h2))⟩
          exact x.property.2 (interior_maximal hsub hopen ⟨⟨hx_intX, hneither'.2⟩, hnot_clU2⟩)
        · rintro (hfr | hcl1) hC0
          · exact hfr.2 (hC0_sub_intX hC0)
          · exact hC0_disj_D1.le_bot ⟨hC0, hcl1⟩
      rw [heq]; exact (isClosed_frontier.union isClosed_closure).preimage continuous_subtype_val
    exact ⟨h1, isClosed_compl_iff.mp h2⟩
  exact ⟨hC0_sub_fr, hC0_clopen, hC0_int⟩

/-- Global continuous retraction `witnessTail Φ → S¹` extending `witnessRetVec` by constant `(1, 0)`. -/
def witnessRetMap {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    C(witnessTail Φ, sphere (0 : Disk 2) 1) := by
  let B4Cl : Set (W U) := Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ)
  let B4Op : Set (W U) := Φ.toFun '' (ball (0 : Euclidean4) 4 ×ˢ univ)
  have hB4Cl_sub5 : closedBall (0 : Euclidean4) 4 ×ˢ (univ : Set unitInterval) ⊆
      closedBall (0 : Euclidean4) 5 ×ˢ univ :=
    prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl
  have hB4Op_sub5 : ball (0 : Euclidean4) 4 ×ˢ (univ : Set unitInterval) ⊆
      ball (0 : Euclidean4) 5 ×ˢ univ :=
    prod_mono (ball_subset_ball (by norm_num)) Subset.rfl
  have hB4Cl_closed : IsClosed B4Cl :=
    (Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ) hB4Cl_sub5).isClosed
  have hB4Op_open : IsOpen B4Op := Φ.isOpen_image_of_isOpen (isOpen_ball.prod isOpen_univ) hB4Op_sub5
  have hphi_ge : ∀ x : witnessTail Φ, x.val ∈ B4Cl → 1 ≤ witnessPhi1 (Φ.inv x.val).1 := by
    intro x ⟨q, hq, hqw⟩
    have hq5 : q ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ := hB4Cl_sub5 hq
    rw [← hqw, Φ.left_inv q hq5]
    by_contra hlt; push Not at hlt
    exact x.property.2 (Or.inl ⟨q, hlt, hqw⟩)
  let f : witnessTail Φ → Disk 2 := fun x => if x.val ∈ B4Cl then witnessRetVec (Φ.inv x.val).1 else witnessE0
  have hf_norm : ∀ x, f x ∈ sphere (0 : Disk 2) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm]; dsimp only [f]
    by_cases hx : x.val ∈ B4Cl
    · rw [ite_eq_left hx]; exact witnessRetVec_norm (hphi_ge x hx)
    · rw [ite_eq_right hx]; exact witnessE0_norm
  have hf_cont : Continuous f := by
    let S1 : Set (witnessTail Φ) := {x | x.val ∈ B4Cl}
    let S2 : Set (witnessTail Φ) := {x | x.val ∉ B4Op}
    have hS1_cl : IsClosed S1 := hB4Cl_closed.preimage continuous_subtype_val
    have hS2_cl : IsClosed S2 := hB4Op_open.isClosed_compl.preimage continuous_subtype_val
    have hcov : S1 ∪ S2 = univ := by
      ext x; simp only [mem_union, mem_univ, iff_true, S1, S2, mem_ofPred_eq]
      by_cases h : x.val ∈ B4Op
      · left; exact image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl) h
      · right; exact h
    have h1 : ContinuousOn f S1 := by
      have hinv : ContinuousOn (fun x : witnessTail Φ => (Φ.inv x.val).1) S1 :=
        continuous_fst.comp_continuousOn
          ((Φ.continuous_inv.mono (image_mono hB4Cl_sub5)).comp continuous_subtype_val.continuousOn (fun _ hx => hx))
      have hcomp := continuousOn_witnessRetVec.comp hinv (fun x hx => hphi_ge x hx)
      exact hcomp.congr fun x hx => ite_eq_left hx
    have h2 : ContinuousOn f S2 := continuousOn_const.congr fun x hx => by
      dsimp only [f]; by_cases h1 : x.val ∈ B4Cl
      · rw [ite_eq_left h1]; obtain ⟨q, hq, hqw⟩ := h1
        have hq5 := hB4Cl_sub5 hq; rw [← hqw, Φ.left_inv q hq5]
        have hge4 : 4 ≤ ‖q.1‖ := by
          by_contra hlt; push Not at hlt
          exact hx ⟨q, ⟨by rwa [mem_ball_zero_iff], trivial⟩, hqw⟩
        exact witnessRetVec_eq_e0_of_four_le hge4
      · rw [ite_eq_right h1]
    rw [← continuousOn_univ, ← hcov]
    exact ContinuousOn.union_of_isClosed h1 h2 hS1_cl hS2_cl
  exact ⟨fun x => ⟨f x, hf_norm x⟩, hf_cont.subtype_mk _⟩

end Poincare4D.H1.Handle.I4C
