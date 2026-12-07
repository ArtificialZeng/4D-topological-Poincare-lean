import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_02_ModeIITowerLift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D

/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Part A: Mode-II Stage-1 Child Lift & `K_proj` Helpers
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_03A_Stage1ChildLift4D`)

Provides the complete Mode-II lift and `K_proj` avoidance machinery needed to construct
`S_raw k i₁ : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` in `M2_03B`:
1. **`uniDrv_swapAB_for_factor`**: opaque `S.p1bStep3A_swapAB` factor-swap wrapper.
2. **`uniDrv_stage6_outlet_disj_body5_and_other6`**: proves every Stage-6 outlet circle
   `((dec.stage6 j).outletCircle o).support` lies inside `(dec.stage6 j).interiorSupport` and is
   disjoint from ALL of `dec.body5Support` and EVERY other Stage-6 block `(dec.stage6 j').support`.
3. **`uniDrv_compress_cap7_for_modeII`**: compresses each `(S0.cap7_gp k t).disc` via
   `p1bStep3_cap_compressNormal_into_open` (preserving its attaching collar germ verbatim!) so its
   ENTIRE framing range avoids `K_colL`, foreign `baseCarrier`, `T6.Φ '' dec.body5Support`, and
   every other Stage-6 block `(dec.stage6 j').support`.
4. **`uniDrv_lift_stage1_child_modeII_extCollar`**: lifts the entire 5-stage dual child tower
   `dec.h₁ i₁d` (`Stage 6 → 5 → 4 → 3 → 2 extCollar`) into a height-4 `SmoothModelGrope4D b 4`
   whose rotated sub-gropes avoid **FULL `T6.Φ '' (dec.h₁ i₁d).support`**!
5. **`uniDrv_Kproj_disj_of_disj_outletCircle`**: shows that for ANY closed `Z_cl` disjoint from
   `T6.Φ '' (r₁.outletCircle i₁d).support` (in particular `K_colL := range T6.collar ∪ T6.Φ '' T6.L`),
   taking `ρ_tor` and `α_ext` small makes the entire projected linking annulus `K_proj` disjoint
   from `Z_cl`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Opaque Factor-Swap Wrapper -/

section SwapWrapper

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Opaque wrapper around `S.p1bStep3A_swapAB` matching `f : TorusFactor`. -/
lemma uniDrv_swapAB_for_factor {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus) (f : TorusFactor) :
    ∃ (b₁' : FramedDiskBoundary M K_obs) (S₁' : SmoothModelSurfaceStage4D b₁') (j' : Fin S₁'.toThickened.genus),
      S₁'.toThickened.thickening = S₁.toThickened.thickening ∧
      S₁'.torusMap j' '' modelPuncturedTorus4D = S₁.torusMap j '' modelPuncturedTorus4D ∧
      (∀ p, (S₁'.toThickened.basisA j').map p =
        match f with | .first => (S₁.toThickened.basisB j).map p | .second => (S₁.toThickened.basisA j).map p) ∧
      (∀ p, (S₁'.toThickened.basisB j').map p =
        match f with | .first => (S₁.toThickened.basisA j).map p | .second => (S₁.toThickened.basisB j).map p) ∧
      (∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
        S₁'.torusMap j' (extBasisModel4D side z) =
          S₁.torusMap j (extBasisModel4D (match f with | .first => !side | .second => side) z)) ∧
      (∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
        S₁'.torusMap j' (torusThickMap θ φ wv) =
          match f with
          | .first => S₁.torusMap j (torusThickMap φ θ (-wv))
          | .second => S₁.torusMap j (torusThickMap θ φ wv)) := by
  cases f
  · refine ⟨b₁.p1bStep3A_negV, S₁.p1bStep3A_swapAB, j, rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · change (S₁.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
      rw [Set.image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
    · intro side z hlo hhi
      exact S₁.p1bStep3A_swapAB_torusMap_extBasis j side hlo hhi
    · intro θ φ wv hθ hφ hwv
      change S₁.torusMap j (p1bStep3A_torusSwapInv (torusThickMap θ φ wv)) = _
      rw [p1bStep3A_torusSwapInv_torusThickMap hθ hφ (by linarith only [hwv])]
  · exact ⟨b₁, S₁, j, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end SwapWrapper

/-! ## Section 2 — Stage-6 Terminal Disjointness & Normal Compression of `S0.cap7_gp` -/

section Stage6CapCompression

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Every Stage-6 outlet circle `((dec.stage6 j).outletCircle o).support` lies inside
`(dec.stage6 j).interiorSupport` and is disjoint from ALL of `dec.body5Support` and EVERY other
Stage-6 block `(dec.stage6 j').support` (`j' ≠ j`). -/
lemma uniDrv_stage6_outlet_disj_body5_and_other6
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (j : dec.Stage5Idx) (o : (dec.stage6 j).Outlet) :
    let t : T.Terminal := dec.terminalToSigma.symm ⟨j, o⟩
    SameBoundaryGerm (T.terminalBoundary t).chart ((dec.stage6 j).outletCircle o).chart ∧
    (T.terminalBoundary t).support = ((dec.stage6 j).outletCircle o).support ∧
    ((dec.stage6 j).outletCircle o).support ⊆ (dec.stage6 j).interiorSupport ∧
    Disjoint ((dec.stage6 j).outletCircle o).support dec.body5Support ∧
    (∀ j' : dec.Stage5Idx, j' ≠ j →
      Disjoint ((dec.stage6 j).outletCircle o).support (dec.stage6 j').support) := by
  intro t
  let i₁ := j.1; let i₂ := j.2.1; let i₃ := j.2.2.1; let i₄ := j.2.2.2.1; let i₅ := j.2.2.2.2
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach (dec.stage6 j) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hgerm : SameBoundaryGerm (T.terminalBoundary t).chart ((dec.stage6 j).outletCircle o).chart := by
    rw [dec.terminalBoundary_symm j o]
    exact ha₆.entry o
  have hsupp_eq : (T.terminalBoundary t).support = ((dec.stage6 j).outletCircle o).support :=
    hgerm.framedCircle_image_eq
  have hout_int6 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.stage6 j).interiorSupport := by
    intro x hx
    rw [TowerStage.outletCircle] at hx
    exact Or.inl ((dec.stage6 j).surface.outgoingBoundary_subset_interior o.1 hx)
  -- Helper: `(dec.stage6 j).interiorSupport ⊆ (dec.h_m ...).interiorSupport` for every ancestor `m = 5, 4, 3, 2, 1`!
  have h6_int5 : (dec.stage6 j).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    intro x hx; rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact Tower.stageInterior_subset _ hx
  have hChild_int : ∀ {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
      (ha : (Tower.attach r h).Admissible) (u : r.Outlet),
      (h u).support ⊆ (Tower.attach r h).interiorSupport := by
    intro m r h ha u x hx
    refine ⟨Tower.child_subset h u hx, fun hb => ?_⟩
    have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
    have hc : x ∈ (h u).attachingBoundary.support := ha.contact u ▸ ⟨hr, hx⟩
    rw [(ha.entry u).framedCircle_image_eq] at hc
    exact (r.surface.outgoingBoundary_subset_interior u.1 hc).2 hb
  have h5_int4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact hChild_int ha₅ i₅
  have h4_int3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [dec.eq₄ i₁ i₂ i₃]; exact hChild_int ha₄ i₄
  have h3_int2 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
    rw [dec.eq₃ i₁ i₂]; exact hChild_int ha₃ i₃
  have h2_int1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
    rw [dec.eq₂ i₁]; exact hChild_int ha₂ i₂
  have hout_in5 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    hout_int6.trans h6_int5
  have hout_in4 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    (hout_in5.trans (Tower.nostrict _)).trans h5_int4
  have hout_in3 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    (hout_in4.trans (Tower.nostrict _)).trans h4_int3
  have hout_in2 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    (hout_in3.trans (Tower.nostrict _)).trans h3_int2
  have hout_in1 : ((dec.stage6 j).outletCircle o).support ⊆ (dec.h₁ i₁).interiorSupport :=
    (hout_in2.trans (Tower.nostrict _)).trans h2_int1
  -- Disjointness from any sibling tower at level `m`:
  have hdisj_r1 : Disjoint ((dec.stage6 j).outletCircle o).support dec.r₁.support :=
    (ha₁.interior_disjoint i₁).mono_left hout_in1
  have hdisj_r2 : ∀ i₁', Disjoint ((dec.stage6 j).outletCircle o).support (dec.r₂ i₁').support := by
    intro i₁'
    by_cases h1 : i₁ = i₁'
    · subst h1; exact (ha₂.interior_disjoint i₂).mono_left hout_in2
    · exact (ha₁.sibling_interior_disjoint h1).mono hout_in1
        (fun x hx => dec.eq₂ i₁' ▸ Tower.stage (dec.h₂ i₁') hx)
  have hdisj_r3 : ∀ i₁' i₂', Disjoint ((dec.stage6 j).outletCircle o).support (dec.r₃ i₁' i₂').support := by
    intro i₁' i₂'
    by_cases h1 : i₁ = i₁'
    · subst h1
      by_cases h2 : i₂ = i₂'
      · subst h2; exact (ha₃.interior_disjoint i₃).mono_left hout_in3
      · exact (ha₂.sibling_interior_disjoint h2).mono hout_in2
          (fun x hx => dec.eq₃ i₁ i₂' ▸ Tower.stage (dec.h₃ i₁ i₂') hx)
    · exact (ha₁.sibling_interior_disjoint h1).mono hout_in1
        (fun x hx => dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂'
          (dec.eq₃ i₁' i₂' ▸ Tower.stage (dec.h₃ i₁' i₂') hx))
  have hdisj_r4 : ∀ i₁' i₂' i₃', Disjoint ((dec.stage6 j).outletCircle o).support (dec.r₄ i₁' i₂' i₃').support := by
    intro i₁' i₂' i₃'
    by_cases h1 : i₁ = i₁'
    · subst h1
      by_cases h2 : i₂ = i₂'
      · subst h2
        by_cases h3 : i₃ = i₃'
        · subst h3; exact (ha₄.interior_disjoint i₄).mono_left hout_in4
        · exact (ha₃.sibling_interior_disjoint h3).mono hout_in3
            (fun x hx => dec.eq₄ i₁ i₂ i₃' ▸ Tower.stage (dec.h₄ i₁ i₂ i₃') hx)
      · exact (ha₂.sibling_interior_disjoint h2).mono hout_in2
          (fun x hx => dec.eq₃ i₁ i₂' ▸ Tower.child_subset (dec.h₃ i₁ i₂') i₃'
            (dec.eq₄ i₁ i₂' i₃' ▸ Tower.stage (dec.h₄ i₁ i₂' i₃') hx))
    · exact (ha₁.sibling_interior_disjoint h1).mono hout_in1
        (fun x hx => dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂'
          (dec.eq₃ i₁' i₂' ▸ Tower.child_subset (dec.h₃ i₁' i₂') i₃'
            (dec.eq₄ i₁' i₂' i₃' ▸ Tower.stage (dec.h₄ i₁' i₂' i₃') hx)))
  have hdisj_r5 : ∀ i₁' i₂' i₃' i₄', Disjoint ((dec.stage6 j).outletCircle o).support (dec.r₅ i₁' i₂' i₃' i₄').support := by
    intro i₁' i₂' i₃' i₄'
    by_cases h1 : i₁ = i₁'
    · subst h1
      by_cases h2 : i₂ = i₂'
      · subst h2
        by_cases h3 : i₃ = i₃'
        · subst h3
          by_cases h4 : i₄ = i₄'
          · subst h4; exact (ha₅.interior_disjoint i₅).mono_left hout_in5
          · exact (ha₄.sibling_interior_disjoint h4).mono hout_in4
              (fun x hx => dec.eq₅ i₁ i₂ i₃ i₄' ▸ Tower.stage (dec.h₅ i₁ i₂ i₃ i₄') hx)
        · exact (ha₃.sibling_interior_disjoint h3).mono hout_in3
            (fun x hx => dec.eq₄ i₁ i₂ i₃' ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃') i₄'
              (dec.eq₅ i₁ i₂ i₃' i₄' ▸ Tower.stage (dec.h₅ i₁ i₂ i₃' i₄') hx))
      · exact (ha₂.sibling_interior_disjoint h2).mono hout_in2
          (fun x hx => dec.eq₃ i₁ i₂' ▸ Tower.child_subset (dec.h₃ i₁ i₂') i₃'
            (dec.eq₄ i₁ i₂' i₃' ▸ Tower.child_subset (dec.h₄ i₁ i₂' i₃') i₄'
              (dec.eq₅ i₁ i₂' i₃' i₄' ▸ Tower.stage (dec.h₅ i₁ i₂' i₃' i₄') hx)))
    · exact (ha₁.sibling_interior_disjoint h1).mono hout_in1
        (fun x hx => dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂'
          (dec.eq₃ i₁' i₂' ▸ Tower.child_subset (dec.h₃ i₁' i₂') i₃'
            (dec.eq₄ i₁' i₂' i₃' ▸ Tower.child_subset (dec.h₄ i₁' i₂' i₃') i₄'
              (dec.eq₅ i₁' i₂' i₃' i₄' ▸ Tower.stage (dec.h₅ i₁' i₂' i₃' i₄') hx))))
  refine ⟨hgerm, hsupp_eq, hout_int6, ?_, ?_⟩
  · unfold SixLevelTowerDecomp.body5Support
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      hdisj_r1 (disjoint_iUnion_right.mpr hdisj_r2))
      (disjoint_iUnion_right.mpr fun a => disjoint_iUnion_right.mpr fun b => hdisj_r3 a b))
      (disjoint_iUnion_right.mpr fun a => disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr fun c => hdisj_r4 a b c))
      (disjoint_iUnion_right.mpr fun a => disjoint_iUnion_right.mpr fun b => disjoint_iUnion_right.mpr fun c =>
        disjoint_iUnion_right.mpr fun d => hdisj_r5 a b c d)
  · intro j' hne
    rcases j' with ⟨i₁', i₂', i₃', i₄', i₅'⟩
    have h6_in5' : (dec.stage6 ⟨i₁', i₂', i₃', i₄', i₅'⟩).support ⊆ (dec.h₅ i₁' i₂' i₃' i₄' i₅').support := fun x hx =>
      dec.eq₆ i₁' i₂' i₃' i₄' i₅' ▸ Tower.stage (dec.h₆ i₁' i₂' i₃' i₄' i₅') hx
    by_cases h1 : i₁ = i₁'
    · subst h1
      by_cases h2 : i₂ = i₂'
      · subst h2
        by_cases h3 : i₃ = i₃'
        · subst h3
          by_cases h4 : i₄ = i₄'
          · subst h4
            have h5 : i₅ ≠ i₅' := fun h => hne (by subst h; rfl)
            exact (ha₅.sibling_interior_disjoint h5).mono hout_in5 h6_in5'
          · exact (ha₄.sibling_interior_disjoint h4).mono hout_in4
              (fun x hx => dec.eq₅ i₁ i₂ i₃ i₄' ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄') i₅' (h6_in5' hx))
        · exact (ha₃.sibling_interior_disjoint h3).mono hout_in3
            (fun x hx => dec.eq₄ i₁ i₂ i₃' ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃') i₄'
              (dec.eq₅ i₁ i₂ i₃' i₄' ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃' i₄') i₅' (h6_in5' hx)))
      · exact (ha₂.sibling_interior_disjoint h2).mono hout_in2
          (fun x hx => dec.eq₃ i₁ i₂' ▸ Tower.child_subset (dec.h₃ i₁ i₂') i₃'
            (dec.eq₄ i₁ i₂' i₃' ▸ Tower.child_subset (dec.h₄ i₁ i₂' i₃') i₄'
              (dec.eq₅ i₁ i₂' i₃' i₄' ▸ Tower.child_subset (dec.h₅ i₁ i₂' i₃' i₄') i₅' (h6_in5' hx))))
    · exact (ha₁.sibling_interior_disjoint h1).mono hout_in1
        (fun x hx => dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂'
          (dec.eq₃ i₁' i₂' ▸ Tower.child_subset (dec.h₃ i₁' i₂') i₃'
            (dec.eq₄ i₁' i₂' i₃' ▸ Tower.child_subset (dec.h₄ i₁' i₂' i₃') i₄'
              (dec.eq₅ i₁' i₂' i₃' i₄' ▸ Tower.child_subset (dec.h₅ i₁' i₂' i₃' i₄') i₅' (h6_in5' hx)))))

set_option maxHeartbeats 1200000 in
/-- Compresses `(S0.cap7_gp k t).disc` (for `t = (S0.dec k).terminalToSigma.symm ⟨j, o⟩`) via
`p1bStep3_cap_compressNormal_into_open` so its ENTIRE framing range avoids `K_colL`, foreign
`baseCarrier`, `T6.Φ '' dec.body5Support`, and every other Stage-6 block `(dec.stage6 j').support`,
while preserving its exact attaching collar germ on `𝓝ˢ attachingCircle`! -/
lemma uniDrv_compress_cap7_for_modeII
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (j : (S0.dec k).Stage5Idx) (o : ((S0.dec k).stage6 j).Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let t := dec.terminalToSigma.symm ⟨j, o⟩
    ∃ (b_c : FramedDiskBoundary M OG.obstacleWExt) (C_c : SmoothCap4D b_c),
      Set.range C_c.disc.framing ⊆ Set.range (S0.cap7_gp k t).disc.disc.framing ∧
      C_c.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S0.cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      ((C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.stage6 j).outletCircle o).chart)) ∧
      Disjoint (Set.range C_c.disc.framing) (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L) ∧
      (∀ l : OG.κ, k ≠ l → Disjoint (Set.range C_c.disc.framing) (C1.T6 l).baseCarrier) ∧
      Disjoint (Set.range C_c.disc.framing) (T6.Φ '' dec.body5Support) ∧
      (∀ j' : dec.Stage5Idx, j' ≠ j →
        Disjoint (Set.range C_c.disc.framing) (T6.Φ '' (dec.stage6 j').support)) ∧
      (∀ l : OG.κ, Disjoint (C_c.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C1.T6 l).baseCarrier) := by
  classical
  intro T6 dec t
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  obtain ⟨hgerm, hsupp_eq, hout_int6, hout_disj_b5, hout_disj_6⟩ :=
    uniDrv_stage6_outlet_disj_body5_and_other6 dec T6.admissible j o
  let K_colL : Set M := Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL :=
    ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  let K_for : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
  have hKfor_cl : IsClosed K_for :=
    ((p1bStep3_t6_baseCarrier_locallyFinite C1.T6).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (C1.T6 l.1).isCompact_baseCarrier.isClosed
  have hb5_cpt : IsCompact dec.body5Support := by
    have : Finite dec.r₁.Outlet := inferInstance
    have (a : dec.r₁.Outlet) : Finite (dec.r₂ a).Outlet := inferInstance
    have (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet) : Finite (dec.r₃ a b).Outlet := inferInstance
    have (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet) (c : (dec.r₃ a b).Outlet) :
        Finite (dec.r₄ a b c).Outlet := inferInstance
    unfold SixLevelTowerDecomp.body5Support
    exact (((dec.r₁.compact_support.union (isCompact_iUnion fun a => (dec.r₂ a).compact_support)).union
      (isCompact_iUnion fun a => isCompact_iUnion fun b => (dec.r₃ a b).compact_support)).union
      (isCompact_iUnion fun a => isCompact_iUnion fun b => isCompact_iUnion fun c => (dec.r₄ a b c).compact_support)).union
      (isCompact_iUnion fun a => isCompact_iUnion fun b => isCompact_iUnion fun c =>
        isCompact_iUnion fun d => (dec.r₅ a b c d).compact_support)
  have hb5_W : dec.body5Support ⊆ T6.W := dec.body5Support_subset.trans (subset_union_left.trans T6.base_sub)
  have hK5_cl : IsClosed (T6.Φ '' dec.body5Support) :=
    (hb5_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hb5_W)).isClosed
  let K_oth6 : Set M := ⋃ j' : {j' : dec.Stage5Idx // j' ≠ j}, T6.Φ '' (dec.stage6 j'.1).support
  have hKoth6_cl : IsClosed K_oth6 :=
    isClosed_iUnion_of_finite fun j' =>
      ((dec.stage6 j'.1).compact_support.image_of_continuousOn
        (T6.smooth.continuousOn.mono ((dec.stage6_subset j'.1).trans (subset_union_left.trans T6.base_sub)))).isClosed
  let Z_excl : Set M := K_colL ∪ K_for ∪ T6.Φ '' dec.body5Support ∪ K_oth6
  have hZexcl_cl : IsClosed Z_excl := ((hKcolL_cl.union hKfor_cl).union hK5_cl).union hKoth6_cl
  have hCore_in : Set.range (S0.cap7_gp k t).disc.disc.core ⊆ Z_exclᶜ := by
    rintro _ ⟨u, rfl⟩ hbad
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hlt1 | heq1
    · have hopen : (S0.cap7_gp k t).disc.disc.core u ∈
          (S0.cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, rfl⟩
      rcases hbad with ((hCL | hFor) | h5) | h6
      · exact Set.disjoint_left.mp (S0.cap7_open_base k t k) hopen
          (hCL.elim Or.inr fun hL => Or.inl (image_mono subset_union_right hL))
      · rcases mem_iUnion.mp hFor with ⟨⟨l, _⟩, hl⟩
        exact Set.disjoint_left.mp (S0.cap7_open_base k t l) hopen hl
      · exact Set.disjoint_left.mp (S0.cap7_open_base k t k) hopen
          (Or.inl (image_mono (dec.body5Support_subset.trans subset_union_left) h5))
      · rcases mem_iUnion.mp h6 with ⟨⟨j', _⟩, hj'⟩
        exact Set.disjoint_left.mp (S0.cap7_open_base k t k) hopen
          (Or.inl (image_mono ((dec.stage6_subset j').trans subset_union_left) hj'))
    · let q : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
      have hq_att : q ∈ attachingCircle := attachingCircle_iff.mpr
        ⟨by simp [q, complexToEuc2CLE_A8_symm_norm, heq1], rfl⟩
      have hcol_q := (S0.cap7_gp k t).collar.self_of_nhdsSet hq_att
      change T6.Φ ((T6.tower.terminalBoundary t).chart q) =
        (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 q) at hcol_q
      have hq_euc : complexTwoToEuc4CLE_A8 q = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        simp [q, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
      rw [hq_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol_q
      set x_pt : complexTwoSpace := (T6.tower.terminalBoundary t).chart q
      have hx_out : x_pt ∈ ((dec.stage6 j).outletCircle o).support :=
        hsupp_eq ▸ ⟨q, hq_att, rfl⟩
      have hx_6 : x_pt ∈ (dec.stage6 j).support := (dec.stage6 j).nostrict (hout_int6 hx_out)
      have hx_W : x_pt ∈ T6.W := (subset_union_left.trans T6.base_sub) (dec.stage6_subset j hx_6)
      change (S0.cap7_gp k t).disc.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Z_excl at hbad
      rw [← hcol_q] at hbad
      rcases hbad with ((hCL | hFor) | h5) | h6
      · have hx_h1 : x_pt ∈ (dec.h₁ j.1).support := by
          have h1 : x_pt ∈ (dec.h₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2).support :=
            dec.eq₆ _ _ _ _ _ ▸ Tower.stage _ hx_6
          have h2 : x_pt ∈ (dec.h₄ j.1 j.2.1 j.2.2.1 j.2.2.2.1).support :=
            dec.eq₅ _ _ _ _ ▸ Tower.child_subset _ _ h1
          have h3 : x_pt ∈ (dec.h₃ j.1 j.2.1 j.2.2.1).support :=
            dec.eq₄ _ _ _ ▸ Tower.child_subset _ _ h2
          have h4 : x_pt ∈ (dec.h₂ j.1 j.2.1).support :=
            dec.eq₃ _ _ ▸ Tower.child_subset _ _ h3
          exact dec.eq₂ _ ▸ Tower.child_subset _ _ h4
        exact Set.disjoint_left.mp (hCol k dec j.1) hCL ⟨x_pt, hx_h1, rfl⟩
      · rcases mem_iUnion.mp hFor with ⟨⟨l, hlk⟩, hl⟩
        exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hlk.symm)
          (Or.inl ⟨x_pt, Or.inl (dec.stage6_subset j hx_6), rfl⟩) hl
      · rcases h5 with ⟨z, hz5, hEq⟩
        exact Set.disjoint_left.mp hout_disj_b5 hx_out (T6.injective hx_W (hb5_W hz5) hEq.symm ▸ hz5)
      · rcases mem_iUnion.mp h6 with ⟨⟨j', hne'⟩, ⟨z, hz6, hEq⟩⟩
        have hz_W : z ∈ T6.W := (dec.stage6_subset j' hz6) |> fun h => (subset_union_left.trans T6.base_sub) h
        exact Set.disjoint_left.mp (hout_disj_6 j' hne') hx_out (T6.injective hx_W hz_W hEq.symm ▸ hz6)
  obtain ⟨b_c, C_c, hCc_Z, hCc_rng, hCc_open, _, _, _, hCc_germ⟩ :=
    p1bStep3_cap_compressNormal_into_open (S0.cap7_gp k t).disc hZexcl_cl.isOpen_compl hCore_in
  have hCc_col : ((C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (T6.Φ ∘ ((dec.stage6 j).outletCircle o).chart)) :=
    (hCc_germ.trans (S0.cap7_gp k t).collar.symm).trans (hgerm.fun_comp T6.Φ)
  refine ⟨b_c, C_c, hCc_rng, hCc_open, hCc_col, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hy hCL => hCc_Z hy (Or.inl (Or.inl (Or.inl hCL)))
  · intro l hkl
    exact Set.disjoint_left.mpr fun _ hy hl => hCc_Z hy (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hl⟩))))
  · exact Set.disjoint_left.mpr fun _ hy h5 => hCc_Z hy (Or.inl (Or.inr h5))
  · intro j' hne'
    exact Set.disjoint_left.mpr fun _ hy h6 => hCc_Z hy (Or.inr (mem_iUnion.mpr ⟨⟨j', hne'⟩, h6⟩))
  · intro l; exact (S0.cap7_open_base k t l).mono_left hCc_open

end Stage6CapCompression

/-! ## Section 3 — 5-Stage Mode-II `extCollar` Lift of a Stage-1 Child `dec.h₁ i₁d` -/

section Stage1ChildModeIILift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 3200000 in
/-- **Full 5-Stage Mode-II `extCollar` Core-Avoiding Lift of `dec.h₁ i₁d`**:
Lifts Stages `6 → 5 → 4 → 3 → 2 (extCollar)` of `dec.h₁ i₁d` over the compressed external caps
`C_c` from `uniDrv_compress_cap7_for_modeII`, returning a height-4 `SmoothModelGrope4D b 4` whose
rotated sub-gropes avoid **FULL `T6.Φ '' (dec.h₁ i₁d).support`**, whose `capsCarrier` sits in
`T6.Φ '' K_body ∪ E_caps_h1`, and whose `openCapsCarrier` sits in `T6.Φ '' K_body ∪ K_ext` (with
`K_ext` compact and disjoint from ALL `(C1.T6 l).baseCarrier`)! -/
theorem uniDrv_lift_stage1_child_modeII_extCollar
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (i₁d : (S0.dec k).r₁.Outlet)
    {W_k U_box : Set complexTwoSpace}
    (hWk_o : IsOpen W_k) (hWk_sub : W_k ⊆ (C1.T6 k).W)
    (hh1d_W : ((S0.dec k).h₁ i₁d).support ⊆ W_k)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W_k)
    (hUbox_int : ((S0.dec k).h₁ i₁d).interiorSupport ⊆ U_box)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ ((S0.dec k).r₂ i₁d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext E_caps_h1 : Set M),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧ (∀ l : OG.κ, Disjoint K_ext (C1.T6 l).baseCarrier) ∧
      IsCompact E_caps_h1 ∧
      E_caps_h1 ⊆ ⋃ t : T6.tower.Terminal, Set.range (S0.cap7_gp k t).disc.disc.framing ∧
      Disjoint E_caps_h1 (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L) ∧
      (∀ l : OG.κ, k ≠ l → Disjoint E_caps_h1 (C1.T6 l).baseCarrier) ∧
      Disjoint E_caps_h1 (T6.Φ '' dec.body5Support) ∧
      (∀ j' : dec.Stage5Idx, j'.1 ≠ i₁d → Disjoint E_caps_h1 (T6.Φ '' (dec.stage6 j').support)) ∧
      (∀ (x : M), x ∈ E_caps_h1 → x ∉ T6.Φ '' (dec.h₁ i₁d).support → ∀ l : OG.κ, x ∉ (C1.T6 l).baseCarrier) ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 4) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' W_k ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ E_caps_h1 ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 4))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₁ i₁d).support)) := by
  classical
  intro T6 dec
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T6.Φ W_k := T6.smooth.mono hWk_sub
  have hΦ_bij : ∀ y ∈ W_k, Function.Bijective (fderiv ℝ (chartAt Euc4 (T6.Φ y) ∘ T6.Φ) y) :=
    fun y hy => T6.regular y (hWk_sub hy)
  have hΦ_inj : InjOn T6.Φ W_k := T6.injective.mono hWk_sub
  have hWk_obs : Disjoint (T6.Φ '' W_k) OG.obstacleWExt := by
    rw [Set.disjoint_left]; intro y hy hObs
    exact H5.U_sub_ext k (T6.image_sub (image_mono hWk_sub hy)) hObs
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).Admissible := dec.eq₂ i₁d ▸ ha₁.sub i₁d
  have hne₂ : (dec.r₂ i₁d).surface.sites.sites.Nonempty := let x := Classical.choice (dec.ne₂ i₁d); ⟨x.1, x.2⟩
  -- Compress every Stage-6 terminal cap once via `uniDrv_compress_cap7_for_modeII`:
  have hComp_ex := fun (j : dec.Stage5Idx) (o : (dec.stage6 j).Outlet) =>
    uniDrv_compress_cap7_for_modeII C1 hCol S0 k j o
  choose b_c C_c hCc_rng hCc_open hCc_col hCc_colL hCc_for hCc_b5 hCc_oth6 hCc_open_base using hComp_ex
  -- Define nested external cap sets `E6 → E5 → E4 → E3 → E2 (= E_caps_h1)` and their open interiors!
  let E6 (j : dec.Stage5Idx) : Set M := ⋃ o : (dec.stage6 j).Outlet, Set.range (C_c j o).disc.framing
  let Eo6 (j : dec.Stage5Idx) : Set M :=
    ⋃ o : (dec.stage6 j).Outlet, (C_c j o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  have hE6_cpt (j : dec.Stage5Idx) : IsCompact (E6 j) := by
    have : Finite (dec.stage6 j).Outlet := inferInstance
    exact isCompact_iUnion fun o => isCompact_range (C_c j o).disc.framing.continuous
  have hEo6_sub (j : dec.Stage5Idx) : Eo6 j ⊆ E6 j := iUnion_mono fun o => image_subset_range _ _
  have hE6_disj_b5 (j : dec.Stage5Idx) : Disjoint (E6 j) (T6.Φ '' dec.body5Support) :=
    disjoint_iUnion_left.mpr fun o => hCc_b5 j o
  have hE6_disj_oth6 (j j' : dec.Stage5Idx) (hne : j' ≠ j) :
      Disjoint (E6 j) (T6.Φ '' (dec.stage6 j').support) :=
    disjoint_iUnion_left.mpr fun o => hCc_oth6 j o j' hne
  -- Helper: any subtower support decomposes into `body5Support` + `stage6` blocks under it!
  have h5_sub_dec (i₂ i₃ i₄ i₅) :
      (dec.h₅ i₁d i₂ i₃ i₄ i₅).support ⊆ dec.body5Support ∪ (dec.stage6 ⟨i₁d, i₂, i₃, i₄, i₅⟩).support := by
    rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅]
    rintro x (hr | hch)
    · exact Or.inr hr
    · rcases mem_iUnion.mp hch with ⟨o, ho⟩
      rw [dec.leaf₆ i₁d i₂ i₃ i₄ i₅ o] at ho
      have ha₆ : (Tower.attach (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅)).Admissible :=
        dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ (dec.eq₅ i₁d i₂ i₃ i₄ ▸ (dec.eq₄ i₁d i₂ i₃ ▸ (dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂).sub i₃).sub i₄).sub i₅
      have hsub : ((dec.h₆ i₁d i₂ i₃ i₄ i₅ o).attachingBoundary).support ⊆ (dec.stage6 ⟨i₁d, i₂, i₃, i₄, i₅⟩).support := by
        rw [(ha₆.entry o).framedCircle_image_eq]
        exact ((dec.r₆ i₁d i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1).trans (sdiff_subset.trans subset_union_left)
      exact Or.inr (hsub ho)
  have h4_sub_dec (i₂ i₃ i₄) :
      (dec.h₄ i₁d i₂ i₃ i₄).support ⊆
        dec.body5Support ∪ ⋃ i₅, (dec.stage6 ⟨i₁d, i₂, i₃, i₄, i₅⟩).support := by
    rw [dec.eq₅ i₁d i₂ i₃ i₄]
    rintro x (hr | hch)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hr⟩⟩⟩⟩))
    · rcases mem_iUnion.mp hch with ⟨i₅, hi₅⟩
      rcases h5_sub_dec i₂ i₃ i₄ i₅ hi₅ with h5 | h6
      · exact Or.inl h5
      · exact Or.inr (mem_iUnion.mpr ⟨i₅, h6⟩)
  have h3_sub_dec (i₂ i₃) :
      (dec.h₃ i₁d i₂ i₃).support ⊆
        dec.body5Support ∪ ⋃ i₄, ⋃ i₅, (dec.stage6 ⟨i₁d, i₂, i₃, i₄, i₅⟩).support := by
    rw [dec.eq₄ i₁d i₂ i₃]
    rintro x (hr | hch)
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, hr⟩⟩⟩)))
    · rcases mem_iUnion.mp hch with ⟨i₄, hi₄⟩
      rcases h4_sub_dec i₂ i₃ i₄ hi₄ with h5 | h6
      · exact Or.inl h5
      · exact Or.inr (mem_iUnion.mpr ⟨i₄, h6⟩)
  have h2_sub_dec (i₂) :
      (dec.h₂ i₁d i₂).support ⊆
        dec.body5Support ∪ ⋃ i₃, ⋃ i₄, ⋃ i₅, (dec.stage6 ⟨i₁d, i₂, i₃, i₄, i₅⟩).support := by
    rw [dec.eq₃ i₁d i₂]
    rintro x (hr | hch)
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, hr⟩⟩))))
    · rcases mem_iUnion.mp hch with ⟨i₃, hi₃⟩
      rcases h3_sub_dec i₂ i₃ hi₃ with h5 | h6
      · exact Or.inl h5
      · exact Or.inr (mem_iUnion.mpr ⟨i₃, h6⟩)
  -- Stage 6 lift (`d = 0`):
  have hLift5 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
      (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (dec.h₅ i₁d i₂ i₃ i₄ i₅).interiorSupport ⊆ U_c →
      Disjoint U_c (dec.h₅ i₁d i₂ i₃ i₄ i₅).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 0 (dec.h₅ i₁d i₂ i₃ i₄ i₅) W_k U_c T6.Φ
        (E6 ⟨i₁d, i₂, i₃, i₄, i₅⟩) (Eo6 ⟨i₁d, i₂, i₃, i₄, i₅⟩) := by
    intro i₂ i₃ i₄ i₅ U_c hUc_o hUc_sub hUc_int hUc_disj
    let j : dec.Stage5Idx := ⟨i₁d, i₂, i₃, i₄, i₅⟩
    have ha₆ : (Tower.attach (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ (dec.eq₅ i₁d i₂ i₃ i₄ ▸ (dec.eq₄ i₁d i₂ i₃ ▸ (dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂).sub i₃).sub i₄).sub i₅
    have hh6_sub : ∀ o : (dec.stage6 j).Outlet, (dec.h₆ i₁d i₂ i₃ i₄ i₅ o).support ⊆ (dec.stage6 j).support := by
      intro o x hx
      rw [dec.leaf₆ i₁d i₂ i₃ i₄ i₅ o] at hx
      change x ∈ (dec.h₆ i₁d i₂ i₃ i₄ i₅ o).attachingBoundary.support at hx
      rw [(ha₆.entry o).framedCircle_image_eq] at hx
      exact subset_union_left (((dec.stage6 j).surface.outgoingBoundary_subset_interior o.1 hx).1)
    have hr6_W : (dec.stage6 j).support ⊆ W_k := by
      have h1 : (dec.stage6 j).support ⊆ (dec.h₁ i₁d).support := fun x hx =>
        dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂
          (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃
            (dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄
              (dec.eq₅ i₁d i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₅ i₁d i₂ i₃ i₄) i₅
                (dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ Tower.stage (dec.h₆ i₁d i₂ i₃ i₄ i₅) hx))))
      exact h1.trans hh1d_W
    have hr6_int_Uc : (dec.stage6 j).interiorSupport ⊆ U_c := fun x hx =>
      hUc_int (dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ Tower.stageInterior_subset _ hx)
    have hUc_disj_bdy6 : Disjoint U_c (dec.stage6 j).surface.attachingBoundary.support := by
      rwa [dec.eq₆ i₁d i₂ i₃ i₄ i₅] at hUc_disj
    rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅]
    exact fplus_lift_oaiStage6_outer_coreAvoid (dec.stage6 j) (dec.h₆ i₁d i₂ i₃ i₄ i₅) hh6_sub
      hWk_o hΦ_cd hΦ_bij hΦ_inj hr6_W hWk_obs hUc_o (hUc_sub.trans hUbox_W) hr6_int_Uc hUc_disj_bdy6
      (C_c j) (hCc_col j) (fun o => (hCc_open_base j o k).mono_right (by
        rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, Or.inl (dec.stage6_subset j hx), rfl⟩))
  -- Stage 5 lift (`d = 1`):
  let E5 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) : Set M :=
    ⋃ i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet, E6 ⟨i₁d, i₂, i₃, i₄, i₅⟩
  let Eo5 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) : Set M :=
    ⋃ i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet, Eo6 ⟨i₁d, i₂, i₃, i₄, i₅⟩
  have hLift4 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (dec.h₄ i₁d i₂ i₃ i₄).interiorSupport ⊆ U_c →
      Disjoint U_c (dec.h₄ i₁d i₂ i₃ i₄).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 1 (dec.h₄ i₁d i₂ i₃ i₄) W_k U_c T6.Φ
        (E5 i₂ i₃ i₄) (Eo5 i₂ i₃ i₄) := by
    intro i₂ i₃ i₄ U_c hUc_o hUc_sub hUc_int _
    have ha₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).Admissible :=
      dec.eq₅ i₁d i₂ i₃ i₄ ▸ (dec.eq₄ i₁d i₂ i₃ ▸ (dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂).sub i₃).sub i₄
    have hne₅ : (dec.r₅ i₁d i₂ i₃ i₄).surface.sites.sites.Nonempty :=
      let x := Classical.choice (dec.ne₅ i₁d i₂ i₃ i₄); ⟨x.1, x.2⟩
    have hh4_W : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).support ⊆ W_k := by
      have h1 : (dec.h₄ i₁d i₂ i₃ i₄).support ⊆ (dec.h₁ i₁d).support := fun x hx =>
        dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂
          (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃
            (dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄ hx))
      rw [← dec.eq₅ i₁d i₂ i₃ i₄]; exact h1.trans hh1d_W
    rw [dec.eq₅ i₁d i₂ i₃ i₄] at hUc_int ⊢
    exact p1bStep3_uniDrv_modeII_lift_step (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄) hne₅ ha₅
      hWk_o hΦ_cd hΦ_bij hΦ_inj hh4_W hWk_obs hUc_o (hUc_sub.trans hUbox_W) hUc_int
      (fun i₅ => E6 ⟨i₁d, i₂, i₃, i₄, i₅⟩) (fun i₅ => Eo6 ⟨i₁d, i₂, i₃, i₄, i₅⟩)
      (fun i₅ => (hE6_cpt _).isClosed) (fun i₅ => hEo6_sub _)
      (fun i₅ => (hE6_disj_b5 _).mono_right (image_mono fun x hx =>
        Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hx⟩⟩⟩⟩)))
      (fun i₅ i₅' hne => ((hE6_disj_b5 _).union_right
        (hE6_disj_oth6 ⟨i₁d, i₂, i₃, i₄, i₅⟩ ⟨i₁d, i₂, i₃, i₄, i₅'⟩
          (fun h => hne (by simpa [Sigma.mk.inj_iff] using h.symm)))).mono_right
        (by rintro _ ⟨x, hx, rfl⟩; rcases h5_sub_dec i₂ i₃ i₄ i₅' hx with h5 | h6; exact Or.inl ⟨x, h5, rfl⟩; exact Or.inr ⟨x, h6, rfl⟩))
      (fun i₅ U_c' h1 h2 h3 h4 => hLift5 i₂ i₃ i₄ i₅ U_c' h1 (h2.trans hUc_sub) h3 h4)
  -- Stage 4 lift (`d = 2`):
  let E4 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) : Set M :=
    ⋃ i₄ : (dec.r₄ i₁d i₂ i₃).Outlet, E5 i₂ i₃ i₄
  let Eo4 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) : Set M :=
    ⋃ i₄ : (dec.r₄ i₁d i₂ i₃).Outlet, Eo5 i₂ i₃ i₄
  have hLift3 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (dec.h₃ i₁d i₂ i₃).interiorSupport ⊆ U_c →
      Disjoint U_c (dec.h₃ i₁d i₂ i₃).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 2 (dec.h₃ i₁d i₂ i₃) W_k U_c T6.Φ
        (E4 i₂ i₃) (Eo4 i₂ i₃) := by
    intro i₂ i₃ U_c hUc_o hUc_sub hUc_int _
    have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible :=
      dec.eq₄ i₁d i₂ i₃ ▸ (dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂).sub i₃
    have hne₄ : (dec.r₄ i₁d i₂ i₃).surface.sites.sites.Nonempty :=
      let x := Classical.choice (dec.ne₄ i₁d i₂ i₃); ⟨x.1, x.2⟩
    have hh3_W : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).support ⊆ W_k := by
      have h1 : (dec.h₃ i₁d i₂ i₃).support ⊆ (dec.h₁ i₁d).support := fun x hx =>
        dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂
          (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃ hx)
      rw [← dec.eq₄ i₁d i₂ i₃]; exact h1.trans hh1d_W
    rw [dec.eq₄ i₁d i₂ i₃] at hUc_int ⊢
    exact p1bStep3_uniDrv_modeII_lift_step (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃) hne₄ ha₄
      hWk_o hΦ_cd hΦ_bij hΦ_inj hh3_W hWk_obs hUc_o (hUc_sub.trans hUbox_W) hUc_int
      (fun i₄ => E5 i₂ i₃ i₄) (fun i₄ => Eo5 i₂ i₃ i₄)
      (fun i₄ => isClosed_iUnion_of_finite fun i₅ => (hE6_cpt _).isClosed)
      (fun i₄ => iUnion_mono fun i₅ => hEo6_sub _)
      (fun i₄ => disjoint_iUnion_left.mpr fun i₅ => (hE6_disj_b5 _).mono_right (image_mono fun x hx =>
        Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, hx⟩⟩⟩))))
      (fun i₄ i₄' hne => disjoint_iUnion_left.mpr fun i₅ =>
        ((hE6_disj_b5 _).union_right (disjoint_iUnion_right.mpr fun i₅' =>
          hE6_disj_oth6 ⟨i₁d, i₂, i₃, i₄, i₅⟩ ⟨i₁d, i₂, i₃, i₄', i₅'⟩
            (fun h => hne (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)).2)).2)).1))).mono_right
          (by
            rintro _ ⟨x, hx, rfl⟩
            rcases h4_sub_dec i₂ i₃ i₄' hx with h5 | h6
            · exact Or.inl ⟨x, h5, rfl⟩
            · rcases mem_iUnion.mp h6 with ⟨i₅', hi₅'⟩; exact Or.inr (mem_iUnion.mpr ⟨i₅', ⟨x, hi₅', rfl⟩⟩)))
      (fun i₄ U_c' h1 h2 h3 h4 => hLift4 i₂ i₃ i₄ U_c' h1 (h2.trans hUc_sub) h3 h4)
  -- Stage 3 lift (`d = 3`):
  let E3 (i₂ : (dec.r₂ i₁d).Outlet) : Set M := ⋃ i₃ : (dec.r₃ i₁d i₂).Outlet, E4 i₂ i₃
  let Eo3 (i₂ : (dec.r₂ i₁d).Outlet) : Set M := ⋃ i₃ : (dec.r₃ i₁d i₂).Outlet, Eo4 i₂ i₃
  have hLift2 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (dec.h₂ i₁d i₂).interiorSupport ⊆ U_c →
      Disjoint U_c (dec.h₂ i₁d i₂).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 3 (dec.h₂ i₁d i₂) W_k U_c T6.Φ
        (E3 i₂) (Eo3 i₂) := by
    intro i₂ U_c hUc_o hUc_sub hUc_int _
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have hne₃ : (dec.r₃ i₁d i₂).surface.sites.sites.Nonempty :=
      let x := Classical.choice (dec.ne₃ i₁d i₂); ⟨x.1, x.2⟩
    have hh2_W : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).support ⊆ W_k := by
      have h1 : (dec.h₂ i₁d i₂).support ⊆ (dec.h₁ i₁d).support := fun x hx =>
        dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂ hx
      rw [← dec.eq₃ i₁d i₂]; exact h1.trans hh1d_W
    rw [dec.eq₃ i₁d i₂] at hUc_int ⊢
    exact p1bStep3_uniDrv_modeII_lift_step (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂) hne₃ ha₃
      hWk_o hΦ_cd hΦ_bij hΦ_inj hh2_W hWk_obs hUc_o (hUc_sub.trans hUbox_W) hUc_int
      (fun i₃ => E4 i₂ i₃) (fun i₃ => Eo4 i₂ i₃)
      (fun i₃ => isClosed_iUnion_of_finite fun i₄ => isClosed_iUnion_of_finite fun i₅ => (hE6_cpt _).isClosed)
      (fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => hEo6_sub _)
      (fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        (hE6_disj_b5 _).mono_right (image_mono fun x hx =>
          Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, mem_iUnion.mpr ⟨i₂, hx⟩⟩)))))
      (fun i₃ i₃' hne => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        ((hE6_disj_b5 _).union_right (disjoint_iUnion_right.mpr fun i₄' =>
          disjoint_iUnion_right.mpr fun i₅' =>
            hE6_disj_oth6 ⟨i₁d, i₂, i₃, i₄, i₅⟩ ⟨i₁d, i₂, i₃', i₄', i₅'⟩
              (fun h => hne (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)).2)).1))).mono_right
          (by
            rintro _ ⟨x, hx, rfl⟩
            rcases h3_sub_dec i₂ i₃' hx with h5 | h6
            · exact Or.inl ⟨x, h5, rfl⟩
            · rcases mem_iUnion.mp h6 with ⟨i₄', hi₄'⟩; rcases mem_iUnion.mp hi₄' with ⟨i₅', hi₅'⟩
              exact Or.inr (mem_iUnion.mpr ⟨i₄', mem_iUnion.mpr ⟨i₅', ⟨x, hi₅', rfl⟩⟩⟩)))
      (fun i₃ U_c' h1 h2 h3 h4 => hLift3 i₂ i₃ U_c' h1 (h2.trans hUc_sub) h3 h4)
  -- Stage 2 top `extCollar` lift (`d = 4`):
  have hh1d_W' : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).support ⊆ W_k := dec.eq₂ i₁d ▸ hh1d_W
  have hUbox_int' : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).interiorSupport ⊆ U_box := dec.eq₂ i₁d ▸ hUbox_int
  obtain ⟨ρ_max, K_body, K_ext, hρmax_pos, hKb_cpt, hKb_sub, hKext_cpt, hKext_sub, hLiftTop⟩ :=
    p1bStep3_uniDrv_modeII_lift_extCollar (dec.r₂ i₁d) (dec.h₂ i₁d) hne₂ ha₂
      hWk_o hΦ_cd hΦ_bij hΦ_inj hh1d_W' hWk_obs hUbox_o hUbox_W hUbox_int'
      E3 Eo3
      (fun i₂ => isClosed_iUnion_of_finite fun i₃ => isClosed_iUnion_of_finite fun i₄ =>
        isClosed_iUnion_of_finite fun i₅ => (hE6_cpt _).isClosed)
      (fun i₂ => iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => hEo6_sub _)
      (fun i₂ => disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
        disjoint_iUnion_left.mpr fun i₅ => (hE6_disj_b5 _).mono_right (image_mono fun x hx =>
          Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁d, hx⟩))))))
      (fun i₂ i₂' hne => disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
        disjoint_iUnion_left.mpr fun i₅ =>
          ((hE6_disj_b5 _).union_right (disjoint_iUnion_right.mpr fun i₃' =>
            disjoint_iUnion_right.mpr fun i₄' => disjoint_iUnion_right.mpr fun i₅' =>
              hE6_disj_oth6 ⟨i₁d, i₂, i₃, i₄, i₅⟩ ⟨i₁d, i₂', i₃', i₄', i₅'⟩
                (fun h => hne (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h.symm).2)).1))).mono_right
            (by
              rintro _ ⟨x, hx, rfl⟩
              rcases h2_sub_dec i₂' hx with h5 | h6
              · exact Or.inl ⟨x, h5, rfl⟩
              · rcases mem_iUnion.mp h6 with ⟨i₃', hi₃'⟩; rcases mem_iUnion.mp hi₃' with ⟨i₄', hi₄'⟩
                rcases mem_iUnion.mp hi₄' with ⟨i₅', hi₅'⟩
                exact Or.inr (mem_iUnion.mpr ⟨i₃', mem_iUnion.mpr ⟨i₄', mem_iUnion.mpr ⟨i₅', ⟨x, hi₅', rfl⟩⟩⟩⟩)))
      hLift2 hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  let E_caps_h1 : Set M := ⋃ i₂ : (dec.r₂ i₁d).Outlet, E3 i₂
  have hE1_cpt : IsCompact E_caps_h1 := by
    have : Finite (dec.r₂ i₁d).Outlet := inferInstance
    have (a : (dec.r₂ i₁d).Outlet) : Finite (dec.r₃ i₁d a).Outlet := inferInstance
    have (a : (dec.r₂ i₁d).Outlet) (b : (dec.r₃ i₁d a).Outlet) : Finite (dec.r₄ i₁d a b).Outlet := inferInstance
    have (a : (dec.r₂ i₁d).Outlet) (b : (dec.r₃ i₁d a).Outlet) (c : (dec.r₄ i₁d a b).Outlet) :
        Finite (dec.r₅ i₁d a b c).Outlet := inferInstance
    exact isCompact_iUnion fun i₂ => isCompact_iUnion fun i₃ =>
      isCompact_iUnion fun i₄ => isCompact_iUnion fun i₅ => hE6_cpt _
  refine ⟨ρ_max, K_body, K_ext, E_caps_h1, hρmax_pos, hKb_cpt, hKb_sub, hKext_cpt, ?_, hE1_cpt,
    ?_, ?_, ?_, ?_, ?_, ?_, fun ρ_base hρ0 hρ_lt {b TW} c1 c2 c3 c4 c5 c6 {sgn} hs hb => ?_⟩
  · intro l
    refine Disjoint.mono_left hKext_sub ?_
    exact disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => hCc_open_base ⟨i₁d, i₂, i₃, i₄, i₅⟩ o l
  · intro x hx
    rcases mem_iUnion.mp hx with ⟨i₂, hi₂⟩
    rcases mem_iUnion.mp hi₂ with ⟨i₃, hi₃⟩
    rcases mem_iUnion.mp hi₃ with ⟨i₄, hi₄⟩
    rcases mem_iUnion.mp hi₄ with ⟨i₅, hi₅⟩
    rcases mem_iUnion.mp hi₅ with ⟨o, ho⟩
    exact mem_iUnion.mpr ⟨dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩, hCc_rng _ _ ho⟩
  · exact disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => hCc_colL _ _
  · intro l hkl
    exact disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => hCc_for _ _ l hkl
  · exact disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => hE6_disj_b5 _
  · intro j' hj'
    exact disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        hE6_disj_oth6 _ _ (fun h => hj' (congrArg Sigma.fst h))
  · intro x hx hnh1 l hbase
    by_cases hkl : k = l
    · subst hkl
      rcases mem_iUnion.mp hx with ⟨i₂, hi₂⟩
      rcases mem_iUnion.mp hi₂ with ⟨i₃, hi₃⟩
      rcases mem_iUnion.mp hi₃ with ⟨i₄, hi₄⟩
      rcases mem_iUnion.mp hi₄ with ⟨i₅, hi₅⟩
      rcases mem_iUnion.mp hi₅ with ⟨o, ho⟩
      let j : dec.Stage5Idx := ⟨i₁d, i₂, i₃, i₄, i₅⟩
      let t := dec.terminalToSigma.symm ⟨j, o⟩
      rcases hbase with ⟨z, hz | hL, rfl⟩ | hCol_pt
      · -- `z ∈ T6.tower.support`: decompose `z` into `body5Support ∪ ⋃ j', (dec.stage6 j').support`!
        have hz_cases : z ∈ dec.body5Support ∨ ∃ j' : dec.Stage5Idx, z ∈ (dec.stage6 j').support := by
          rw [dec.eq₁] at hz
          rcases hz with hr1 | hch1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr1))))
          · rcases mem_iUnion.mp hch1 with ⟨a₁, ha₁_m⟩
            rw [dec.eq₂ a₁] at ha₁_m
            rcases ha₁_m with hr2 | hch2
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a₁, hr2⟩)))))
            · rcases mem_iUnion.mp hch2 with ⟨a₂, ha₂_m⟩
              rw [dec.eq₃ a₁ a₂] at ha₂_m
              rcases ha₂_m with hr3 | hch3
              · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a₁, mem_iUnion.mpr ⟨a₂, hr3⟩⟩))))
              · rcases mem_iUnion.mp hch3 with ⟨a₃, ha₃_m⟩
                rw [dec.eq₄ a₁ a₂ a₃] at ha₃_m
                rcases ha₃_m with hr4 | hch4
                · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a₁, mem_iUnion.mpr ⟨a₂, mem_iUnion.mpr ⟨a₃, hr4⟩⟩⟩)))
                · rcases mem_iUnion.mp hch4 with ⟨a₄, ha₄_m⟩
                  rw [dec.eq₅ a₁ a₂ a₃ a₄] at ha₄_m
                  rcases ha₄_m with hr5 | hch5
                  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a₁, mem_iUnion.mpr ⟨a₂, mem_iUnion.mpr ⟨a₃, mem_iUnion.mpr ⟨a₄, hr5⟩⟩⟩⟩))
                  · rcases mem_iUnion.mp hch5 with ⟨a₅, ha₅_m⟩
                    rw [dec.eq₆ a₁ a₂ a₃ a₄ a₅] at ha₅_m
                    rcases ha₅_m with hr6 | hch6
                    · exact Or.inr ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, hr6⟩
                    · rcases mem_iUnion.mp hch6 with ⟨o', ho'⟩
                      rw [dec.leaf₆ a₁ a₂ a₃ a₄ a₅ o'] at ho'
                      have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible :=
                        dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ (dec.eq₅ a₁ a₂ a₃ a₄ ▸ (dec.eq₄ a₁ a₂ a₃ ▸
                          (dec.eq₃ a₁ a₂ ▸ (dec.eq₂ a₁ ▸ ha₁.sub a₁).sub a₂).sub a₃).sub a₄).sub a₅
                      have hsub : ((dec.h₆ a₁ a₂ a₃ a₄ a₅ o').attachingBoundary).support ⊆ (dec.stage6 ⟨a₁, a₂, a₃, a₄, a₅⟩).support := by
                        rw [(ha6'.entry o').framedCircle_image_eq]
                        exact ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior o'.1).trans (sdiff_subset.trans subset_union_left)
                      exact Or.inr ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, hsub ho'⟩
        rcases hz_cases with hz5 | ⟨j', hj'⟩
        · exact Set.disjoint_left.mp (hCc_b5 j o) ho ⟨z, hz5, rfl⟩
        · by_cases hjeq : j' = j
          · subst hjeq
            have hz_h1 : z ∈ (dec.h₁ i₁d).support :=
              dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂
                (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃
                  (dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄
                    (dec.eq₅ i₁d i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₅ i₁d i₂ i₃ i₄) i₅
                      (dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ Tower.stage (dec.h₆ i₁d i₂ i₃ i₄ i₅) hj'))))
            exact hnh1 ⟨z, hz_h1, rfl⟩
          · exact Set.disjoint_left.mp (hCc_oth6 j o j' hjeq) ho ⟨z, hj', rfl⟩
      · exact Set.disjoint_left.mp (hCc_colL j o) ho (Or.inr ⟨z, hL, rfl⟩)
      · exact Set.disjoint_left.mp (hCc_colL j o) ho (Or.inl hCol_pt)
    · rcases mem_iUnion.mp hx with ⟨i₂, hi₂⟩
      rcases mem_iUnion.mp hi₂ with ⟨i₃, hi₃⟩
      rcases mem_iUnion.mp hi₃ with ⟨i₄, hi₄⟩
      rcases mem_iUnion.mp hi₄ with ⟨i₅, hi₅⟩
      rcases mem_iUnion.mp hi₅ with ⟨o, ho⟩
      exact Set.disjoint_left.mp (hCc_for _ o l hkl) ho hbase
  · obtain ⟨G, η_col, hηcol0, hηcol_le, hG_col, hG_W, hG_body, hG_caps, hG_open, hG_rot⟩ :=
      hLiftTop ρ_base hρ0 hρ_lt c1 c2 c3 c4 c5 c6 hs hb
    refine ⟨G, η_col, hηcol0, hηcol_le, hG_col, hG_W, hG_body, hG_caps, hG_open, ?_⟩
    intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs
    rw [dec.eq₂ i₁d]
    exact hG_rot hc0 hc hβ0 hβ hρs0 hρs

end Stage1ChildModeIILift

/-! ## Section 4 — `K_proj` Disjointness from Any Closed Set Avoiding Circle `A` (`K_colL`!) -/

section KprojOutletAvoid

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- Given any closed set `Z_cl` disjoint from `Φ '' (r₁.outletCircle i₁d).support` (such as
`K_colL := range T6.collar ∪ T6.Φ '' T6.L`!), produces `ρ_z > 0` such that for EVERY fixed
`0 < ρ_tor < min ρ_z (1 / (16 * π))`, there exists `δ_φ > 0` so that for EVERY
`0 < α ≤ min (gropeShiftBound 4) (δ_φ / 2)` and `0 < ρ ≤ Real.sin α / 8`, the projected linking
annulus `S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' K_ann_dom)` is
**100% disjoint from `Z_cl`**! -/
theorem uniDrv_Kproj_disj_of_disj_outletCircle
    (r₁ : FramedSurface) (p_j : r₁.sites.sites) (f_tgt : TorusFactor)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hr₁_W : r₁.image ⊆ W)
    {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hZ_disj_circ : Disjoint Z_cl
      (Φ '' (r₁.outgoingBoundary (p_j, p1bStep3_swapFactor f_tgt)).support)) :
    ∃ ρ_z : ℝ, 0 < ρ_z ∧
      ∀ {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs}
        (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
        {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
        (hρtor_z : ρ_tor < ρ_z)
        (hS1_tor : ∀ z : Euc4, S₁.torusMap j z =
          Φ (r₁.chart (Prod.map (r₁.sites.torusInclusion p_j.1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z)))),
        ∃ δ_φ : ℝ, 0 < δ_φ ∧
          ∀ {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hα_φ : α ≤ δ_φ / 2)
            (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8),
            ∀ {b₁' : FramedDiskBoundary M K_obs} (S₁' : SmoothModelSurfaceStage4D b₁')
              (j' : Fin S₁'.toThickened.genus),
              (∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
                S₁'.torusMap j' (torusThickMap θ φ wv) =
                  match f_tgt with
                  | .first => S₁.torusMap j (torusThickMap φ θ (-wv))
                  | .second => S₁.torusMap j (torusThickMap θ φ wv)) →
              Disjoint Z_cl
                (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
                  {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
                    ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  classical
  let f_dual : TorusFactor := p1bStep3_swapFactor f_tgt
  obtain ⟨e_r, U_surf, _, U_tor, ρ_tube, _, _, he_eq, _, _, hρtube_pos, htube_sub,
      _, _, _, _, hUtor_o, hpt_Utor, hUtor_ch, hUtor_surf⟩ :=
    p1bStep3_oai_stage_openTube r₁ hWo hr₁_W
  -- Open neighborhood of `(f_dual.coordinateCircle '' univ) ×ˢ {0}` in `U_tor ×ˢ ball 0 ρ_tube`
  -- mapping under `Φ ∘ r₁.chart ∘ Prod.map (torusInclusion p_j) id` into `Z_clᶜ`!
  let ψ : twoTorus × ℂ → complexTwoSpace :=
    fun q => r₁.chart (r₁.sites.torusInclusion p_j.1 q.1, q.2)
  have hψ_cont : ContinuousOn ψ (U_tor ×ˢ ball (0 : ℂ) ρ_tube) := by
    have h1 : ContinuousOn (Prod.map (r₁.sites.torusInclusion p_j.1) id) (U_tor ×ˢ ball (0 : ℂ) ρ_tube) :=
      ((r₁.sites.diffeoOn_torusInclusion p_j.2).cont.mono hUtor_ch).prodMap continuousOn_id
    have h2 : MapsTo (Prod.map (r₁.sites.torusInclusion p_j.1) id) (U_tor ×ˢ ball (0 : ℂ) ρ_tube) e_r.source :=
      fun q hq => (htube_sub ⟨hUtor_surf p_j.1 p_j.2 ⟨q.1, hq.1, rfl⟩, hq.2⟩).1
    exact (he_eq ▸ e_r.continuousOn).comp h1 h2
  have hψ_W : MapsTo ψ (U_tor ×ˢ ball (0 : ℂ) ρ_tube) W :=
    fun q hq => (htube_sub ⟨hUtor_surf p_j.1 p_j.2 ⟨q.1, hq.1, rfl⟩, hq.2⟩).2
  let O_clean : Set (twoTorus × ℂ) := (U_tor ×ˢ ball (0 : ℂ) ρ_tube) ∩ (Φ ∘ ψ) ⁻¹' Z_clᶜ
  have hOclean_o : IsOpen O_clean :=
    ((hΦ_cd.continuousOn.comp hψ_cont hψ_W)).isOpen_inter_preimage
      (hUtor_o.prod isOpen_ball) hZ_cl.isOpen_compl
  let C_circ : Set twoTorus := Set.range f_dual.coordinateCircle
  have hCcirc_cpt : IsCompact C_circ := by
    have : CompactSpace unitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
    have hcc : Continuous f_dual.coordinateCircle := by
      cases f_tgt <;> dsimp [f_dual, p1bStep3_swapFactor, TorusFactor.coordinateCircle]
      · exact continuous_const.prodMk continuous_id
      · exact continuous_id.prodMk continuous_const
    exact isCompact_range hcc
  have hCcirc_sub : C_circ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ O_clean := by
    rintro ⟨t, w⟩ ⟨⟨θ, rfl⟩, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hpt : f_dual.coordinateCircle θ ∈ puncturedTorus :=
      axes_subset_puncturedTorus (coordinateCircle_axes f_dual θ)
    refine ⟨⟨hpt_Utor hpt, mem_ball_self hρtube_pos⟩, ?_⟩
    have hmem_bdy : ψ (f_dual.coordinateCircle θ, 0) ∈ (r₁.outgoingBoundary (p_j, f_dual)).support := by
      rw [FramedCircle.image_eq_range_circle]
      exact ⟨θ, congrFun (r₁.circle_outgoingBoundary (p_j, f_dual)) θ⟩
    exact Set.disjoint_right.mp hZ_disj_circ ⟨_, hmem_bdy, rfl⟩
  obtain ⟨U_c, V_c, hUc_o, hVc_o, hC_Uc, h0_Vc, hUV_clean⟩ :=
    generalized_tube_lemma hCcirc_cpt isCompact_singleton hOclean_o hCcirc_sub
  obtain ⟨δ_t, hδt_pos, hδt_thick⟩ := hCcirc_cpt.exists_thickening_subset_open hUc_o hC_Uc
  obtain ⟨ρ_z, hρz_pos, hρz_sub⟩ := Metric.isOpen_iff.mp hVc_o (0 : ℂ) (h0_Vc rfl)
  refine ⟨ρ_z, hρz_pos, fun {K_obs b₁} S₁ j {ρ_tor} hρtor0 hρtor_le hρtor_z hS1_tor => ?_⟩
  let lam : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Continuity of `φ_a ↦ p1bStep3_pinchBridgeCircle lam (rotAngle2D φ_a torusAntiE0)` at `0`:
  let g_φ : ℝ → unitCircle := fun φ_a =>
    p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
      ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩)
  have hgφ_cont : Continuous g_φ := by
    have hrot : Continuous (fun φ_a : ℝ => rotAngle2D φ_a torusAntiE0) := by
      have heq : (fun φ_a : ℝ => rotAngle2D φ_a torusAntiE0) =
          fun φ_a => WithLp.toLp 2 ![-Real.cos φ_a, -Real.sin φ_a] := by
        funext φ_a; exact rotAngle2D_torusAntiE0 φ_a
      rw [heq]
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos.neg; exact Real.continuous_sin.neg])
    exact (uniDual_pinchBridgeCircle_continuous hlam0 hlam1).comp
      (unitCircleEquivBoundaryS1_A9.symm.continuous.comp (hrot.subtype_mk _))
  have hgφ_0 : g_φ 0 = (1 : unitCircle) := by
    dsimp only [g_φ]
    have h0 : (⟨rotAngle2D 0 torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩ : BoundaryS1) =
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩ := Subtype.ext (rotAngle2D_zero _)
    rw [h0, p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam, circleParam_zero]
  obtain ⟨δ_φ, hδφ_pos, hδφ_ball⟩ := Metric.continuousAt_iff.mp hgφ_cont.continuousAt δ_t hδt_pos
  refine ⟨δ_φ, hδφ_pos, fun {α ρ} hα0 hα16 hα_φ hρ0 hρ {b₁'} S₁' j' hS1'_tor => ?_⟩
  rw [Set.disjoint_right]
  rintro _ ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, rfl⟩ hZ
  rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv] at hZ
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set θ : Euc2 := ‖u‖⁻¹ • u
  set s : ℝ := 2 * (‖u‖ - 1)
  set φ_a : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
  set φ : Euc2 := rotAngle2D φ_a torusAntiE0
  set wv : Euc2 := rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0) torusBaseE0
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
  have hφ1 : ‖φ‖ = 1 := by dsimp only [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
  have hwv1 : ‖wv‖ = 1 := by dsimp only [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφa_lt : |φ_a| < δ_φ := by
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα0.le
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsum : |Real.sin α + ρ * v 1| ≤ 2 * α := by
      calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
        _ = Real.sin α + ρ * |v 1| := by rw [abs_of_pos hsin_pos, abs_mul, abs_of_pos hρ0]
        _ ≤ 2 * α := by nlinarith only [hsin_le, hρ, hv1, hρ0, abs_nonneg (v 1)]
    dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith only [hs_abs, hsum, hα_φ, hδφ_pos, hα0, abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
  have hgφ_dist : dist (g_φ φ_a) (1 : unitCircle) < δ_t := by
    rw [← hgφ_0]; exact hδφ_ball (by simpa [Real.dist_eq] using hφa_lt)
  let θ_c : unitCircle := p1bStep3_pinchBridgeCircle lam
    (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩)
  rw [hS1'_tor θ φ wv hθ1 hφ1 hwv1.le] at hZ
  cases f_tgt
  · -- `f_tgt = .first`, `f_dual = .second`: `S₁.torusMap j (torusThickMap φ θ (-wv))`
    dsimp only at hZ; rw [hS1_tor] at hZ
    have hnv0 : |(-wv) 0| < 2 := by
      have h : |(-wv) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-wv) 0).trans (by rw [norm_neg]; exact hwv1.le)
      linarith
    have hnv1 : |(-wv) 1| < 2 := by
      have h : |(-wv) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-wv) 1).trans (by rw [norm_neg]; exact hwv1.le)
      linarith
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hφ1 hθ1 hnv0 hnv1] at hZ
    have ht_U : (g_φ φ_a, θ_c) ∈ U_c := by
      refine hδt_thick (Metric.mem_thickening_iff.mpr ⟨f_dual.coordinateCircle θ_c, ⟨θ_c, rfl⟩, ?_⟩)
      dsimp only [f_dual, p1bStep3_swapFactor, TorusFactor.coordinateCircle, TorusFactor.permute]
      simp only [Prod.dist_eq, Prod.swap, dist_self]
      exact max_lt hgφ_dist hδt_pos
    have hw_V : p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (-wv)) ∈ V_c := by
      refine hρz_sub (mem_ball_zero_iff.mpr ?_)
      simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-wv)‖ < ρ_z
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, norm_neg, hwv1, mul_one]
      exact hρtor_z
    exact (hUV_clean (show ((g_φ φ_a, θ_c), p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (-wv))) ∈ U_c ×ˢ V_c from
      ⟨ht_U, hw_V⟩)).2 hZ
  · -- `f_tgt = .second`, `f_dual = .first`: `S₁.torusMap j (torusThickMap θ φ wv)`
    dsimp only at hZ; rw [hS1_tor] at hZ
    have hv0 : |wv 0| < 2 := by
      have h : |wv 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 0).trans hwv1.le
      linarith
    have hv1 : |wv 1| < 2 := by
      have h : |wv 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 1).trans hwv1.le
      linarith
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hθ1 hφ1 hv0 hv1] at hZ
    have ht_U : (θ_c, g_φ φ_a) ∈ U_c := by
      refine hδt_thick (Metric.mem_thickening_iff.mpr ⟨f_dual.coordinateCircle θ_c, ⟨θ_c, rfl⟩, ?_⟩)
      dsimp only [f_dual, p1bStep3_swapFactor, TorusFactor.coordinateCircle, TorusFactor.permute]
      simp only [Prod.dist_eq, id_eq, dist_self]
      exact max_lt hδt_pos hgφ_dist
    have hw_V : p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 wv) ∈ V_c := by
      refine hρz_sub (mem_ball_zero_iff.mpr ?_)
      simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 wv‖ < ρ_z
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, hwv1, mul_one]
      exact hρtor_z
    exact (hUV_clean (show ((θ_c, g_φ φ_a), p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 wv)) ∈ U_c ×ˢ V_c from
      ⟨ht_U, hw_V⟩)).2 hZ

end KprojOutletAvoid

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniDrv_swapAB_for_factor
#print axioms Poincare4DModern.Core.uniDrv_stage6_outlet_disj_body5_and_other6
#print axioms Poincare4DModern.Core.uniDrv_compress_cap7_for_modeII
#print axioms Poincare4DModern.Core.uniDrv_lift_stage1_child_modeII_extCollar
#print axioms Poincare4DModern.Core.uniDrv_Kproj_disj_of_disj_outletCircle
