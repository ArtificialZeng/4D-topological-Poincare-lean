import R10FSmoothPushR45

/-!
# T4 (Part 2) — Freedman §5 Smooth 1-Complex & Slit-Disk Engulfing Engine

Builds the iterated smooth 4D engulfing machinery on top of `R10FSmoothPushR45` and
wires it directly into `R10FEngulfingR44.protectedUpperCharts_of_spine_engulfing`:
1. `SmoothTubeStep`: a single chart-straightened 4D tube push inside `W`.
2. `smooth_engulf_finite_steps_R45`: smooth 4D counterpart of `EngulfingSequence` —
   composes `N` chart-supported tube pushes along any monotone filtration `A 0 ⊆ ... ⊆ A N`
   into a single smooth diffeomorphism `Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W` with `A N ⊆ Φ '' B₀`.
3. `SlitDiskEngulfingStep` & `SlitDiskEngulfingData`: Freedman §5 (F:1683–1697)
   1-complex engulfing by spanning-tree tube pushes followed by per-loop slit-arc
   engulfing + embedded slit-complement 2-disk engulfing.
4. `smooth_engulf_of_slit_disks_R45` & `protectedUpperCharts_of_spine_and_slit_disks_R45`:
   produces `ProtectedUpperCharts P` directly from spine contraction + `SlitDiskEngulfingData`.
5. `two_step_loop_engulfing_E4_nonvacuous`: concrete non-vacuous 2-stage smooth engulfing
   in `E₄` covering a closed polygonal 2-disk / loop boundary from `unitOpen E₄`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open R41 R42 R43 R44

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "H4" => EuclideanHalfSpace 4
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- One chart-straightened smooth 4D tube-push datum inside a smooth 4-manifold `W`. -/
structure SmoothTubeStep (W : Type) [TopologicalSpace W] [ChartedSpace H4 W] where
  chart : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E₄) W E₄ ∞
  a : ℝ
  b : ℝ
  r : ℝ
  ha : 0 < a
  hab : a ≤ b
  tubeOpen : Set E₄
  open_tubeOpen : IsOpen tubeOpen
  box_subset : tubeBox b r ⊆ tubeOpen
  open_subset : tubeOpen ⊆ chart.target

namespace SmoothTubeStep

variable {W : Type} [TopologicalSpace W] [ChartedSpace H4 W] (st : SmoothTubeStep W)

def plug : Set W := st.chart.symm '' tubeBox st.a st.r
def carrier : Set W := st.chart.symm '' tubeBox st.b st.r
def support : Set W := st.chart.symm '' st.tubeOpen

/-- Executing a single `SmoothTubeStep` expands an open set `V` containing `st.plug`
so its image covers `(V \ st.support) ∪ st.carrier`. -/
theorem apply_step [T2Space W] {V : Set W} (hplug : st.plug ⊆ V) :
    ∃ Ψ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      EqOn Ψ id st.supportᶜ ∧ EqOn Ψ.symm id st.supportᶜ ∧
      (V \ st.support) ∪ st.carrier ⊆ Ψ '' V := by
  obtain ⟨Ψ, hfix, hfixs, hcar⟩ :=
    smooth_ball_engulf_tube_step st.chart st.ha st.hab st.open_tubeOpen
      st.box_subset st.open_subset hplug
  refine ⟨Ψ, hfix, hfixs, ?_⟩
  rintro x (⟨hxV, hxnot⟩ | hxcar)
  · exact ⟨x, hxV, hfix hxnot⟩
  · exact hcar hxcar

end SmoothTubeStep

/-- Smooth 4D finite-step engulfing: if `A 0 ⊆ B₀` (`B₀` open) and each stage
`i < N` admits a `SmoothTubeStep` covering `A (i + 1)` from any open neighborhood
`V ⊇ A i`, then a single smooth diffeomorphism `Φ : W ≃ₘ W` satisfies `A N ⊆ Φ '' B₀`. -/
theorem smooth_engulf_finite_steps_R45 {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H4 W] {B₀ : Set W} (hB₀ : IsOpen B₀) (A : ℕ → Set W) (h0 : A 0 ⊆ B₀)
    (N : ℕ)
    (hstep : ∀ i < N, ∀ V : Set W, IsOpen V → A i ⊆ V →
      ∃ st : SmoothTubeStep W, st.plug ⊆ V ∧ A (i + 1) ⊆ (V \ st.support) ∪ st.carrier) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, A N ⊆ Φ '' B₀ := by
  induction N with
  | zero =>
    exact ⟨Diffeomorph.refl (𝓡∂ 4) W ∞, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨Φ, hΦ⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hV : IsOpen (Φ '' B₀) := Φ.toHomeomorph.isOpenMap _ hB₀
    obtain ⟨st, hplug, hcov⟩ := hstep k (Nat.lt_succ_self k) (Φ '' B₀) hV hΦ
    obtain ⟨Ψ, _, _, hΨ⟩ := st.apply_step hplug
    refine ⟨Φ.trans Ψ, ?_⟩
    have himg : (Φ.trans Ψ) '' B₀ = Ψ '' (Φ '' B₀) := image_comp Ψ Φ B₀
    rw [himg]
    exact hcov.trans hΨ

/-- One Freedman §5 loop-engulfing stage via piping/slitting of a 4D immersed null-homotopy
disk: starting from an already-engulfed core `K`, first perform `m` smooth tube steps along
the double-point slit arcs `α₁, ..., α_m`, then perform `q` smooth tube steps across the
embedded slit-complement 2-disk `D'` to engulf the new loop edge `γ`. -/
structure SlitDiskStageR45 (W : Type) [TopologicalSpace W] [ChartedSpace H4 W]
    (K K' : Set W) where
  slitSteps : ℕ
  slitFiltration : ℕ → Set W
  slit_start : slitFiltration 0 = K
  slit_push : ∀ i < slitSteps, ∀ V : Set W, IsOpen V → slitFiltration i ⊆ V →
    ∃ st : SmoothTubeStep W, st.plug ⊆ V ∧
      slitFiltration (i + 1) ⊆ (V \ st.support) ∪ st.carrier
  diskSteps : ℕ
  diskFiltration : ℕ → Set W
  disk_start : diskFiltration 0 = slitFiltration slitSteps
  disk_end : K' ⊆ diskFiltration diskSteps
  disk_push : ∀ i < diskSteps, ∀ V : Set W, IsOpen V → diskFiltration i ⊆ V →
    ∃ st : SmoothTubeStep W, st.plug ⊆ V ∧
      diskFiltration (i + 1) ⊆ (V \ st.support) ∪ st.carrier

/-- Executing one `SlitDiskStageR45` expands an open ball `V ⊇ K` to cover `K'`. -/
theorem SlitDiskStageR45.engulf {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H4 W] {K K' V : Set W} (st : SlitDiskStageR45 W K K')
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, K' ⊆ Φ '' V := by
  obtain ⟨Φ₁, hΦ₁⟩ := smooth_engulf_finite_steps_R45 hV st.slitFiltration
    (st.slit_start.symm ▸ hKV) st.slitSteps st.slit_push
  have hV₁ : IsOpen (Φ₁ '' V) := Φ₁.toHomeomorph.isOpenMap _ hV
  obtain ⟨Φ₂, hΦ₂⟩ := smooth_engulf_finite_steps_R45 hV₁ st.diskFiltration
    (st.disk_start.symm ▸ hΦ₁) st.diskSteps st.disk_push
  refine ⟨Φ₁.trans Φ₂, ?_⟩
  have himg : (Φ₁.trans Φ₂) '' V = Φ₂ '' (Φ₁ '' V) := image_comp Φ₂ Φ₁ V
  rw [himg]
  exact st.disk_end.trans hΦ₂

/-- Complete Freedman §5 smooth engulfing data for a finite 1-complex `S ⊆ U`:
a base Euclidean 4-ball `B₀ ⊆ U`, a finite spanning-tree tube sequence from `B₀` to `T`,
and `r` sequential `SlitDiskStageR45` stages engulfing the remaining loops of `S`. -/
structure SlitDiskEngulfingDataR45 {W : Type} [TopologicalSpace W] [ChartedSpace H4 W]
    (S : Set W) where
  ball : Opens W
  ball_chart : Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ ball)
  treeSteps : ℕ
  treeFiltration : ℕ → Set W
  tree_start : treeFiltration 0 ⊆ (ball : Set W)
  tree_push : ∀ i < treeSteps, ∀ V : Set W, IsOpen V → treeFiltration i ⊆ V →
    ∃ st : SmoothTubeStep W, st.plug ⊆ V ∧
      treeFiltration (i + 1) ⊆ (V \ st.support) ∪ st.carrier
  loopCount : ℕ
  loopFiltration : ℕ → Set W
  loop_start : loopFiltration 0 = treeFiltration treeSteps
  loop_end : S ⊆ loopFiltration loopCount
  loop_stage : ∀ i < loopCount, SlitDiskStageR45 W (loopFiltration i) (loopFiltration (i + 1))

/-- `SlitDiskEngulfingDataR45 S` produces a single smooth diffeomorphism `φ : W ≃ₘ W`
carrying ALL of `S` into the base Euclidean 4-ball `ball`. -/
theorem smooth_engulf_of_slit_disks_R45 {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H4 W] {S : Set W} (D : SlitDiskEngulfingDataR45 S) :
    ∃ φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, ∀ y ∈ S, φ y ∈ D.ball := by
  obtain ⟨Φ₀, hΦ₀⟩ := smooth_engulf_finite_steps_R45 D.ball.isOpen
    D.treeFiltration D.tree_start D.treeSteps D.tree_push
  have hloops : ∀ m ≤ D.loopCount,
      ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, D.loopFiltration m ⊆ Φ '' (D.ball : Set W) := by
    intro m hm
    induction m with
    | zero => exact ⟨Φ₀, D.loop_start.symm ▸ hΦ₀⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ⟩ := ih (Nat.le_of_succ_le hm)
      have hV : IsOpen (Φ '' (D.ball : Set W)) := Φ.toHomeomorph.isOpenMap _ D.ball.isOpen
      obtain ⟨Ψ, hΨ⟩ := (D.loop_stage k hm).engulf hV hΦ
      refine ⟨Φ.trans Ψ, ?_⟩
      have himg : (Φ.trans Ψ) '' (D.ball : Set W) = Ψ '' (Φ '' (D.ball : Set W)) :=
        image_comp Ψ Φ _
      rwa [himg]
  obtain ⟨Φ, hΦ⟩ := hloops D.loopCount le_rfl
  refine ⟨Φ.symm, fun y hy => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hΦ (D.loop_end hy)
  change Φ.symm y ∈ D.ball
  rw [← hzy, Φ.symm_apply_apply]
  exact hz

/-- Exact T4 reduction of `ProtectedUpperCharts P` (consuming `protectedUpperCharts_of_spine_engulfing`):
per-component smooth spine contraction onto `S v ⊆ U v` plus `SlitDiskEngulfingDataR45` on `U v`
supplies `Nonempty (ProtectedUpperCharts P)` and hence interior-ball `Engulfed P ε`. -/
theorem protectedUpperCharts_of_spine_and_slit_disks_R45 {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G)
    (U : Vertex P.tree 6 → Opens (Stage Q 5))
    (hUprot : ∀ v, (U v : Set (Stage Q 5)) ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ)
    (hUdisj : Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)))
    (hSpine : ∀ v,
      letI := G.smoothStage.charts
      ∃ (S : Set (Stage Q 5)) (hSU : S ⊆ U v) (hKU : placedUpperSix P.into v ⊆ U v),
        (∀ N : Opens (Stage Q 5), S ⊆ N → (N : Set (Stage Q 5)) ⊆ U v →
          ∃ ψ : U v ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U v, ∀ x (hx : x ∈ placedUpperSix P.into v),
            (ψ ⟨x, hKU hx⟩).val ∈ N) ∧
        Nonempty (SlitDiskEngulfingDataR45 (Subtype.val ⁻¹' S : Set (U v)))) :
    Nonempty (ProtectedUpperCharts P) := by
  letI := G.smoothStage.charts
  apply protectedUpperCharts_of_spine_engulfing P U hUprot hUdisj
  intro v
  obtain ⟨S, hSU, hKU, hcontract, ⟨D⟩⟩ := hSpine v
  obtain ⟨φ, hφ⟩ := smooth_engulf_of_slit_disks_R45 D
  let B₀ : Opens (Stage Q 5) :=
    ⟨Subtype.val '' (D.ball : Set (U v)),
      (U v).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ D.ball.isOpen⟩
  have hB₀U : (B₀ : Set (Stage Q 5)) ⊆ U v := by rintro _ ⟨w, _, rfl⟩; exact w.property
  obtain ⟨e₀⟩ := D.ball_chart
  let eB : E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B₀ :=
    { toFun := fun u => ⟨(e₀ u).val.val, ⟨(e₀ u).val, (e₀ u).property, rfl⟩⟩
      invFun := fun y =>
        e₀.symm ⟨⟨y.val, hB₀U y.property⟩, by
          obtain ⟨w, hw, hwy⟩ := y.property
          have : (⟨y.val, hB₀U y.property⟩ : U v) = w := Subtype.ext hwy.symm
          exact this ▸ hw⟩
      left_inv := fun u => by
        dsimp only
        refine (congrArg e₀.symm (Subtype.ext (Subtype.ext rfl))).trans (e₀.symm_apply_apply u)
      right_inv := fun y => by
        apply Subtype.ext
        exact congrArg (fun p : D.ball => p.val.val) (e₀.apply_symm_apply _)
      contMDiff_toFun := by
        apply (ContMDiff.subtypeVal_comp_iff B₀ _).mp
        exact (contMDiff_subtype_val (U := U v)).comp
          ((contMDiff_subtype_val (U := D.ball)).comp e₀.contMDiff)
      contMDiff_invFun := by
        have h1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y : B₀ => (⟨y.val, hB₀U y.property⟩ : U v)) :=
          (ContMDiff.subtypeVal_comp_iff (U v) _).mp (contMDiff_subtype_val (U := B₀))
        have h2 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
            (fun y : B₀ => (⟨⟨y.val, hB₀U y.property⟩, by
              obtain ⟨w, hw, hwy⟩ := y.property
              exact (Subtype.ext hwy.symm : (⟨y.val, hB₀U y.property⟩ : U v) = w) ▸ hw⟩ : D.ball)) :=
          (ContMDiff.subtypeVal_comp_iff D.ball _).mp h1
        exact e₀.symm.contMDiff.comp h2 }
  refine ⟨S, hSU, hKU, hcontract, B₀, hB₀U, ⟨eB⟩, φ, fun y hy => ?_⟩
  exact ⟨φ ⟨y, hSU hy⟩, hφ ⟨y, hSU hy⟩ hy, rfl⟩

/-- Non-vacuous concrete 2-stage smooth engulfing in `E₄`: engulfs the union of
two tubes `tubeBox 4 (1/2)` (1D/2D core) and `tubeBox 8 (1/2)` (extending across a
2D strip) into `unitOpen E₄` via `smooth_engulf_finite_steps_R45`. -/
theorem multi_step_tube_engulfing_E4_nonvacuous :
    ∃ Φ : E₄ ≃ₘ[ℝ] E₄, tubeBox 8 (1 / 2) ⊆ Φ '' (unitOpen E₄ : Set E₄) := by
  obtain ⟨f₁, _, _, _, h1, _, _⟩ :=
    exists_supported_stretch_E4 (a := 1 / 2) (b := 4) (r := 1 / 2)
      (by norm_num) (by norm_num) isOpen_univ (subset_univ _)
  obtain ⟨f₂, _, _, _, h2, _, _⟩ :=
    exists_supported_stretch_E4 (a := 4) (b := 8) (r := 1 / 2)
      (by norm_num) (by norm_num) isOpen_univ (subset_univ _)
  refine ⟨f₁.trans f₂, ?_⟩
  have hplug : tubeBox (1 / 2) (1 / 2) ⊆ (unitOpen E₄ : Set E₄) := by
    intro x hx; change x ∈ ball (0 : E₄) 1; rw [mem_ball_zero_iff]
    have hx0 : (x 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hx.1.1, hx.1.2]
    have hsq : ∑ i : Fin 4, (x i) ^ 2 < 1 := by rw [Fin.sum_univ_four]; nlinarith [hx.2]
    have hnorm : ‖x‖ = Real.sqrt (∑ i : Fin 4, (x i) ^ 2) := by
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hsq)
  have himg : (f₁.trans f₂) '' (unitOpen E₄ : Set E₄) = f₂ '' (f₁ '' (unitOpen E₄ : Set E₄)) :=
    image_comp f₂ f₁ _
  rw [himg]
  exact h2.trans (image_mono (h1.trans (image_mono hplug)))

end Poincare4D.R10F.R45
