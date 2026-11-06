import TypeIIOpenRoomTarget
import TypeIIStagePlacement
import DesignOpenCharts
import WhiteheadStages
import WhiteheadSpanningDiskFlat

/-!
# CL-ACTUAL-TYPE-II-OPEN-ROOM: proofs

`E = levelProd ((mirror.trans Ψ).trans e) (refl ℝ)` is built from three pieces:
- the mirror homeomorphism of `S¹ × ℂ` for the flag `s ^^ true`;
- the S4d child homeomorphism `Ψ` with `Ψ (toPair b) = toPair (childChart (T.sign D v) k b)`
  (`childOpenChart_holds`);
- the S4d parent stage chart `e` at `(D, v)` with `{‖x.2‖ ≤ 2} ⊆ e.source` and
  `e (toPair a) = toPair (stdPath T D v a)` (`openStageChart_holds`).

On the prototype region, `Ψ` lands in `toPair '' interiorP` (`childChart_interior`), inside the source of `e`, so the
region lies in `E.source`, and there `E` is the same-child `stagePlacement` (`stagePlacement_of_le`). Flatness is
`isFlatTwoCell_boxLift` transported by `flat_image_of_openOn`, a verbatim copy of `IsFlatTwoCell.image_of_openOn`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOpenRoom

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement mirrorIf place stagePlacement_of_le)

/-! ### Flatness transfer (copied with attribution)

The section below is copied VERBATIM from Claude's `shrinking/WhiteheadPlacedFlat.lean` (commit `0a82af9f6`), lines
34 to the end of `IsFlatTwoCell.image_of_openOn`. The only change is the rename to `flat_image_of_openOn`. It is
copied because `WhiteheadPlacedFlat` imports `WhiteheadLimitQuotient`, whose import closure (Cantor-exit / Codex
prototype contract / DeepSeek Cantor-gap objects) is not on this scope's LEAN_PATH. The copy depends only on
`ChartPlaneFlat` and `FlatCellStar`. -/

local notation "ℝ⁴" => Poincare4D.BingShrinking.E4

namespace FlatCopy

open Set Metric Real Topology Function
open Poincare4D.BingShrinking Poincare4D.BingShrinking.Whitehead

section ThinReparam

/-- The normal shrink `(t, (y, w)) ↦ (c t, (c y, w))` in the coordinates of `coordHomeo`. -/
def normalShrink (c : ℝ) (hc : c ≠ 0) : ℝ × (ℝ × ℂ) ≃ₜ ℝ × (ℝ × ℂ) :=
  (Homeomorph.mulLeft₀ c hc).prodCongr ((Homeomorph.mulLeft₀ c hc).prodCongr (Homeomorph.refl ℂ))

theorem normalShrink_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × (ℝ × ℂ)) :
    normalShrink c hc p = (c * p.1, (c * p.2.1, p.2.2)) := rfl

/-- The homeomorphism of `ℝ⁴` shrinking the two normal coordinates by `c`. -/
def normalShrinkE (c : ℝ) (hc : c ≠ 0) : ℝ⁴ ≃ₜ ℝ⁴ :=
  coordHomeo.trans ((normalShrink c hc).trans coordHomeo.symm)

theorem normalShrinkE_of_plane (c : ℝ) (hc : c ≠ 0) {y : ℝ⁴} (hy : y ∈ plane) : normalShrinkE c hc y = y := by
  have h : normalShrink c hc (coordHomeo y) = coordHomeo y := by
    rw [normalShrink_apply, coordHomeo_apply, hy.1, hy.2, mul_zero]
  show coordHomeo.symm (normalShrink c hc (coordHomeo y)) = y
  rw [h, coordHomeo.symm_apply_apply]

theorem coordHomeo_symm_apply' (p : ℝ × (ℝ × ℂ)) : coordHomeo.symm p = !₂[p.2.2.re, p.2.2.im, p.2.1, p.1] := rfl

theorem normalShrinkE_apply (c : ℝ) (hc : c ≠ 0) (y : ℝ⁴) :
    normalShrinkE c hc y = !₂[y 0, y 1, c * y 2, c * y 3] := by
  show coordHomeo.symm (normalShrink c hc (coordHomeo y)) = _
  rw [normalShrink_apply, coordHomeo_apply, coordHomeo_symm_apply']
  simp

theorem isCompact_planeDisk : IsCompact (plane ∩ closedBall (0 : ℝ⁴) 1) :=
  (isCompact_closedBall (0 : ℝ⁴) 1).inter_left isClosed_plane

theorem sq_norm_E4 (y : ℝ⁴) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

theorem sq_norm_vec4 (a b c d : ℝ) : ‖(!₂[a, b, c, d] : ℝ⁴)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [sq_norm_E4]
  simp

theorem dist_vec4 (a b c d a' b' c' d' : ℝ) :
    dist (!₂[a, b, c, d] : ℝ⁴) !₂[a', b', c', d'] =
      √((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 + (d - d') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
  simp [Real.dist_eq, sq_abs]

/-- **A thin reparametrization of `ℝ⁴`.** For every open `V ⊆ ℝ⁴` containing the plane disk there is an open
embedding `τ : ℝ⁴ → ℝ⁴` with range in `V` carrying the plane disk onto itself. -/
theorem exists_thin_reparam {V : Set ℝ⁴} (hV : IsOpen V) (hDV : plane ∩ closedBall (0 : ℝ⁴) 1 ⊆ V) :
    ∃ τ : ℝ⁴ → ℝ⁴, IsOpenEmbedding τ ∧
      τ '' (plane ∩ closedBall (0 : ℝ⁴) 1) = plane ∩ closedBall (0 : ℝ⁴) 1 ∧ range τ ⊆ V := by
  obtain ⟨ε, hε, hthick⟩ := isCompact_planeDisk.exists_thickening_subset_open hV hDV
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε'def]; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε'def]; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε'def]; exact min_le_left _ _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 / ε' := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = √(1 + 1 / M ^ 2) := ⟨_, rfl⟩
  have hM2 : 1 / M ^ 2 = ε' ^ 2 / 4 := by rw [hMdef]; field_simp; norm_num
  have hK1 : 1 < K := by
    rw [hKdef, Real.lt_sqrt zero_le_one]
    have : 0 < 1 / M ^ 2 := by positivity
    linarith
  have hKpos : 0 < K := zero_lt_one.trans hK1
  have hKle : K ≤ 1 + ε' / 8 := by
    rw [hKdef, ← Real.sqrt_sq (show (0 : ℝ) ≤ 1 + ε' / 8 by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hM2]
    nlinarith
  have hnorm : ∀ x, ‖compress M x‖ < K := fun x => hKdef ▸ norm_compress_lt hM x
  set c : ℝ := ε' / 8 with hcdef
  have hc : 0 < c := by positivity
  set τ : ℝ⁴ → ℝ⁴ := normalShrinkE c hc.ne' ∘ compress M with hτdef
  refine ⟨τ, ?_, ?_, ?_⟩
  · exact (normalShrinkE c hc.ne').isOpenEmbedding.comp
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_compress M) (injective_compress hM)
        (isOpenMap_compress hM))
  · rw [hτdef, image_comp, compress_image_planeDisk hM]
    have hfix : EqOn (normalShrinkE c hc.ne') id (plane ∩ closedBall (0 : ℝ⁴) 1) := fun y hy =>
      normalShrinkE_of_plane c hc.ne' hy.1
    rw [hfix.image_eq, image_id]
  · rintro _ ⟨x, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    set y := compress M x with hydef
    have hy := hnorm x
    have hyK : ‖y‖ ^ 2 < K ^ 2 := by
      have := norm_nonneg y
      nlinarith
    have hsq := sq_norm_E4 y
    refine ⟨!₂[y 0 / K, y 1 / K, 0, 0], ⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), sq_norm_vec4, div_pow, div_pow]
      have hK2 : 0 < K ^ 2 := by positivity
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero, ← add_div, div_le_one hK2]
      nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
    · have hτx : τ x = !₂[y 0, y 1, c * y 2, c * y 3] := normalShrinkE_apply c hc.ne' y
      rw [hτx, dist_vec4, Real.sqrt_lt' hε]
      -- the in-plane defect `1 - 1/K` is at most `c`
      set u : ℝ := 1 - 1 / K with hudef
      have hu0 : 0 ≤ u := by
        rw [hudef, sub_nonneg, div_le_one hKpos]; exact hK1.le
      have huc : u ≤ c := by
        have h1 : u = (K - 1) / K := by rw [hudef]; field_simp
        rw [h1]
        exact (div_le_self (by linarith) hK1.le).trans (by linarith)
      have e0 : y 0 - y 0 / K = u * y 0 := by rw [hudef]; ring
      have e1 : y 1 - y 1 / K = u * y 1 := by rw [hudef]; ring
      rw [e0, e1, sub_zero, sub_zero]
      have hc8 : c ≤ 1 / 8 := by rw [hcdef]; linarith
      have hu2 : u ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hu0 huc 2
      have hb : (u * y 0) ^ 2 + (u * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 ≤ c ^ 2 * ‖y‖ ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      have hcK : c ^ 2 * ‖y‖ ^ 2 ≤ c ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hyK.le (by positivity)
      have hK2 : K ^ 2 ≤ 4 := by nlinarith
      have hfin : c ^ 2 * K ^ 2 < ε ^ 2 := by
        have : c ^ 2 * K ^ 2 ≤ c ^ 2 * 4 := mul_le_mul_of_nonneg_left hK2 (by positivity)
        have hcε : c < ε / 2 := by rw [hcdef]; linarith
        nlinarith
      linarith

end ThinReparam

/-! ### Flat 2-cells under maps that are open embeddings near the cell -/

/-- **Flat 2-cells persist under local open embeddings.** If `f` is continuous, injective and open on an open
`U ⊇ C`, then the image of a flat 2-cell `C` is a flat 2-cell. -/
theorem flat_image_of_openOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X}
    (hC : IsFlatTwoCell C) {U : Set X} (hU : IsOpen U) (hCU : C ⊆ U) {f : X → Y} (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hopen : ∀ V : Set X, IsOpen V → V ⊆ U → IsOpen (f '' V)) : IsFlatTwoCell (f '' C) := by
  obtain ⟨φ, hφ, hφD⟩ := hC
  have hV : IsOpen (φ ⁻¹' U) := hφ.continuous.isOpen_preimage _ hU
  have hDV : plane ∩ closedBall (0 : ℝ⁴) 1 ⊆ φ ⁻¹' U := fun x hx => hCU (hφD ▸ mem_image_of_mem φ hx)
  obtain ⟨τ, hτ, hτD, hτV⟩ := exists_thin_reparam hV hDV
  have hmem : ∀ x, φ (τ x) ∈ U := fun x => hτV (mem_range_self x)
  refine ⟨fun x => f (φ (τ x)), ?_, ?_⟩
  · have hcont : Continuous fun x => f (φ (τ x)) := hf.comp_continuous (hφ.continuous.comp hτ.continuous) hmem
    have hinj' : Injective fun x => f (φ (τ x)) := fun x x' h =>
      hτ.injective (hφ.injective (hinj (hmem x) (hmem x') h))
    have hop : IsOpenMap fun x => f (φ (τ x)) := by
      intro W hW
      have h1 : IsOpen (φ '' (τ '' W)) := hφ.isOpenMap _ (hτ.isOpenMap _ hW)
      have h2 : φ '' (τ '' W) ⊆ U := by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact hmem x
      have h3 : (fun x => f (φ (τ x))) '' W = f '' (φ '' (τ '' W)) := by rw [image_image, image_image]
      rw [h3]
      exact hopen _ h1 h2
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj' hop
  · have h3 : (fun x => f (φ (τ x))) '' (plane ∩ closedBall (0 : ℝ⁴) 1) =
        f '' (φ '' (τ '' (plane ∩ closedBall (0 : ℝ⁴) 1))) := by rw [image_image, image_image]
    rw [h3, hτD, hφD]

end FlatCopy

/-! ### The mirror of `S¹ × ℂ` -/

/-- The mirror `(θ, w) ↦ (θ, conj w)` when the flag is set. -/
def mirrorH (m : Bool) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  if m then (Homeomorph.refl Real.Angle).prodCongr Complex.conjCLE.toHomeomorph else Homeomorph.refl _

theorem mirrorH_toPair (m : Bool) (b : Parameters) : mirrorH m (toPair b) = toPair (mirrorIf m b) := by
  cases m
  · rfl
  · rfl

/-! ### The open room -/

theorem exists_room (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    ∃ E : OpenPartialHomeomorph Ambient Ambient,
      {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
      (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
      (∀ x ∈ E.source, (E x).2.1 = x.2.1) := by
  obtain ⟨Ψ, hΨ⟩ := Poincare4D.ActualDesignOpenCharts.childOpenChart_holds (T.sign D (T.children D w).1)
    (T.children D w).2
  obtain ⟨e, hes, hea, -⟩ := Poincare4D.ActualDesignOpenCharts.openStageChart_holds T D (T.children D w).1
  let m := T.sign D (T.children D w).1 (T.children D w).2 ^^ true
  let e3 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
    ((mirrorH m).toOpenPartialHomeomorph.trans Ψ.toOpenPartialHomeomorph).trans e
  let E : OpenPartialHomeomorph Ambient Ambient := levelProd e3 (Homeomorph.refl ℝ)
  -- the parameter of a region point
  have key : ∀ x : Ambient, ∀ h : ‖x.2.2‖ ≤ 2,
      Ψ (mirrorH m (x.1, x.2.2)) =
        toPair (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
          (mirrorIf m (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩))) := by
    intro x h
    rw [show ((x.1, x.2.2) : Real.Angle × ℂ) = toPair (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩) from rfl,
      mirrorH_toPair, hΨ]
  have hsrc : {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source := by
    intro x hx
    have hx' : ‖x.2.2‖ ≤ 2 := hx
    show (x.1, x.2.2) ∈ e3.source
    simp only [e3, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
      preimage_univ, mem_preimage]
    show Ψ (mirrorH m (x.1, x.2.2)) ∈ e.source
    rw [key x hx']
    apply hes
    show ‖((Poincare4D.ActualDesignDatum.childChart _ _ _).2 : ℂ)‖ ≤ 2
    exact (Poincare4D.ActualDesignDatum.childChart_interior _ _ _).le
  refine ⟨E, hsrc, fun x hx => ?_, fun x _ => rfl⟩
  rw [stagePlacement_of_le T D w hx]
  have he3 : e3 (x.1, x.2.2) = toPair (place T D w (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 hx⟩)) := by
    show e (Ψ (mirrorH m (x.1, x.2.2))) = _
    rw [key x hx, hea]
    rfl
  show ((e3 (x.1, x.2.2)).1, x.2.1, (e3 (x.1, x.2.2)).2) = _
  rw [he3]
  rfl

theorem boxLift_spanDomain_region {W L : ℝ} :
    boxLift W L '' spanDomain ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
  rintro _ ⟨p, hp, rfl⟩
  have h2 : (boxLift W L p).2.2 = (spanMap p).2 := congrArg Prod.snd (boxLift_proj W L p)
  show ‖(boxLift W L p).2.2‖ ≤ 2
  rw [h2]
  linarith [norm_spanMap_snd_le hp.1]

/-- **The actual ambient open-chart room** (frozen `stageOpenRoomTarget`). -/
theorem stageOpenRoom_holds : stageOpenRoomTarget := by
  intro T D w
  obtain ⟨E, hsrc, heq, hh⟩ := exists_room T D w
  exact ⟨E, hsrc, fun W L => boxLift_spanDomain_region.trans hsrc,
    fun L w₀ => (Poincare4D.ActualTypeIIStagePlacement.spanBox_subset_region L w₀).trans hsrc, heq, hh⟩

/-- **The placed ORIGINAL type II disk is a flat 2-cell** (frozen `placedDiskFlatTarget`). -/
theorem placedDiskFlat_holds : placedDiskFlatTarget := by
  intro T D w W hW L
  obtain ⟨E, hsrc, heq, -⟩ := exists_room T D w
  have hd : boxLift W L '' truncDisk 2 ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact Poincare4D.ActualTypeIIStagePlacement.boxLift_mem_region hp
  have hflat := FlatCopy.flat_image_of_openOn (isFlatTwoCell_boxLift (R := 2) (by norm_num) le_rfl hW L) E.open_source
    (hd.trans hsrc) E.continuousOn E.injOn (fun V hV hVs => E.isOpen_image_of_subset_source hV hVs)
  have himg : E '' (boxLift W L '' truncDisk 2) = stagePlacement T D w '' (boxLift W L '' truncDisk 2) :=
    Set.image_congr fun x hx => heq x (hd hx)
  rwa [himg] at hflat

end Poincare4D.ActualTypeIIOpenRoom
