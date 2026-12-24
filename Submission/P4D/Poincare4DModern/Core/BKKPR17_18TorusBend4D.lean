import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18ContractionAndPushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 17–18 — Smooth `w₀`-Subcaps & 90°-Bend Torus Neck (`BKKPR17_18TorusBend4D`)

Provides the pure-`Euc4` smooth geometric primitives for asymmetric contraction of a
`SmoothModelSurfaceStage4D` along its `A`-caps:
1. **`SmoothCap4D.flipV0` & `SmoothCap4D.subCapW0`**:
   Affine normal-fiber first-coordinate flip (`v ↦ (-v₀, v₁)`) and `w₀`-shifted parallel sub-cap
   (`v ↦ (α + ρ v₀, ρ v₁)`) preserving `SmoothCap4D` regularity and open-interior disjointness.
2. **Smooth 90°-Bend Collar (`torusBendNeck4D`) inside `modelPuncturedTorus4D`**:
   For `sgn ∈ {+1, -1}`, smoothly connects the polar pair-of-pants boundary circle
   `{‖u‖ = 1, ‖v‖ ≤ 1}` at `φ = chordS1 (sgn * 1/2)` to the `basisA` seam `{‖u‖ = 1/2, ‖v‖ ≤ 1}`
   at `torusBasisAMap (u/‖u‖, (-(sgn * 1/2) - sgn * ρ_c * v₀, ρ_c * v₁))` by factoring through:
   - `Ψ_end : (t, v₀, v₁) ↦ (τ(t, v₁), v₀, v₁_out(t, v₁))` (matching the circular `v = rotAngle2D`
     seam of `torusBasisAMap` at `t = t₁`), and
   - `Ψ_bend : (τ, v₀, y₁) ↦ (sgn * (φ_shift + (qbFrenet τ (λ(τ) v₀)).1), (qbFrenet τ (λ(τ) v₀)).2, y₁)`
     (shrinking normal thickness on `τ ≤ -1/2` and executing the smooth 90° bend `qbFrenet` on
     `τ ∈ [0, 1]`).
   Proves `ContDiffOn ℝ ∞`, global `Set.InjOn`, `Function.Bijective (fderiv ...)`, exact outer/inner
   seam matching, `modelPuncturedTorus4D` containment, and strict `φ`-interval separation from both
   `[-φ₀, +φ₀]` and the opposite-sign bend neck!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — First Normal-Coordinate Flip (`flipV0`) & `w₀`-Shifted Sub-Cap (`subCapW0`) -/

section FlipV0AndSubCapW0

/-- 2D reflection `(v₀, v₁) ↦ (-v₀, v₁)`. -/
def flipV0_2D (v : Euc2) : Euc2 := WithLp.toLp 2 ![-(v 0), v 1]

/-- 4D first-normal-coordinate reflection `(u, v) ↦ (u, (-v₀, v₁))`. -/
def flipV0_4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipV0_2D (euc4ToEuc2Prod z).2)

lemma flipV0_2D_invol (v : Euc2) : flipV0_2D (flipV0_2D v) = v := by
  ext i; fin_cases i <;> simp [flipV0_2D]

lemma flipV0_4D_invol (z : Euc4) : flipV0_4D (flipV0_4D z) = z := by
  unfold flipV0_4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipV0_2D_invol, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma norm_flipV0_2D (v : Euc2) : ‖flipV0_2D v‖ = ‖v‖ := by
  have hsq : ‖flipV0_2D v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [flipV0_2D]
  nlinarith [norm_nonneg (flipV0_2D v), norm_nonneg v]

lemma contDiff_flipV0_2D : ContDiff ℝ ∞ flipV0_2D := by
  unfold flipV0_2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

lemma contDiff_flipV0_4D : ContDiff ℝ ∞ flipV0_4D :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (contDiff_flipV0_2D.comp euc4SndCLM.contDiff))

lemma flipV0_4D_bijective_fderiv (z : Euc4) : Function.Bijective (fderiv ℝ flipV0_4D z) := by
  have hcomp : flipV0_4D ∘ flipV0_4D = id := funext flipV0_4D_invol
  have hfd : (fderiv ℝ flipV0_4D (flipV0_4D z)).comp (fderiv ℝ flipV0_4D z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (contDiff_flipV0_4D.differentiable (by simp) _)
      (contDiff_flipV0_4D.differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ flipV0_4D z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, h, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Attaching-region coordinate reflection `(u, v) ↦ (u, flipV0_2D v)`. -/
def flipV0Attaching (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨flipV0_2D p.1.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_flipV0_2D]; exact mem_closedBall_zero_iff.mp p.1.2.2)⟩), p.2⟩

lemma flipV0Attaching_invol (p : attachingRegion) : flipV0Attaching (flipV0Attaching p) = p := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · exact Subtype.ext (flipV0_2D_invol _)

lemma isEmbedding_flipV0Attaching : Topology.IsEmbedding flipV0Attaching := by
  have hcont : Continuous flipV0Attaching :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((contDiff_flipV0_2D.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)).subtype_mk _
  exact (Homeomorph.mk
    { toFun := flipV0Attaching, invFun := flipV0Attaching,
      left_inv := flipV0Attaching_invol, right_inv := flipV0Attaching_invol }
    hcont hcont).isEmbedding

/-- Normal `v₀`-flipped framed boundary `b.flipV0`. -/
def FramedDiskBoundary.flipV0 {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : FramedDiskBoundary M K where
  map := b.map ∘ flipV0Attaching
  isEmbedding := b.isEmbedding.comp isEmbedding_flipV0Attaching
  disjoint_obstacle := by
    rw [Set.range_comp]
    exact b.disjoint_obstacle.mono_left (Set.image_subset_range _ _)

lemma FramedDiskBoundary.range_flipV0 {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : Set.range b.flipV0.map = Set.range b.map := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨flipV0Attaching p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨flipV0Attaching p, by change b.map (flipV0Attaching (flipV0Attaching p)) = _; rw [flipV0Attaching_invol]⟩

/-- Normal `v₀`-flipped smooth cap `C.flipV0 : SmoothCap4D b.flipV0`. -/
def SmoothCap4D.flipV0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) : SmoothCap4D b.flipV0 := by
  let mapH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨flipV0_2D p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_flipV0_2D]; exact mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hmapH_eq : ∀ p : StandardHandle, flipV0_4D (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    unfold flipV0_4D mapH handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH :=
    continuous_fst.prodMk ((contDiff_flipV0_2D.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [mapH] using congrArg Prod.fst h
    have h2 : flipV0_2D p₁.2.1 = flipV0_2D p₂.2.1 := by simpa [mapH] using congrArg (fun q : StandardHandle => (q.2 : Euc2)) h
    exact Prod.ext h1 (Subtype.ext (by have := congrArg flipV0_2D h2; rwa [flipV0_2D_invol, flipV0_2D_invol] at this))
  refine
    { disc :=
        { framing := C.disc.framing.comp ⟨mapH, hmapH_cont⟩
          agrees_boundary := fun p => C.disc.agrees_boundary (flipV0Attaching p)
          disjoint_K := by
            have hsub : Set.range (C.disc.framing.comp ⟨mapH, hmapH_cont⟩) ⊆ Set.range C.disc.framing := by
              rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
            exact C.disc.disjoint_K.mono_left hsub
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
            exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hmapH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ flipV0_4D
          contMDiff_extMap := C.disc.contMDiff_extMap.comp contDiff_flipV0_4D.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (flipV0_4D (handleToEuc4 p)) = C.disc.framing (mapH p)
            rw [hmapH_eq p, C.disc.extMap_eq] }
      bij_fderiv := fun p => by
        let e := chartAt Euc4 (C.disc.extMap (flipV0_4D (handleToEuc4 p)))
        have h1 : DifferentiableAt ℝ (e ∘ C.disc.extMap) (flipV0_4D (handleToEuc4 p)) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.disc.extMap (flipV0_4D (handleToEuc4 p))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((e.open_source).mem_nhds (mem_chart_source Euc4 _))
          exact ((hch.comp _ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ flipV0_4D (handleToEuc4 p) :=
          (contDiff_flipV0_4D.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ flipV0_4D) (handleToEuc4 p))
        rw [fderiv_comp (handleToEuc4 p) h1 h2]
        have hb := C.bij_fderiv (mapH p)
        rw [← hmapH_eq p] at hb
        exact hb.comp (flipV0_4D_bijective_fderiv (handleToEuc4 p))
      open_disj_bdy := by
        rw [FramedDiskBoundary.range_flipV0]
        refine C.open_disj_bdy.mono_left ?_
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨mapH p, hp, rfl⟩ }

lemma SmoothCap4D.range_flipV0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.flipV0.disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    let p' : StandardHandle :=
      (p.1, ⟨flipV0_2D p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_flipV0_2D]; exact mem_closedBall_zero_iff.mp p.2.2)⟩)
    refine ⟨p', ?_⟩
    change C.disc.framing (p.1, ⟨flipV0_2D (flipV0_2D p.2.1), _⟩) = C.disc.framing p
    congr 1; apply Prod.ext; · rfl
    · exact Subtype.ext (flipV0_2D_invol p.2.1)

lemma SmoothCap4D.openInt_flipV0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.flipV0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨flipV0_2D p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_flipV0_2D]; exact mem_closedBall_zero_iff.mp p.2.2)⟩), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let p' : StandardHandle :=
      (p.1, ⟨flipV0_2D p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_flipV0_2D]; exact mem_closedBall_zero_iff.mp p.2.2)⟩)
    refine ⟨p', hp, ?_⟩
    change C.disc.framing (p.1, ⟨flipV0_2D (flipV0_2D p.2.1), _⟩) = C.disc.framing p
    congr 1; apply Prod.ext; · rfl
    · exact Subtype.ext (flipV0_2D_invol p.2.1)

/-- Affine `w₀`-shifted normal-fiber attaching coordinate `(u, (v₀, v₁)) ↦ (u, (α + ρ v₀, ρ v₁))`. -/
def subDiscW0AttachingCoord {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1)
    (p : attachingRegion) : attachingRegion :=
  ⟨(p.1.1, ⟨WithLp.toLp 2 ![α + ρ * p.1.2.1 0, ρ * p.1.2.1 1], by
    rw [mem_closedBall_zero_iff]
    have hv : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hsplit : (WithLp.toLp 2 ![α + ρ * p.1.2.1 0, ρ * p.1.2.1 1] : Euc2) =
        WithLp.toLp 2 ![α, 0] + ρ • (p.1.2 : Euc2) := by
      ext i; fin_cases i <;> simp
    rw [hsplit]
    calc ‖(WithLp.toLp 2 ![α, 0] : Euc2) + ρ • (p.1.2 : Euc2)‖
        ≤ ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ + ‖ρ • (p.1.2 : Euc2)‖ := norm_add_le _ _
      _ = |α| + ρ * ‖(p.1.2 : Euc2)‖ := by
          have hnα : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ = |α| := by
            have hsq : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ ^ 2 = |α| ^ 2 := by
              rw [euc2_norm_sq_expand]; simp
            nlinarith [norm_nonneg (WithLp.toLp 2 ![α, 0] : Euc2), abs_nonneg α]
          rw [hnα, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      _ ≤ |α| + ρ := by nlinarith
      _ ≤ 1 := hαρ⟩), p.2⟩

lemma isEmbedding_subDiscW0AttachingCoord {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1) :
    Topology.IsEmbedding (subDiscW0AttachingCoord hρ0 hαρ) := by
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hcont : Continuous (subDiscW0AttachingCoord hρ0 hαρ) := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)).subtype_mk _
    have hv : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv)
  have hinj : Function.Injective (subDiscW0AttachingCoord hρ0 hαρ) := fun p₁ p₂ h => by
    have hu : p₁.1.1 = p₂.1.1 := by simpa [subDiscW0AttachingCoord] using congrArg (fun q : attachingRegion => q.1.1) h
    have hv0 : α + ρ * p₁.1.2.1 0 = α + ρ * p₂.1.2.1 0 := by
      simpa [subDiscW0AttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc2) 0) h
    have hv1 : ρ * p₁.1.2.1 1 = ρ * p₂.1.2.1 1 := by
      simpa [subDiscW0AttachingCoord] using congrArg (fun q : attachingRegion => (q.1.2 : Euc2) 1) h
    have hv : p₁.1.2 = p₂.1.2 := Subtype.ext (by
      ext i; fin_cases i
      · exact mul_left_cancel₀ hρ0.ne' (add_left_cancel hv0)
      · exact mul_left_cancel₀ hρ0.ne' hv1)
    exact Subtype.ext (Prod.ext hu hv)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- `w₀`-shifted normal sub-disc boundary `b.subDiscW0 hρ0 hαρ`. -/
def FramedDiskBoundary.subDiscW0 {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1) :
    FramedDiskBoundary M K where
  map := b.map ∘ subDiscW0AttachingCoord hρ0 hαρ
  isEmbedding := b.isEmbedding.comp (isEmbedding_subDiscW0AttachingCoord hρ0 hαρ)
  disjoint_obstacle := by
    rw [Set.range_comp]; exact b.disjoint_obstacle.mono_left (Set.image_subset_range _ _)

/-- Affine `w₀`-shifted parallel sub-cap `C.subCapW0 hρ0 hαρ : SmoothCap4D (b.subDiscW0 hρ0 hαρ)`. -/
def SmoothCap4D.subCapW0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1) :
    SmoothCap4D (b.subDiscW0 hρ0 hαρ) := by
  let A : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, WithLp.toLp 2 ![α + ρ * p.2 0, ρ * p.2 1])
  let Ainv : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, WithLp.toLp 2 ![ρ⁻¹ * (p.2 0 - α), ρ⁻¹ * p.2 1])
  have hA_cd : ContDiff ℝ ∞ A := by
    unfold A
    refine euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)))
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
  have hAinv_cd : ContDiff ℝ ∞ Ainv := by
    unfold Ainv
    refine euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)))
    fin_cases i
    · exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).sub contDiff_const)
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
  have hA_left : ∀ z : Euc4, Ainv (A z) = z := fun z => by
    unfold Ainv A; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv : (WithLp.toLp 2 ![ρ⁻¹ * ((WithLp.toLp 2 ![α + ρ * (euc4ToEuc2Prod z).2 0, ρ * (euc4ToEuc2Prod z).2 1] : Euc2) 0 - α),
        ρ⁻¹ * (WithLp.toLp 2 ![α + ρ * (euc4ToEuc2Prod z).2 0, ρ * (euc4ToEuc2Prod z).2 1] : Euc2) 1] : Euc2) =
        (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [hρ0.ne']
    rw [hv, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hA_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ A z) := fun z => by
    have hcomp : Ainv ∘ A = id := funext hA_left
    have hfd : (fderiv ℝ Ainv (A z)).comp (fderiv ℝ A z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hAinv_cd.differentiable (by simp) _) (hA_cd.differentiable (by simp) _), hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A z) := fun x y h => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨WithLp.toLp 2 ![α + ρ * p.2.1 0, ρ * p.2.1 1], by
      rw [mem_closedBall_zero_iff]
      have hv : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hsplit : (WithLp.toLp 2 ![α + ρ * p.2.1 0, ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![α, 0] + ρ • (p.2 : Euc2) := by
        ext i; fin_cases i <;> simp
      rw [hsplit]
      calc ‖(WithLp.toLp 2 ![α, 0] : Euc2) + ρ • (p.2 : Euc2)‖
          ≤ ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ + ‖ρ • (p.2 : Euc2)‖ := norm_add_le _ _
        _ = |α| + ρ * ‖(p.2 : Euc2)‖ := by
            have hnα : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ = |α| := by
              have hsq : ‖(WithLp.toLp 2 ![α, 0] : Euc2)‖ ^ 2 = |α| ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![α, 0] : Euc2), abs_nonneg α]
            rw [hnα, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ |α| + ρ := by nlinarith
        _ ≤ 1 := hαρ⟩)
  have hmapH_eq : ∀ p : StandardHandle, A (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    unfold A mapH handleToEuc4; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have hv : Continuous (fun p : StandardHandle => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv)
  have hmapH_inj : Function.Injective mapH := fun p₁ p₂ h => by
    have h1 := congrArg handleToEuc4 h
    rw [← hmapH_eq, ← hmapH_eq] at h1
    have h2 := congrArg Ainv h1
    rw [hA_left, hA_left] at h2
    exact isEmbedding_handleToEuc4.injective h2
  refine
    { disc :=
        { framing := C.disc.framing.comp ⟨mapH, hmapH_cont⟩
          agrees_boundary := fun p => C.disc.agrees_boundary (subDiscW0AttachingCoord hρ0 hαρ p)
          disjoint_K := by
            have hsub : Set.range (C.disc.framing.comp ⟨mapH, hmapH_cont⟩) ⊆ Set.range C.disc.framing := by
              rintro _ ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
            exact C.disc.disjoint_K.mono_left hsub
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mapH p)
            exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hmapH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ A
          contMDiff_extMap := C.disc.contMDiff_extMap.comp hA_cd.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (A (handleToEuc4 p)) = C.disc.framing (mapH p)
            rw [hmapH_eq p, C.disc.extMap_eq] }
      bij_fderiv := fun p => by
        let e := chartAt Euc4 (C.disc.extMap (A (handleToEuc4 p)))
        have h1 : DifferentiableAt ℝ (e ∘ C.disc.extMap) (A (handleToEuc4 p)) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.disc.extMap (A (handleToEuc4 p))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))
          exact ((hch.comp _ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ A (handleToEuc4 p) := (hA_cd.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ A) (handleToEuc4 p))
        rw [fderiv_comp (handleToEuc4 p) h1 h2]
        have hb := C.bij_fderiv (mapH p)
        rw [← hmapH_eq p] at hb
        exact hb.comp (hA_bij (handleToEuc4 p))
      open_disj_bdy := by
        refine C.open_disj_bdy.mono ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩; exact ⟨mapH p, hp, rfl⟩
        · rintro _ ⟨p, rfl⟩; exact ⟨subDiscW0AttachingCoord hρ0 hαρ p, rfl⟩ }

lemma SmoothCap4D.range_subCapW0_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1) :
    Set.range (C.subCapW0 hρ0 hαρ).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma SmoothCap4D.openInt_subCapW0_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hρ0 : 0 < ρ) (hαρ : |α| + ρ ≤ 1) :
    (C.subCapW0 hρ0 hαρ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  dsimp only [SmoothCap4D.subCapW0, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  refine ⟨_, ?_, rfl⟩
  exact hp

end FlipV0AndSubCapW0

/-! ## Part 2 — Smooth 90°-Bend Collar in `modelPuncturedTorus4D` (`torusBendNeck4D`) -/

section TorusBendNeck4D

/-- Exact angle `φ₀ = 2 arcsin(1/4)` of `chordS1 (1/2) = (7/8, √15 / 8)`. -/
def bendPhi0 : ℝ := 2 * Real.arcsin (1 / 4)

lemma bendPhi0_pos : 0 < bendPhi0 := by
  unfold bendPhi0
  have : (0 : ℝ) < Real.arcsin (1 / 4) := Real.arcsin_pos.mpr (by norm_num)
  linarith

lemma bendPhi0_lt_pi_div_three : bendPhi0 < Real.pi / 3 := by
  unfold bendPhi0
  have h1 : Real.arcsin (1 / 4) < Real.arcsin (1 / 2) :=
    Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have hhalf : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hhalf] at h1
  linarith

lemma cos_bendPhi0 : Real.cos bendPhi0 = 7 / 8 := by
  unfold bendPhi0
  rw [Real.cos_two_mul', Real.sin_arcsin (by norm_num) (by norm_num),
    Real.cos_arcsin, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sin_bendPhi0 : Real.sin bendPhi0 = Real.sqrt 15 / 8 := by
  unfold bendPhi0
  rw [Real.sin_two_mul, Real.sin_arcsin (by norm_num) (by norm_num), Real.cos_arcsin]
  have h1 : Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) = Real.sqrt 15 / 4 := by
    rw [show (1 : ℝ) - (1 / 4 : ℝ) ^ 2 = 15 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1]; ring

lemma rotAngle2D_bendPhi0 (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    rotAngle2D (sgn * bendPhi0) torusBaseE0 = chordS1 (sgn * (1 / 2)) := by
  have h15 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2 / 4) = Real.sqrt 15 / 4 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 / 4 = 15 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases hsgn with rfl | rfl
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, one_mul, rotAngle2D, torusBaseE0, chordS1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, cos_bendPhi0]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, one_mul, rotAngle2D, torusBaseE0, chordS1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, sin_bendPhi0, h15]
      ring
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, neg_mul, one_mul, rotAngle2D, torusBaseE0, chordS1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, Real.cos_neg, cos_bendPhi0]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, neg_mul, one_mul, rotAngle2D, torusBaseE0, chordS1,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, Real.sin_neg, sin_bendPhi0]
      rw [show (-(1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 by ring, h15]; ring

lemma rotAngle2D_pi_sub (a : ℝ) :
    rotAngle2D (Real.pi - a) torusBaseE0 = rotAngle2D (-a) torusAntiE0 := by
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_pi_sub]
  · simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.sin_pi_sub]

lemma rotAngle2D_neg_pi_sub (a : ℝ) :
    rotAngle2D (-(Real.pi - a)) torusBaseE0 = rotAngle2D a torusAntiE0 := by
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, torusAntiE0]
  · simp [rotAngle2D, torusBaseE0, torusAntiE0]

lemma rotAngle2D_torusBaseE0_injOn :
    Set.InjOn (fun φ : ℝ => rotAngle2D φ torusBaseE0) (Set.Ioo (-Real.pi) Real.pi) := by
  intro φ₁ h₁ φ₂ h₂ hEq
  have hc : Real.cos φ₁ = Real.cos φ₂ := by
    have := congrArg (fun u : Euc2 => u 0) hEq; simpa [rotAngle2D, torusBaseE0] using this
  have hs : Real.sin φ₁ = Real.sin φ₂ := by
    have := congrArg (fun u : Euc2 => u 1) hEq; simpa [rotAngle2D, torusBaseE0] using this
  by_cases h1 : 0 ≤ φ₁ <;> by_cases h2 : 0 ≤ φ₂
  · exact Real.injOn_cos ⟨h1, h₁.2.le⟩ ⟨h2, h₂.2.le⟩ hc
  · push Not at h2
    have hs1 : 0 ≤ Real.sin φ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h1 h₁.2.le
    have hs2 : Real.sin φ₂ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h2) (by linarith [h₂.1])
      rw [Real.sin_neg] at this; linarith
    linarith
  · push Not at h1
    have hs2 : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h2 h₂.2.le
    have hs1 : Real.sin φ₁ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h1) (by linarith [h₁.1])
      rw [Real.sin_neg] at this; linarith
    linarith
  · push Not at h1 h2
    have := Real.injOn_cos ⟨(neg_pos.mpr h1).le, by linarith [h₁.1]⟩
      ⟨(neg_pos.mpr h2).le, by linarith [h₂.1]⟩ (by simpa [Real.cos_neg] using hc)
    linarith

private lemma pi_gt_three_bend : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h
  linarith

/-- Uniform global derivative bound on `Real.smoothTransition`. -/
lemma deriv_smoothTransition_bound : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ))).continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max B 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hB x hx).trans (le_max_left _ _)
  · have hz : deriv Real.smoothTransition x = 0 := by
      by_cases hlt : x < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hgt : 1 < x := by
          push Not at hlt
          by_contra hle; exact hx ⟨hlt, not_lt.mp hle⟩
        have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hz, abs_zero]; positivity

/-- Uniform small normal-fiber width `bendRho ∈ (0, 1/8]` for the two parallel `basisA` sub-caps. -/
def bendRho : ℝ :=
  min (1 / 8) (min (4 * qbMaxWidth) (1 / (8 * deriv_smoothTransition_bound.choose)))

lemma bendRho_pos : 0 < bendRho :=
  lt_min (by norm_num) (lt_min (mul_pos (by norm_num) qbMaxWidth_pos)
    (div_pos zero_lt_one (mul_pos (by norm_num) deriv_smoothTransition_bound.choose_spec.1)))

lemma bendRho_le_eighth : bendRho ≤ 1 / 8 := min_le_left _ _

lemma bendRho_div8_le_qbMaxWidth : bendRho / 8 ≤ qbMaxWidth / 2 := by
  have h : bendRho ≤ 4 * qbMaxWidth := (min_le_right _ _).trans (min_le_left _ _)
  linarith

lemma bendRho_div8_le_qbMaxWidth' : bendRho / 8 ≤ qbMaxWidth :=
  bendRho_div8_le_qbMaxWidth.trans (by linarith [qbMaxWidth_pos])

lemma bendRho_Mst_bound : (bendRho / 8) ^ 2 * (4 * deriv_smoothTransition_bound.choose) ≤ 1 / 8 := by
  let M := deriv_smoothTransition_bound.choose
  have hM0 : 0 < M := deriv_smoothTransition_bound.choose_spec.1
  have h1 : bendRho ≤ 1 / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : bendRho ≤ 1 / 8 := bendRho_le_eighth
  have hbm : bendRho * M ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right h1 hM0.le
    have hEq : 1 / (8 * M) * M = 1 / 8 := by field_simp [hM0.ne']
    linarith
  have hnn : 0 ≤ bendRho := bendRho_pos.le
  nlinarith only [hbm, h2, hnn]

/-- Horizontal `φ`-shift placing the `t = t₁` vertical asymptote of `qbFrenet` at `φ = π - 1/16`. -/
def bendPhiShift : ℝ := (Real.pi - 1 / 16) - qbX 1

/-- Starting parameter `t₀` where `bendPhiShift + t₀ = bendPhi0` (`t₀ < -15/16 < -3/4`). -/
def bendT0 : ℝ := bendPhi0 - bendPhiShift

/-- Ending parameter `t₁ = 2 - qbY 1 ∈ [1, 7/4]` where `qbY t₁ = 1`. -/
def bendT1 : ℝ := 2 - qbY 1

lemma bendT0_lt : bendT0 < -(15 / 16 : ℝ) := by
  unfold bendT0 bendPhiShift
  have hpi : (3 : ℝ) < Real.pi := pi_gt_three_bend
  have hphi : bendPhi0 < Real.pi / 3 := bendPhi0_lt_pi_div_three
  have hX : qbX 1 ≤ 1 := by rw [qbX_one_eq_qbY_one]; exact qbY_one_bounds.2
  linarith

lemma bendT1_bounds : 1 ≤ bendT1 ∧ bendT1 ≤ 7 / 4 := by
  unfold bendT1; have h := qbY_one_bounds; constructor <;> linarith

lemma bendPhiShift_gt : 15 / 8 < bendPhiShift := by
  unfold bendPhiShift
  have hpi : (3 : ℝ) < Real.pi := pi_gt_three_bend
  have hX : qbX 1 ≤ 1 := by rw [qbX_one_eq_qbY_one]; exact qbY_one_bounds.2
  linarith

lemma bendPhiShift_le : bendPhiShift ≤ Real.pi - 5 / 16 := by
  unfold bendPhiShift
  have hX : 1 / 4 ≤ qbX 1 := by rw [qbX_one_eq_qbY_one]; exact qbY_one_bounds.1
  linarith

/-- Smooth shrink weight `λ(t)` transitioning from `1` (`t ≤ -3/4`) to `bendRho / 8` (`t ≥ -1/2`). -/
def bendLam (t : ℝ) : ℝ :=
  1 - (1 - bendRho / 8) * Real.smoothTransition (4 * (t + 3 / 4))

lemma contDiff_bendLam : ContDiff ℝ ∞ bendLam := by
  unfold bendLam
  exact contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const))))

lemma bendLam_eq_one {t : ℝ} (ht : t ≤ -(3 / 4 : ℝ)) : bendLam t = 1 := by
  unfold bendLam
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma bendLam_eq_rho {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) : bendLam t = bendRho / 8 := by
  unfold bendLam
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma bendLam_bounds (t : ℝ) : bendRho / 8 ≤ bendLam t ∧ bendLam t ≤ 1 := by
  unfold bendLam
  have h0 := Real.smoothTransition.nonneg (4 * (t + 3 / 4))
  have h1 := Real.smoothTransition.le_one (4 * (t + 3 / 4))
  have hr1 : bendRho / 8 ≤ 1 := by linarith [bendRho_le_eighth]
  constructor <;> nlinarith

lemma bendLam_pos (t : ℝ) : 0 < bendLam t :=
  lt_of_lt_of_le (div_pos bendRho_pos (by norm_num)) (bendLam_bounds t).1

/-- Smooth `v₁`-transition `χ_v1(t)` equal to `0` for `t ≤ 0` and `1` for `t ≥ 1/4`. -/
def bendChiV1 (t : ℝ) : ℝ := Real.smoothTransition (4 * t)

lemma contDiff_bendChiV1 : ContDiff ℝ ∞ bendChiV1 :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

lemma bendChiV1_eq_zero {t : ℝ} (ht : t ≤ 0) : bendChiV1 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bendChiV1_eq_one {t : ℝ} (ht : 1 / 4 ≤ t) : bendChiV1 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Smooth end-circle adjustment `χ_end(t)` equal to `0` for `t ≤ 7/8` and `1` for `t ≥ 1`. -/
def bendChiEnd (t : ℝ) : ℝ := Real.smoothTransition (8 * (t - 7 / 8))

lemma contDiff_bendChiEnd : ContDiff ℝ ∞ bendChiEnd :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma bendChiEnd_eq_zero {t : ℝ} (ht : t ≤ 7 / 8) : bendChiEnd t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bendChiEnd_eq_one {t : ℝ} (ht : 1 ≤ t) : bendChiEnd t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Effective vertical parameter `τ(t, v₁) = t + χ_end(t) * (cos((bendRho/8) v₁) - 1)`. -/
def bendTau (t v1 : ℝ) : ℝ :=
  t + bendChiEnd t * (Real.cos ((bendRho / 8) * v1) - 1)

/-- Blended second normal coordinate `v₁_out(t, v₁)`. -/
def bendV1Out (t v1 : ℝ) : ℝ :=
  (1 - bendChiV1 t) * (bendLam t * v1) + bendChiV1 t * Real.sin ((bendRho / 8) * v1)

lemma contDiff_bendTau : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bendTau p.1 p.2) :=
  contDiff_fst.add ((contDiff_bendChiEnd.comp contDiff_fst).mul
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).sub contDiff_const))

lemma contDiff_bendV1Out : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bendV1Out p.1 p.2) :=
  ((contDiff_const.sub (contDiff_bendChiV1.comp contDiff_fst)).mul
    ((contDiff_bendLam.comp contDiff_fst).mul contDiff_snd)).add
    ((contDiff_bendChiV1.comp contDiff_fst).mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

lemma bendTau_eq_self {t : ℝ} (ht : t ≤ 7 / 8) (v1 : ℝ) : bendTau t v1 = t := by
  unfold bendTau; rw [bendChiEnd_eq_zero ht]; ring

lemma bendV1Out_eq_sin {t : ℝ} (ht : 1 / 4 ≤ t) (v1 : ℝ) :
    bendV1Out t v1 = Real.sin ((bendRho / 8) * v1) := by
  unfold bendV1Out; rw [bendChiV1_eq_one ht]; ring

lemma bendTau_deriv_t_ge {t v1 : ℝ} (hv1 : |v1| ≤ 2) :
    ∃ d : ℝ, HasDerivAt (fun s => bendTau s v1) d t ∧ 1 / 2 ≤ d := by
  have hχd : HasDerivAt bendChiEnd (deriv Real.smoothTransition (8 * (t - 7 / 8)) * 8) t := by
    have hlin : HasDerivAt (fun s : ℝ => 8 * (s - 7 / 8)) 8 t := by
      simpa using ((hasDerivAt_id t).sub_const (7 / 8 : ℝ)).const_mul 8
    exact ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by norm_num) _).hasDerivAt.comp t hlin
  have htot : HasDerivAt (fun s => bendTau s v1)
      (1 + deriv Real.smoothTransition (8 * (t - 7 / 8)) * 8 * (Real.cos ((bendRho / 8) * v1) - 1)) t :=
    (hasDerivAt_id t).add (hχd.mul_const _)
  refine ⟨_, htot, ?_⟩
  have hcos : |Real.cos ((bendRho / 8) * v1) - 1| ≤ ((bendRho / 8) * v1) ^ 2 / 2 := by
    have h1 : 0 ≤ 1 - Real.cos ((bendRho / 8) * v1) := by linarith [Real.cos_le_one ((bendRho / 8) * v1)]
    rw [show Real.cos ((bendRho / 8) * v1) - 1 = -(1 - Real.cos ((bendRho / 8) * v1)) by ring,
      abs_neg, abs_of_nonneg h1]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := (bendRho / 8) * v1)
    linarith
  have hv1sq : v1 ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg v1]
  have hcos2 : |Real.cos ((bendRho / 8) * v1) - 1| ≤ 2 * (bendRho / 8) ^ 2 := by
    have hnn : 0 ≤ (bendRho / 8) ^ 2 := sq_nonneg _
    nlinarith [hcos, hv1sq, mul_pow (bendRho / 8) v1 2]
  have hMd := deriv_smoothTransition_bound.choose_spec.2 (8 * (t - 7 / 8))
  have hM0 := deriv_smoothTransition_bound.choose_spec.1
  have habs : |deriv Real.smoothTransition (8 * (t - 7 / 8)) * 8 * (Real.cos ((bendRho / 8) * v1) - 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    calc |deriv Real.smoothTransition (8 * (t - 7 / 8))| * 8 * |Real.cos ((bendRho / 8) * v1) - 1|
        ≤ deriv_smoothTransition_bound.choose * 8 * (2 * (bendRho / 8) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hMd (by norm_num : (0 : ℝ) ≤ 8)
            exact mul_le_mul h1 hcos2 (abs_nonneg _) (by positivity)
      _ = 4 * ((bendRho / 8) ^ 2 * (4 * deriv_smoothTransition_bound.choose)) := by ring
      _ ≤ 4 * (1 / 8) := mul_le_mul_of_nonneg_left bendRho_Mst_bound (by norm_num)
      _ = 1 / 2 := by norm_num
  linarith [(abs_le.mp habs).1]

lemma bendTau_strictMono {v1 : ℝ} (hv1 : |v1| ≤ 2) : StrictMono (fun t => bendTau t v1) := by
  refine strictMono_of_deriv_pos fun t => ?_
  obtain ⟨d, hd, hge⟩ := bendTau_deriv_t_ge (t := t) hv1
  rw [hd.deriv]; linarith

lemma bendTau_gt_iff {t v1 : ℝ} (hv1 : |v1| ≤ 2) : 7 / 8 < bendTau t v1 ↔ 7 / 8 < t := by
  have h78 : bendTau (7 / 8) v1 = 7 / 8 := bendTau_eq_self le_rfl v1
  constructor
  · intro h; by_contra hle; push Not at hle; rw [bendTau_eq_self hle v1] at h; linarith
  · intro h; rw [← h78]; exact bendTau_strictMono hv1 h

lemma bendTau_ge_iff {t v1 : ℝ} (hv1 : |v1| ≤ 2) : 7 / 8 ≤ bendTau t v1 ↔ 7 / 8 ≤ t := by
  have h78 : bendTau (7 / 8) v1 = 7 / 8 := bendTau_eq_self le_rfl v1
  constructor
  · intro h; by_contra hlt; push Not at hlt; rw [bendTau_eq_self hlt.le v1] at h; linarith
  · intro h; rw [← h78]; exact (bendTau_strictMono hv1).monotone h

lemma bendV1Out_deriv_v1_pos {t v1 : ℝ} (hv1 : |v1| ≤ 2) :
    ∃ d : ℝ, HasDerivAt (fun x => bendV1Out t x) d v1 ∧ bendRho / 16 ≤ d := by
  have h1 : HasDerivAt (fun x => (1 - bendChiV1 t) * (bendLam t * x)) ((1 - bendChiV1 t) * bendLam t) v1 := by
    have := ((hasDerivAt_id v1).const_mul (bendLam t)).const_mul (1 - bendChiV1 t)
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun x => bendChiV1 t * Real.sin ((bendRho / 8) * x))
      (bendChiV1 t * (Real.cos ((bendRho / 8) * v1) * (bendRho / 8))) v1 := by
    have hlin : HasDerivAt (fun x => (bendRho / 8) * x) (bendRho / 8) v1 := by
      simpa using (hasDerivAt_id v1).const_mul (bendRho / 8)
    exact ((Real.hasDerivAt_sin ((bendRho / 8) * v1)).comp v1 hlin).const_mul (bendChiV1 t)
  refine ⟨_, h1.add h2, ?_⟩
  have hχ0 : 0 ≤ bendChiV1 t := Real.smoothTransition.nonneg _
  have hχ1 : bendChiV1 t ≤ 1 := Real.smoothTransition.le_one _
  have hcos : 1 / 2 ≤ Real.cos ((bendRho / 8) * v1) := by
    have hbd := Real.one_sub_sq_div_two_le_cos (x := (bendRho / 8) * v1)
    have harg : |(bendRho / 8) * v1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
      have hle := bendRho_le_eighth; have h0 := bendRho_pos; nlinarith [abs_nonneg v1]
    have hsq : ((bendRho / 8) * v1) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((bendRho / 8) * v1)]
    linarith
  have hlam : bendRho / 8 ≤ bendLam t := (bendLam_bounds t).1
  have hrp : 0 < bendRho := bendRho_pos
  have hterm1 : (1 - bendChiV1 t) * (bendRho / 8) ≤ (1 - bendChiV1 t) * bendLam t :=
    mul_le_mul_of_nonneg_left hlam (by linarith)
  have hterm2 : bendChiV1 t * (bendRho / 16) ≤ bendChiV1 t * (Real.cos ((bendRho / 8) * v1) * (bendRho / 8)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hχ0
  nlinarith only [hterm1, hterm2, hχ0, hχ1, hrp]

lemma bendV1Out_strictMono (t : ℝ) : StrictMonoOn (fun x => bendV1Out t x) (Set.Icc (-2) 2) := by
  intro x hx y hy hxy
  have hpos : ∀ s ∈ Set.Icc (-2 : ℝ) 2, 0 < deriv (fun z => bendV1Out t z) s := fun s hs => by
    obtain ⟨d, hd, hge⟩ := bendV1Out_deriv_v1_pos (t := t) (abs_le.mpr hs)
    rw [hd.deriv]; linarith [bendRho_pos]
  have hdiff : ∀ s ∈ Set.Icc (-2 : ℝ) 2, DifferentiableAt ℝ (fun z => bendV1Out t z) s := fun s hs => by
    obtain ⟨d, hd, _⟩ := bendV1Out_deriv_v1_pos (t := t) (abs_le.mpr hs)
    exact hd.differentiableAt
  have hcont : ContinuousOn (fun z => bendV1Out t z) (Set.Icc (-2) 2) :=
    fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Icc (-2) 2) hcont
    (fun s hs => hpos s (interior_subset hs)) hx hy hxy

/-- First factor `Ψ_end : (t, v₀, v₁) ↦ (bendTau t v₁, v₀, bendV1Out t v₁)`. -/
def bendPsiEnd (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (bendTau p.1 p.2.2, p.2.1, bendV1Out p.1 p.2.2)

lemma contDiff_bendPsiEnd : ContDiff ℝ ∞ bendPsiEnd :=
  (contDiff_bendTau.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_bendV1Out.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

lemma bendPsiEnd_injOn : Set.InjOn bendPsiEnd {p : ℝ × ℝ × ℝ | |p.2.2| ≤ 2} := by
  rintro ⟨t₁, a₁, b₁⟩ hb₁ ⟨t₂, a₂, b₂⟩ hb₂ hEq
  have htau : bendTau t₁ b₁ = bendTau t₂ b₂ := congrArg Prod.fst hEq
  have ha : a₁ = a₂ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hEq
  have hv1 : bendV1Out t₁ b₁ = bendV1Out t₂ b₂ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hEq
  by_cases hgt : 7 / 8 < bendTau t₁ b₁
  · have ht1 : 7 / 8 < t₁ := (bendTau_gt_iff hb₁).mp hgt
    have ht2 : 7 / 8 < t₂ := (bendTau_gt_iff hb₂).mp (htau ▸ hgt)
    have hsin : Real.sin ((bendRho / 8) * b₁) = Real.sin ((bendRho / 8) * b₂) := by
      rwa [bendV1Out_eq_sin (by linarith), bendV1Out_eq_sin (by linarith)] at hv1
    have hb1_le : |b₁| ≤ 2 := hb₁
    have hb2_le : |b₂| ≤ 2 := hb₂
    have hb1' : (bendRho / 8) * b₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 := bendRho_le_eighth; have h0 := bendRho_pos; have hpi := pi_gt_three_bend
      have hb := abs_le.mp hb1_le; constructor <;> nlinarith
    have hb2' : (bendRho / 8) * b₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 := bendRho_le_eighth; have h0 := bendRho_pos; have hpi := pi_gt_three_bend
      have hb := abs_le.mp hb2_le; constructor <;> nlinarith
    have hbeq : b₁ = b₂ := mul_left_cancel₀ (div_pos bendRho_pos (by norm_num)).ne'
      (Real.injOn_sin hb1' hb2' hsin)
    subst hbeq
    have hteq : t₁ = t₂ := (bendTau_strictMono hb₁).injective htau
    exact Prod.ext hteq (Prod.ext ha rfl)
  · push Not at hgt
    have ht1 : t₁ ≤ 7 / 8 := not_lt.mp ((not_iff_not.mpr (bendTau_gt_iff hb₁)).mp (not_lt.mpr hgt))
    have ht2 : t₂ ≤ 7 / 8 := not_lt.mp ((not_iff_not.mpr (bendTau_gt_iff hb₂)).mp (not_lt.mpr (htau ▸ hgt)))
    rw [bendTau_eq_self ht1 b₁, bendTau_eq_self ht2 b₂] at htau
    subst htau
    have hbeq : b₁ = b₂ := (bendV1Out_strictMono t₁).injOn (abs_le.mp hb₁) (abs_le.mp hb₂) hv1
    exact Prod.ext rfl (Prod.ext ha hbeq)

lemma bendPsiEnd_bijective_fderiv {p : ℝ × ℝ × ℝ} (hb : |p.2.2| ≤ 2) :
    Function.Bijective (fderiv ℝ bendPsiEnd p) := by
  suffices hinj : Function.Injective (fderiv ℝ bendPsiEnd p) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨dt, da, db⟩ hzero
  have hfd_tau : HasFDerivAt (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2)
      ((fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) p)) p :=
    ((contDiff_bendTau.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).differentiable (by simp) p).hasFDerivAt
  have hfd_v1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2)
      ((fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) p)) p :=
    ((contDiff_bendV1Out.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).differentiable (by simp) p).hasFDerivAt
  have hfd_all : HasFDerivAt bendPsiEnd
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) p |>.prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) |>.prod
          (fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) p))) p :=
    hfd_tau.prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk hfd_v1)
  rw [hfd_all.fderiv] at hzero
  have h1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) p (dt, da, db) = 0 := congrArg Prod.fst hzero
  have h2 : da = 0 := by simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hzero
  have h3 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) p (dt, da, db) = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hzero
  by_cases ht : p.1 < 7 / 8
  · -- On `{q.1 < 7/8}`, `bendTau q.1 q.2.2 = q.1`!
    have hev : (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) =ᶠ[𝓝 p] fun q => q.1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds ht)
        fun q hq => bendTau_eq_self (le_of_lt hq) q.2.2
    rw [hev.fderiv_eq] at h1
    have hdt : dt = 0 := by
      have hf1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.1) p = ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.fderiv
      simpa [hf1] using h1
    subst hdt h2
    -- Now `fderiv (bendV1Out) p (0, 0, db) = deriv (bendV1Out p.1) p.2.2 * db = 0`!
    obtain ⟨d, hd, hge⟩ := bendV1Out_deriv_v1_pos (t := p.1) hb
    let emb : ℝ → ℝ × ℝ × ℝ := fun x => (p.1, p.2.1, x)
    have hemb : HasDerivAt emb (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hcomp := hfd_v1.comp_hasDerivAt p.2.2 hemb
    have hdeq : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) p (0, 0, 1) = d :=
      hcomp.unique hd
    have hdb : d * db = 0 := by
      have : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) p (db • (0, 0, 1)) = 0 := by
        simpa using h3
      rw [map_smul, hdeq, smul_eq_mul, mul_comm] at this; exact this
    have hdb0 : db = 0 := (mul_eq_zero.mp hdb).resolve_left (by linarith [bendRho_pos])
    exact Prod.ext rfl (Prod.ext rfl hdb0)
  · -- On `{q.1 > 1/4}`, `bendV1Out q.1 q.2.2 = sin((bendRho/8) q.2.2)`!
    have ht' : 1 / 4 < p.1 := by linarith
    have hev : (fun q : ℝ × ℝ × ℝ => bendV1Out q.1 q.2.2) =ᶠ[𝓝 p] fun q => Real.sin ((bendRho / 8) * q.2.2) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds ht')
        fun q hq => bendV1Out_eq_sin (le_of_lt hq) q.2.2
    rw [hev.fderiv_eq] at h3
    have hsin_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Real.sin ((bendRho / 8) * q.2.2))
        ((Real.cos ((bendRho / 8) * p.2.2) * (bendRho / 8)) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
      have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (bendRho / 8) * q.2.2)
          ((bendRho / 8) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul (bendRho / 8)
      have hS := (Real.hasDerivAt_sin ((bendRho / 8) * p.2.2)).hasFDerivAt.comp p hL
      refine hS.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp; ring
    rw [hsin_fd.fderiv] at h3
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at h3
    have hcos_pos : 0 < Real.cos ((bendRho / 8) * p.2.2) := by
      have hbd := Real.one_sub_sq_div_two_le_cos (x := (bendRho / 8) * p.2.2)
      have harg : |(bendRho / 8) * p.2.2| ≤ 1 / 32 := by
        rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
        have hle := bendRho_le_eighth; have h0 := bendRho_pos; nlinarith [abs_nonneg p.2.2]
      have hsq : ((bendRho / 8) * p.2.2) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((bendRho / 8) * p.2.2)]
      linarith
    have hdb : db = 0 := (mul_eq_zero.mp h3).resolve_left (mul_pos hcos_pos (div_pos bendRho_pos (by norm_num))).ne'
    subst hdb h2
    obtain ⟨d, hd, hge⟩ := bendTau_deriv_t_ge (t := p.1) hb
    let emb : ℝ → ℝ × ℝ × ℝ := fun s => (s, p.2.1, p.2.2)
    have hemb : HasDerivAt emb (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    have hcomp := hfd_tau.comp_hasDerivAt p.1 hemb
    have hdeq : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) p (1, 0, 0) = d :=
      hcomp.unique hd
    have hdt_mul : d * dt = 0 := by
      have : fderiv ℝ (fun q : ℝ × ℝ × ℝ => bendTau q.1 q.2.2) p (dt • (1, 0, 0)) = 0 := by
        simpa using h1
      rw [map_smul, hdeq, smul_eq_mul, mul_comm] at this; exact this
    have hdt0 : dt = 0 := (mul_eq_zero.mp hdt_mul).resolve_left (by linarith)
    exact Prod.ext hdt0 (Prod.ext rfl rfl)

/-- Second factor `bendShrinkFrenet : (τ, v₀) ↦ qbFrenet τ (bendLam τ * v₀)`. -/
def bendShrinkFrenet (p : ℝ × ℝ) : ℝ × ℝ :=
  qbFrenet p.1 (bendLam p.1 * p.2)

lemma contDiff_bendShrinkFrenet : ContDiff ℝ ∞ bendShrinkFrenet :=
  contDiff_qbFrenet.comp (contDiff_fst.prodMk ((contDiff_bendLam.comp contDiff_fst).mul contDiff_snd))

lemma bendShrinkFrenet_of_le_quarter {τ v0 : ℝ} (hτ : τ ≤ 1 / 4) :
    bendShrinkFrenet (τ, v0) = (τ, bendLam τ * v0) := by
  unfold bendShrinkFrenet qbFrenet
  rw [qbX_eq_id_of_le_quarter hτ, qbY_eq_zero_of_le_quarter hτ, qbAngle_eq_zero hτ,
    Real.sin_zero, Real.cos_zero]
  ext <;> ring

lemma bendShrinkFrenet_injOn : Set.InjOn bendShrinkFrenet {p : ℝ × ℝ | |p.2| ≤ 3 / 2} := by
  rintro ⟨τ₁, a₁⟩ ha₁ ⟨τ₂, a₂⟩ ha₂ hEq
  have hw_le : ∀ {a : ℝ}, |a| ≤ 3 / 2 → |(bendRho / 8) * a| ≤ qbMaxWidth := fun {a} ha => by
    rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
    have h1 := bendRho_div8_le_qbMaxWidth
    have h0 := bendRho_pos
    nlinarith [qbMaxWidth_pos, abs_nonneg a]
  by_cases h1 : τ₁ ≤ -(1 / 2 : ℝ) <;> by_cases h2 : τ₂ ≤ -(1 / 2 : ℝ)
  · rw [bendShrinkFrenet_of_le_quarter (by linarith), bendShrinkFrenet_of_le_quarter (by linarith)] at hEq
    have hτ : τ₁ = τ₂ := (Prod.mk.inj hEq).1
    subst hτ
    have ha : a₁ = a₂ := mul_left_cancel₀ (bendLam_pos τ₁).ne' (Prod.mk.inj hEq).2
    exact Prod.ext rfl ha
  · exfalso
    push Not at h2
    have hx1 : (bendShrinkFrenet (τ₁, a₁)).1 = τ₁ := by
      rw [bendShrinkFrenet_of_le_quarter (by linarith)]
    have hx2_gt : -(1 / 2 : ℝ) < (bendShrinkFrenet (τ₂, a₂)).1 := by
      by_cases h20 : τ₂ ≤ 0
      · rw [bendShrinkFrenet_of_le_quarter (by linarith)]; exact h2
      · push Not at h20
        unfold bendShrinkFrenet qbFrenet
        dsimp only
        rw [bendLam_eq_rho h2.le]
        have hX0 : 0 ≤ qbX τ₂ := by rw [← qbX_zero]; exact qbX_mono h20.le
        have hw : |(bendRho / 8) * a₂ * Real.sin (qbAngle τ₂)| ≤ 1 / 8 := by
          rw [abs_mul]
          calc |(bendRho / 8) * a₂| * |Real.sin (qbAngle τ₂)|
              ≤ qbMaxWidth * 1 := mul_le_mul (hw_le ha₂) (Real.abs_sin_le_one _) (abs_nonneg _) qbMaxWidth_pos.le
            _ ≤ 1 / 8 := by linarith [qbMaxWidth_le]
        linarith [(abs_le.mp hw).2]
    have hxEq := congrArg Prod.fst hEq
    linarith
  · exfalso
    push Not at h1
    have hx2 : (bendShrinkFrenet (τ₂, a₂)).1 = τ₂ := by
      rw [bendShrinkFrenet_of_le_quarter (by linarith)]
    have hx1_gt : -(1 / 2 : ℝ) < (bendShrinkFrenet (τ₁, a₁)).1 := by
      by_cases h10 : τ₁ ≤ 0
      · rw [bendShrinkFrenet_of_le_quarter (by linarith)]; exact h1
      · push Not at h10
        unfold bendShrinkFrenet qbFrenet
        dsimp only
        rw [bendLam_eq_rho h1.le]
        have hX0 : 0 ≤ qbX τ₁ := by rw [← qbX_zero]; exact qbX_mono h10.le
        have hw : |(bendRho / 8) * a₁ * Real.sin (qbAngle τ₁)| ≤ 1 / 8 := by
          rw [abs_mul]
          calc |(bendRho / 8) * a₁| * |Real.sin (qbAngle τ₁)|
              ≤ qbMaxWidth * 1 := mul_le_mul (hw_le ha₁) (Real.abs_sin_le_one _) (abs_nonneg _) qbMaxWidth_pos.le
            _ ≤ 1 / 8 := by linarith [qbMaxWidth_le]
        linarith [(abs_le.mp hw).2]
    have hxEq := congrArg Prod.fst hEq
    linarith
  · push Not at h1 h2
    unfold bendShrinkFrenet at hEq
    rw [bendLam_eq_rho h1.le, bendLam_eq_rho h2.le] at hEq
    have hq := qbFrenet_injOn (x₁ := (τ₁, (bendRho / 8) * a₁)) (x₂ := (τ₂, (bendRho / 8) * a₂))
      (hw_le ha₁) (hw_le ha₂) hEq
    have hτ : τ₁ = τ₂ := congrArg Prod.fst hq
    have ha : a₁ = a₂ := mul_left_cancel₀ (div_pos bendRho_pos (by norm_num)).ne' (congrArg Prod.snd hq)
    exact Prod.ext hτ ha

lemma bendShrinkFrenet_bijective_fderiv {p : ℝ × ℝ} (ha : |p.2| ≤ 3 / 2) :
    Function.Bijective (fderiv ℝ bendShrinkFrenet p) := by
  by_cases hτ : p.1 < 1 / 4
  · have hev : bendShrinkFrenet =ᶠ[𝓝 p] fun q => (q.1, bendLam q.1 * q.2) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hτ)
        fun q hq => bendShrinkFrenet_of_le_quarter (le_of_lt hq)
    rw [hev.fderiv_eq]
    have hlamd := (contDiff_bendLam.differentiable (by simp) p.1).hasDerivAt
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, bendLam q.1 * q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((deriv bendLam p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (bendLam p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => bendLam q.1)
          ((deriv bendLam p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have hcomp := hlamd.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        refine hcomp.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
      have hm := h1.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk ?_
      refine hm.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
    rw [hfd.fderiv]
    suffices hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((deriv bendLam p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (bendLam p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hx : x = 0 := by simpa using congrArg Prod.fst hxy
    subst hx
    have hy : bendLam p.1 * y = 0 := by simpa using congrArg Prod.snd hxy
    exact Prod.ext rfl ((mul_eq_zero.mp hy).resolve_left (bendLam_pos p.1).ne')
  · have hτ' : -(1 / 2 : ℝ) < p.1 := by linarith
    let scale2 : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (bendRho / 8) * q.2)
    have hev : bendShrinkFrenet =ᶠ[𝓝 p] fun q => qbFrenet (scale2 q).1 (scale2 q).2 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hτ')
        fun q hq => by unfold bendShrinkFrenet scale2; rw [bendLam_eq_rho (le_of_lt hq)]
    rw [hev.fderiv_eq]
    have hscale_fd : HasFDerivAt scale2
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((bendRho / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (bendRho / 8))
    have hscale_bij : Function.Bijective (fderiv ℝ scale2 p) := by
      rw [hscale_fd.fderiv]
      suffices hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((bendRho / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ)) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; rintro ⟨x, y⟩ hxy
      have hx : x = 0 := by simpa using congrArg Prod.fst hxy
      have hy : (bendRho / 8) * y = 0 := by simpa using congrArg Prod.snd hxy
      exact Prod.ext hx ((mul_eq_zero.mp hy).resolve_left (div_pos bendRho_pos (by norm_num)).ne')
    have hqb_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => qbFrenet q.1 q.2) (scale2 p) :=
      (contDiff_qbFrenet.differentiable (by simp)) _
    change Function.Bijective (fderiv ℝ ((fun q : ℝ × ℝ => qbFrenet q.1 q.2) ∘ scale2) p)
    rw [fderiv_comp p hqb_diff hscale_fd.differentiableAt]
    have hw : |(bendRho / 8) * p.2| ≤ qbMaxWidth := by
      rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
      have h1 := bendRho_div8_le_qbMaxWidth; have h0 := bendRho_pos; nlinarith [qbMaxWidth_pos, abs_nonneg p.2]
    exact (qbFrenet_bijective_fderiv hw).comp hscale_bij

/-- Combined 3D coordinate map `(t, v₀, v₁) ↦ (φ_pos, v₀_out, v₁_out)` of the 90° bend. -/
def bendCoords3D (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let q := bendPsiEnd p
  let xy := bendShrinkFrenet (q.1, q.2.1)
  (bendPhiShift + xy.1, xy.2, q.2.2)

lemma contDiff_bendCoords3D : ContDiff ℝ ∞ bendCoords3D := by
  unfold bendCoords3D
  have hxy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => bendShrinkFrenet ((bendPsiEnd p).1, (bendPsiEnd p).2.1)) :=
    contDiff_bendShrinkFrenet.comp ((contDiff_fst.comp contDiff_bendPsiEnd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_bendPsiEnd))))
  exact (contDiff_const.add (contDiff_fst.comp hxy)).prodMk
    ((contDiff_snd.comp hxy).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_bendPsiEnd)))

lemma bendCoords3D_injOn : Set.InjOn bendCoords3D {p : ℝ × ℝ × ℝ | |p.2.1| ≤ 3 / 2 ∧ |p.2.2| ≤ 2} := by
  rintro p₁ hp₁ p₂ hp₂ hEq
  have h1 : bendShrinkFrenet ((bendPsiEnd p₁).1, (bendPsiEnd p₁).2.1) =
      bendShrinkFrenet ((bendPsiEnd p₂).1, (bendPsiEnd p₂).2.1) := by
    apply Prod.ext
    · have := congrArg Prod.fst hEq; dsimp [bendCoords3D] at this; linarith
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hEq
  have h2 : (bendPsiEnd p₁).2.2 = (bendPsiEnd p₂).2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hEq; exact this
  have h1' := bendShrinkFrenet_injOn (show |(bendPsiEnd p₁).2.1| ≤ 3 / 2 from hp₁.1)
    (show |(bendPsiEnd p₂).2.1| ≤ 3 / 2 from hp₂.1) h1
  have hpsi : bendPsiEnd p₁ = bendPsiEnd p₂ :=
    Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h1').2 h2)
  exact bendPsiEnd_injOn hp₁.2 hp₂.2 hpsi

lemma bendCoords3D_bijective_fderiv {p : ℝ × ℝ × ℝ} (ha : |p.2.1| ≤ 3 / 2) (hb : |p.2.2| ≤ 2) :
    Function.Bijective (fderiv ℝ bendCoords3D p) := by
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    let xy := bendShrinkFrenet (q.1, q.2.1)
    (bendPhiShift + xy.1, xy.2, q.2.2)
  have hEq : bendCoords3D = G ∘ bendPsiEnd := rfl
  have hG_cd : ContDiff ℝ ∞ G := by
    have hxy : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => bendShrinkFrenet (q.1, q.2.1)) :=
      contDiff_bendShrinkFrenet.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    exact (contDiff_const.add (contDiff_fst.comp hxy)).prodMk
      ((contDiff_snd.comp hxy).prodMk (contDiff_snd.comp contDiff_snd))
  have hG_bij : ∀ q : ℝ × ℝ × ℝ, |q.2.1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ G q) := fun q hq => by
    suffices hinj : Function.Injective (fderiv ℝ G q) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨dx, dy, dz⟩ hzero
    let proj12 : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hfd_xy : HasFDerivAt (fun r : ℝ × ℝ × ℝ => bendShrinkFrenet (r.1, r.2.1))
        ((fderiv ℝ bendShrinkFrenet (q.1, q.2.1)).comp proj12) q :=
      ((contDiff_bendShrinkFrenet.differentiable (by simp) _).hasFDerivAt).comp q proj12.hasFDerivAt
    have hfd_G : HasFDerivAt G
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ bendShrinkFrenet (q.1, q.2.1)).comp proj12)).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ bendShrinkFrenet (q.1, q.2.1)).comp proj12)).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q :=
      ((hasFDerivAt_const bendPhiShift q).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hfd_xy) |>.congr_fderiv (by simp)).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hfd_xy).prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
    rw [hfd_G.fderiv] at hzero
    have h12 : fderiv ℝ bendShrinkFrenet (q.1, q.2.1) (dx, dy) = (0, 0) := by
      have ha1 : (fderiv ℝ bendShrinkFrenet (q.1, q.2.1) (dx, dy)).1 = 0 := by
        simpa [proj12] using congrArg Prod.fst hzero
      have ha2 : (fderiv ℝ bendShrinkFrenet (q.1, q.2.1) (dx, dy)).2 = 0 := by
        simpa [proj12] using congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) hzero
      exact Prod.ext ha1 ha2
    have h3 : dz = 0 := by simpa using congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) hzero
    have hxy0 : (dx, dy) = (0, 0) :=
      (bendShrinkFrenet_bijective_fderiv hq).1 (by
        have h0 : fderiv ℝ bendShrinkFrenet (q.1, q.2.1) (0, 0) = (0, 0) := map_zero _
        exact h12.trans h0.symm)
    exact Prod.ext (Prod.mk.inj hxy0).1 (Prod.ext (Prod.mk.inj hxy0).2 h3)
  rw [hEq, fderiv_comp p (hG_cd.differentiable (by simp) _) (contDiff_bendPsiEnd.differentiable (by simp) _)]
  exact (hG_bij (bendPsiEnd p) ha).comp (bendPsiEnd_bijective_fderiv hb)

/-- Linear parameter map `r = ‖u‖ ↦ bendT0 + 2 * (1 - r) * (bendT1 - bendT0)`. -/
def bendParamT (r : ℝ) : ℝ := bendT0 + 2 * (1 - r) * (bendT1 - bendT0)

lemma bendParamT_one : bendParamT 1 = bendT0 := by unfold bendParamT; ring
lemma bendParamT_half : bendParamT (1 / 2) = bendT1 := by unfold bendParamT; ring

/-- Smooth 90°-bend collar map `torusBendNeck4D sgn : U → modelPuncturedTorus4D` (`sgn ∈ {+1, -1}`). -/
def torusBendNeck4D (sgn : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let c := bendCoords3D (bendParamT ‖u‖, v 0, v 1)
  torusThickMap ((‖u‖⁻¹) • u) (rotAngle2D (sgn * c.1) torusBaseE0) (WithLp.toLp 2 ![c.2.1, c.2.2])

/-- Open domain containing `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` on which `torusBendNeck4D` is a `C^∞` immersion. -/
def torusBendOpenDom : Set Euc4 :=
  {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}

lemma isOpen_torusBendOpenDom : IsOpen torusBendOpenDom := by
  have h1 : IsOpen {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have h2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 3 / 2} :=
    isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
  have h3 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 5 / 4} :=
    isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const
  exact h1.inter (h2.inter h3)

lemma torusBendAnnulus_subset_openDom :
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ torusBendOpenDom := fun _ hz =>
  ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩

lemma contDiffOn_torusBendNeck4D (sgn : ℝ) : ContDiffOn ℝ ∞ (torusBendNeck4D sgn) torusBendOpenDom := by
  have hnz : ∀ z ∈ torusBendOpenDom, (euc4ToEuc2Prod z).1 ≠ 0 := fun z hz =>
    norm_ne_zero_iff.mp (by linarith [hz.1])
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) torusBendOpenDom := by
    intro z hz
    exact ((contDiffAt_norm (𝕜 := ℝ) (hnz z hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hunit : ContDiffOn ℝ ∞ (fun z : Euc4 => (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1) torusBendOpenDom :=
    (hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun z : Euc4 => bendParamT ‖(euc4ToEuc2Prod z).1‖) torusBendOpenDom := by
    unfold bendParamT
    exact contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_const.sub hnorm)).mul contDiffOn_const)
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) torusBendOpenDom :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) torusBendOpenDom :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun z : Euc4 => bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)) torusBendOpenDom :=
    contDiff_bendCoords3D.comp_contDiffOn (ht.prodMk (hv0.prodMk hv1))
  have hc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).1) torusBendOpenDom :=
    contDiff_fst.comp_contDiffOn hc
  have hc21 : ContDiffOn ℝ ∞ (fun z : Euc4 => (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.1) torusBendOpenDom :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hc
  have hc22 : ContDiffOn ℝ ∞ (fun z : Euc4 => (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.2) torusBendOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hc
  have hphi : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      rotAngle2D (sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
        (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).1) torusBaseE0) torusBendOpenDom := by
    have hEq : (fun z : Euc4 => rotAngle2D (sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
        (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).1) torusBaseE0) =
        fun z => WithLp.toLp 2 ![Real.cos (sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
          (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).1),
          Real.sin (sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
          (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).1)] := by
      funext z; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul hc1)
    · exact Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hc1)
  have hsc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 + (1 / 4 : ℝ) * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.1)) torusBendOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul hc21)
  have hsc2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 + (1 / 4 : ℝ) * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.2)) torusBendOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul hc22)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hsc1.smul hunit).prodMk (hsc2.smul hphi))

lemma bendCoords3D_bounds {t v0 v1 : ℝ} (ht0 : bendT0 ≤ t) (ht1 : t ≤ bendT1)
    (hv : v0 ^ 2 + v1 ^ 2 ≤ 1) :
    let c := bendCoords3D (t, v0, v1)
    bendPhi0 ≤ c.1 ∧ c.1 ≤ Real.pi - 3 / 64 ∧
    (bendT0 < t → bendPhi0 < c.1) ∧
    c.2.1 ^ 2 + c.2.2 ^ 2 ≤ 1 ∧
    (t < bendT1 → (c.1 ≤ Real.pi - 5 / 16 ∨ c.2.1 ^ 2 + c.2.2 ^ 2 < 1)) := by
  have hv0 : |v0| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v1]) (by norm_num))
  have hv1 : |v1| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v0]) (by norm_num))
  have hv1_2 : |v1| ≤ 2 := hv1.trans (by norm_num)
  let τ := bendTau t v1
  let y1 := bendV1Out t v1
  have hτ_le_t : τ ≤ t := by
    dsimp only [τ, bendTau, bendChiEnd]
    have h0 := Real.smoothTransition.nonneg (8 * (t - 7 / 8))
    have hc := Real.cos_le_one ((bendRho / 8) * v1)
    nlinarith
  have hτ_le_t1 : τ ≤ bendT1 := hτ_le_t.trans ht1
  have hτ_ge_t0 : bendT0 ≤ τ := by
    by_cases hle : t ≤ 7 / 8
    · rw [show τ = t from bendTau_eq_self hle v1]; exact ht0
    · push Not at hle
      have hgt : 7 / 8 < τ := (bendTau_gt_iff hv1_2).mpr hle
      linarith [bendT0_lt]
  have hphi_bounds : bendPhi0 ≤ bendPhiShift + (bendShrinkFrenet (τ, v0)).1 ∧
      bendPhiShift + (bendShrinkFrenet (τ, v0)).1 ≤ Real.pi - 3 / 64 ∧
      (bendT0 < t → bendPhi0 < bendPhiShift + (bendShrinkFrenet (τ, v0)).1) := by
    by_cases hτ0 : τ ≤ 0
    · rw [bendShrinkFrenet_of_le_quarter (by linarith)]
      dsimp only
      have h1 : bendPhiShift + bendT0 = bendPhi0 := by unfold bendT0; ring
      refine ⟨by linarith, by linarith [bendPhiShift_le], fun hlt => ?_⟩
      have ht_le78 : t ≤ 7 / 8 := by
        by_contra hgt; push Not at hgt
        have := (bendTau_gt_iff hv1_2).mpr hgt; linarith
      have hτ_eq : τ = t := bendTau_eq_self ht_le78 v1
      linarith
    · push Not at hτ0
      have hlam : bendLam τ = bendRho / 8 := bendLam_eq_rho (by linarith)
      unfold bendShrinkFrenet qbFrenet
      rw [hlam]; dsimp only
      have hX_lo : 0 ≤ qbX τ := by rw [← qbX_zero]; exact qbX_mono hτ0.le
      have hX_hi : qbX τ ≤ qbX 1 := by
        by_cases h34 : 3 / 4 ≤ τ
        · rw [qbX_eq_const_of_ge_three_quarters h34]
        · push Not at h34
          exact qbX_mono (by linarith)
      have hsin_bd : |(bendRho / 8) * v0 * Real.sin (qbAngle τ)| ≤ 1 / 64 := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
        have h1 : bendRho / 8 ≤ 1 / 64 := by linarith [bendRho_le_eighth]
        have h2 : |v0| ≤ 1 := hv0
        have h3 : |Real.sin (qbAngle τ)| ≤ 1 := Real.abs_sin_le_one _
        have h0 : 0 ≤ bendRho / 8 := (div_pos bendRho_pos (by norm_num)).le
        calc (bendRho / 8) * |v0| * |Real.sin (qbAngle τ)|
            ≤ (1 / 64) * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _) (by norm_num)
          _ = 1 / 64 := by ring
      have hphi_lt : bendPhi0 < bendPhiShift - 1 / 64 := by
        have h1 := bendPhi0_lt_pi_div_three
        have h2 := bendPhiShift_gt
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        linarith
      have hsh_eq : bendPhiShift + qbX 1 = Real.pi - 1 / 16 := by unfold bendPhiShift; ring
      exact ⟨by linarith [(abs_le.mp hsin_bd).2], by linarith [(abs_le.mp hsin_bd).1, hsh_eq],
        fun _ => by linarith [(abs_le.mp hsin_bd).2]⟩
  have hnorm_v : (bendShrinkFrenet (τ, v0)).2 ^ 2 + y1 ^ 2 ≤ 1 ∧
      (t < bendT1 → (bendPhiShift + (bendShrinkFrenet (τ, v0)).1 ≤ Real.pi - 5 / 16 ∨
        (bendShrinkFrenet (τ, v0)).2 ^ 2 + y1 ^ 2 < 1)) := by
    by_cases ht_le0 : t ≤ 0
    · have hτ_eq : τ = t := bendTau_eq_self (by linarith) v1
      have hy1_eq : y1 = bendLam t * v1 := by dsimp [y1, bendV1Out]; rw [bendChiV1_eq_zero ht_le0]; ring
      rw [hτ_eq, bendShrinkFrenet_of_le_quarter (by linarith), hy1_eq]
      dsimp only
      have hlam := bendLam_bounds t
      have hsq : (bendLam t * v0) ^ 2 + (bendLam t * v1) ^ 2 = (bendLam t) ^ 2 * (v0 ^ 2 + v1 ^ 2) := by ring
      refine ⟨by rw [hsq]; nlinarith [hlam.1, hlam.2, bendRho_pos], fun _ => Or.inl (by linarith [bendPhiShift_le])⟩
    · push Not at ht_le0
      have hlam_t : bendLam t = bendRho / 8 := bendLam_eq_rho (by linarith)
      have hlam_τ : bendLam τ = bendRho / 8 := by
        refine bendLam_eq_rho ?_
        by_cases hle : t ≤ 7 / 8
        · rw [show τ = t from bendTau_eq_self hle v1]; linarith
        · push Not at hle; linarith [(bendTau_gt_iff hv1_2).mpr hle]
      have hy1_abs : |y1| ≤ 1 / 64 := by
        dsimp only [y1, bendV1Out]
        rw [hlam_t]
        have hχ0 : 0 ≤ bendChiV1 t := Real.smoothTransition.nonneg _
        have hχ1 : bendChiV1 t ≤ 1 := Real.smoothTransition.le_one _
        have hsin : |Real.sin ((bendRho / 8) * v1)| ≤ 1 / 64 :=
          (Real.abs_sin_le_abs).trans (by
            rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
            have := bendRho_le_eighth; nlinarith [bendRho_pos])
        have hlin : |(bendRho / 8) * v1| ≤ 1 / 64 := by
          rw [abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
          have := bendRho_le_eighth; nlinarith [bendRho_pos]
        calc |(1 - bendChiV1 t) * ((bendRho / 8) * v1) + bendChiV1 t * Real.sin ((bendRho / 8) * v1)|
            ≤ |(1 - bendChiV1 t) * ((bendRho / 8) * v1)| + |bendChiV1 t * Real.sin ((bendRho / 8) * v1)| := abs_add_le _ _
          _ = (1 - bendChiV1 t) * |(bendRho / 8) * v1| + bendChiV1 t * |Real.sin ((bendRho / 8) * v1)| := by
              rw [abs_mul (1 - bendChiV1 t), abs_mul (bendChiV1 t), abs_of_nonneg (by linarith), abs_of_nonneg hχ0]
          _ ≤ (1 - bendChiV1 t) * (1 / 64) + bendChiV1 t * (1 / 64) :=
              add_le_add (mul_le_mul_of_nonneg_left hlin (by linarith)) (mul_le_mul_of_nonneg_left hsin hχ0)
          _ = 1 / 64 := by ring
      by_cases hle78 : t ≤ 7 / 8
      · have hτ_eq : τ = t := bendTau_eq_self hle78 v1
        unfold bendShrinkFrenet qbFrenet
        rw [hlam_τ, hτ_eq]; dsimp only
        have hY_lo : 0 ≤ qbY t := by rw [← qbY_zero]; exact qbY_mono ht_le0.le
        have hY_hi : qbY t ≤ 7 / 8 := by
          calc qbY t ≤ qbY (7 / 8) := qbY_mono hle78
            _ = qbY 1 + (7 / 8 - 1) := qbY_eq_linear_of_ge_three_quarters (by norm_num)
            _ ≤ 7 / 8 := by linarith [qbY_one_bounds.2]
        have hcos_bd : |(bendRho / 8) * v0 * Real.cos (qbAngle t)| ≤ 1 / 64 := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos bendRho_pos (by norm_num))]
          have h1 : bendRho / 8 ≤ 1 / 64 := by linarith [bendRho_le_eighth]
          calc (bendRho / 8) * |v0| * |Real.cos (qbAngle t)|
              ≤ (1 / 64) * 1 * 1 := mul_le_mul (mul_le_mul h1 hv0 (abs_nonneg _) (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 / 64 := by ring
        have hlt1 : (qbY t + (bendRho / 8) * v0 * Real.cos (qbAngle t)) ^ 2 + y1 ^ 2 < 1 := by
          have ha1 := abs_le.mp hcos_bd
          have ha2 := abs_le.mp hy1_abs
          nlinarith only [hY_lo, hY_hi, ha1.1, ha1.2, ha2.1, ha2.2]
        exact ⟨hlt1.le, fun _ => Or.inr hlt1⟩
      · push Not at hle78
        have hτ_gt : 7 / 8 < τ := (bendTau_gt_iff hv1_2).mpr hle78
        have hy1_sin : y1 = Real.sin ((bendRho / 8) * v1) := bendV1Out_eq_sin (by linarith) v1
        unfold bendShrinkFrenet qbFrenet
        rw [hlam_τ, qbAngle_eq_pi_div_two (by linarith), Real.cos_pi_div_two, mul_zero, add_zero,
          qbY_eq_linear_of_ge_three_quarters (by linarith)]
        dsimp only
        have hτ_t1 : bendTau bendT1 v1 = bendT1 + (Real.cos ((bendRho / 8) * v1) - 1) := by
          unfold bendTau; rw [bendChiEnd_eq_one bendT1_bounds.1]; ring
        have hY_t1 : qbY 1 + (bendTau bendT1 v1 - 1) = Real.cos ((bendRho / 8) * v1) := by
          rw [hτ_t1]; unfold bendT1; ring
        have hY_nn : 0 ≤ qbY 1 + (τ - 1) := by linarith [qbY_one_bounds.1]
        have hY_le : qbY 1 + (τ - 1) ≤ Real.cos ((bendRho / 8) * v1) := by
          rw [← hY_t1]; linarith [(bendTau_strictMono hv1_2).monotone ht1]
        have hcs := Real.cos_sq_add_sin_sq ((bendRho / 8) * v1)
        refine ⟨by rw [hy1_sin]; nlinarith [hY_nn, hY_le, hcs], fun hlt => Or.inr ?_⟩
        have hY_lt : qbY 1 + (τ - 1) < Real.cos ((bendRho / 8) * v1) := by
          rw [← hY_t1]; linarith [bendTau_strictMono hv1_2 hlt]
        rw [hy1_sin]; nlinarith [hY_nn, hY_lt, hcs]
  exact ⟨hphi_bounds.1, hphi_bounds.2.1, hphi_bounds.2.2, hnorm_v.1, hnorm_v.2⟩

lemma torusBendNeck4D_outer_seam {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    torusBendNeck4D sgn z =
      torusThickMap (euc4ToEuc2Prod z).1 (chordS1 (sgn * (1 / 2))) (euc4ToEuc2Prod z).2 := by
  unfold torusBendNeck4D
  dsimp only
  rw [hu, inv_one, one_smul, bendParamT_one]
  have ht0_le : bendT0 ≤ -(3 / 4 : ℝ) := by linarith [bendT0_lt]
  have hc : bendCoords3D (bendT0, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1) =
      (bendPhi0, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1) := by
    unfold bendCoords3D bendPsiEnd
    dsimp only
    rw [bendTau_eq_self (by linarith) _, bendV1Out, bendChiV1_eq_zero (by linarith),
      bendShrinkFrenet_of_le_quarter (by linarith), bendLam_eq_one ht0_le]
    exact Prod.ext (by unfold bendT0; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
  rw [hc]
  dsimp only
  rw [rotAngle2D_bendPhi0 sgn hsgn]
  have hv_eq : (WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1] : Euc2) = (euc4ToEuc2Prod z).2 := by
    ext i; fin_cases i <;> rfl
  rw [hv_eq]

lemma torusBendNeck4D_inner_seam_pos {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ = 1 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    torusBendNeck4D 1 z =
      torusBasisAMap (subDiscW0AttachingCoord (α := -(1 / 2)) (ρ := bendRho) bendRho_pos
        (by rw [abs_neg, abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])
        (flipV0Attaching ⟨(⟨(2 : ℝ) • u, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu]; norm_num⟩,
          ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
            change (2 : ℝ) • u ∈ Metric.sphere 0 1
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu]; norm_num⟩)) := by
  intro u v
  have hinv : (‖u‖⁻¹) • u = (2 : ℝ) • u := by rw [hu]; norm_num
  have ht1 := bendT1_bounds.1
  have hv1_2 : |v 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans (by linarith)
  have hτ_gt : 7 / 8 < bendTau bendT1 (v 1) := (bendTau_gt_iff hv1_2).mpr (by linarith)
  have hτ_eq : bendTau bendT1 (v 1) = bendT1 + (Real.cos ((bendRho / 8) * v 1) - 1) := by
    unfold bendTau; rw [bendChiEnd_eq_one ht1]; ring
  have hc : bendCoords3D (bendT1, v 0, v 1) =
      (Real.pi - (1 / 16 + (bendRho / 8) * v 0), Real.cos ((bendRho / 8) * v 1), Real.sin ((bendRho / 8) * v 1)) := by
    unfold bendCoords3D bendPsiEnd bendShrinkFrenet qbFrenet
    dsimp only
    rw [bendV1Out_eq_sin (by linarith), bendLam_eq_rho (by linarith),
      qbAngle_eq_pi_div_two (by linarith), Real.sin_pi_div_two, Real.cos_pi_div_two,
      qbX_eq_const_of_ge_three_quarters (by linarith), qbY_eq_linear_of_ge_three_quarters (by linarith), hτ_eq]
    ext
    · unfold bendPhiShift; ring
    · unfold bendT1; ring
    · rfl
  unfold torusBendNeck4D torusBasisAMap subDiscW0AttachingCoord flipV0Attaching flipV0_2D
  dsimp only [u, v] at hinv hc ⊢
  rw [hinv, hu, bendParamT_half, hc]
  dsimp only
  rw [one_mul, rotAngle2D_pi_sub]
  congr 1
  · congr 1; simp only [Matrix.cons_val_zero]; ring
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      congr 1; ring
    · simp only [Fin.mk_one, Fin.isValue, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      congr 1; ring

lemma torusBendNeck4D_inner_seam_neg {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ = 1 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    torusBendNeck4D (-1) z =
      torusBasisAMap (subDiscW0AttachingCoord (α := 1 / 2) (ρ := bendRho) bendRho_pos
        (by rw [abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth])
        ⟨(⟨(2 : ℝ) • u, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu]; norm_num⟩,
          ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
            change (2 : ℝ) • u ∈ Metric.sphere 0 1
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu]; norm_num⟩) := by
  intro u v
  have hinv : (‖u‖⁻¹) • u = (2 : ℝ) • u := by rw [hu]; norm_num
  have ht1 := bendT1_bounds.1
  have hv1_2 : |v 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans (by linarith)
  have hτ_gt : 7 / 8 < bendTau bendT1 (v 1) := (bendTau_gt_iff hv1_2).mpr (by linarith)
  have hτ_eq : bendTau bendT1 (v 1) = bendT1 + (Real.cos ((bendRho / 8) * v 1) - 1) := by
    unfold bendTau; rw [bendChiEnd_eq_one ht1]; ring
  have hc : bendCoords3D (bendT1, v 0, v 1) =
      (Real.pi - (1 / 16 + (bendRho / 8) * v 0), Real.cos ((bendRho / 8) * v 1), Real.sin ((bendRho / 8) * v 1)) := by
    unfold bendCoords3D bendPsiEnd bendShrinkFrenet qbFrenet
    dsimp only
    rw [bendV1Out_eq_sin (by linarith), bendLam_eq_rho (by linarith),
      qbAngle_eq_pi_div_two (by linarith), Real.sin_pi_div_two, Real.cos_pi_div_two,
      qbX_eq_const_of_ge_three_quarters (by linarith), qbY_eq_linear_of_ge_three_quarters (by linarith), hτ_eq]
    ext
    · unfold bendPhiShift; ring
    · unfold bendT1; ring
    · rfl
  unfold torusBendNeck4D torusBasisAMap subDiscW0AttachingCoord
  dsimp only [u, v] at hinv hc ⊢
  rw [hinv, hu, bendParamT_half, hc]
  dsimp only
  rw [neg_one_mul, rotAngle2D_neg_pi_sub]
  congr 1
  · congr 1; simp only [Matrix.cons_val_zero]; ring
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      congr 1; ring
    · simp only [Fin.mk_one, Fin.isValue, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      congr 1; ring

lemma torusBendNeck4D_mem_torus {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {z : Euc4} (h1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusBendNeck4D sgn z ∈ modelPuncturedTorus4D := by
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  have ht_lo : bendT0 ≤ bendParamT ‖u‖ := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; nlinarith
  have ht_hi : bendParamT ‖u‖ ≤ bendT1 := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; nlinarith
  have hvsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg v]
  have hb := bendCoords3D_bounds ht_lo ht_hi hvsq
  set c := bendCoords3D (bendParamT ‖u‖, v 0, v 1)
  have hθ_norm : ‖(‖u‖⁻¹) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ_norm : ‖rotAngle2D (sgn * c.1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv_norm : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ^ 2 ≤ 1 := by
      rw [euc2_norm_sq_expand]; exact hb.2.2.2.1
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)]
  have hφ_dist : (1 / 4 : ℝ) ≤ ‖rotAngle2D (sgn * c.1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq (sgn * c.1)
    have hcos_eq : Real.cos (sgn * c.1) = Real.cos c.1 := by
      rcases hsgn with rfl | rfl <;> simp
    have hcos_le : Real.cos c.1 ≤ 7 / 8 := by
      rw [← cos_bendPhi0]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
        ⟨by linarith [bendPhi0_pos, hb.1], by linarith [hb.2.1]⟩ hb.1
    nlinarith only [hcs, hcos_eq, hcos_le]
  refine ⟨((⟨(‖u‖⁻¹) • u, mem_sphere_zero_iff_norm.mpr hθ_norm⟩,
      ⟨rotAngle2D (sgn * c.1) torusBaseE0, mem_sphere_zero_iff_norm.mpr hφ_norm⟩),
      ⟨WithLp.toLp 2 ![c.2.1, c.2.2], mem_closedBall_zero_iff.mpr hv_norm⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + ‖rotAngle2D (sgn * c.1) torusBaseE0 - torusBaseE0‖ ^ 2
  linarith [sq_nonneg ‖(‖u‖⁻¹) • u - torusBaseE0‖]

lemma torusBendNeck4D_injOn {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    Set.InjOn (torusBendNeck4D sgn)
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  rintro z₁ hz₁ z₂ hz₂ hEq
  let u₁ := (euc4ToEuc2Prod z₁).1; let v₁ := (euc4ToEuc2Prod z₁).2
  let u₂ := (euc4ToEuc2Prod z₂).1; let v₂ := (euc4ToEuc2Prod z₂).2
  have hu1_pos : 0 < ‖u₁‖ := by linarith [hz₁.1]
  have hu2_pos : 0 < ‖u₂‖ := by linarith [hz₂.1]
  have ht1_b : bendT0 ≤ bendParamT ‖u₁‖ ∧ bendParamT ‖u₁‖ ≤ bendT1 := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; constructor <;> nlinarith [hz₁.1, hz₁.2.1]
  have ht2_b : bendT0 ≤ bendParamT ‖u₂‖ ∧ bendParamT ‖u₂‖ ≤ bendT1 := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; constructor <;> nlinarith [hz₂.1, hz₂.2.1]
  have hv1_sq : v₁ 0 ^ 2 + v₁ 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_expand]; nlinarith [hz₁.2.2, norm_nonneg v₁]
  have hv2_sq : v₂ 0 ^ 2 + v₂ 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_expand]; nlinarith [hz₂.2.2, norm_nonneg v₂]
  have hb1 := bendCoords3D_bounds ht1_b.1 ht1_b.2 hv1_sq
  have hb2 := bendCoords3D_bounds ht2_b.1 ht2_b.2 hv2_sq
  set c₁ := bendCoords3D (bendParamT ‖u₁‖, v₁ 0, v₁ 1)
  set c₂ := bendCoords3D (bendParamT ‖u₂‖, v₂ 0, v₂ 1)
  have hθ1 : ‖(‖u₁‖⁻¹) • u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu1_pos, inv_mul_cancel₀ hu1_pos.ne']
  have hθ2 : ‖(‖u₂‖⁻¹) • u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu2_pos, inv_mul_cancel₀ hu2_pos.ne']
  have hφ1 : ‖rotAngle2D (sgn * c₁.1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφ2 : ‖rotAngle2D (sgn * c₂.1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hnv1 : ‖(WithLp.toLp 2 ![c₁.2.1, c₁.2.2] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![c₁.2.1, c₁.2.2] : Euc2)‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; exact hb1.2.2.2.1
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c₁.2.1, c₁.2.2] : Euc2)]
  have hnv2 : ‖(WithLp.toLp 2 ![c₂.2.1, c₂.2.2] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![c₂.2.1, c₂.2.2] : Euc2)‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; exact hb2.2.2.2.1
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c₂.2.1, c₂.2.2] : Euc2)]
  have hθ_eq : (‖u₁‖⁻¹) • u₁ = (‖u₂‖⁻¹) • u₂ := by
    have h := congrArg torusThickInvTheta hEq
    unfold torusBendNeck4D at h; dsimp only [u₁, u₂, v₁, v₂, c₁, c₂] at h
    rwa [(torusThickInv_leftInverse hθ1 hφ1 hnv1).1, (torusThickInv_leftInverse hθ2 hφ2 hnv2).1] at h
  have hφ_eq : rotAngle2D (sgn * c₁.1) torusBaseE0 = rotAngle2D (sgn * c₂.1) torusBaseE0 := by
    have h := congrArg torusThickInvPhi hEq
    unfold torusBendNeck4D at h; dsimp only [u₁, u₂, v₁, v₂, c₁, c₂] at h
    rwa [(torusThickInv_leftInverse hθ1 hφ1 hnv1).2.1, (torusThickInv_leftInverse hθ2 hφ2 hnv2).2.1] at h
  have hv_eq : (WithLp.toLp 2 ![c₁.2.1, c₁.2.2] : Euc2) = WithLp.toLp 2 ![c₂.2.1, c₂.2.2] := by
    have h := congrArg torusThickInvV hEq
    unfold torusBendNeck4D at h; dsimp only [u₁, u₂, v₁, v₂, c₁, c₂] at h
    rwa [(torusThickInv_leftInverse hθ1 hφ1 hnv1).2.2, (torusThickInv_leftInverse hθ2 hφ2 hnv2).2.2] at h
  have hsc1 : sgn * c₁.1 ∈ Set.Ioo (-Real.pi) Real.pi := by
    rcases hsgn with rfl | rfl <;> constructor <;> linarith [hb1.1, hb1.2.1, bendPhi0_pos]
  have hsc2 : sgn * c₂.1 ∈ Set.Ioo (-Real.pi) Real.pi := by
    rcases hsgn with rfl | rfl <;> constructor <;> linarith [hb2.1, hb2.2.1, bendPhi0_pos]
  have hc1_eq : c₁.1 = c₂.1 := by
    have h := rotAngle2D_torusBaseE0_injOn hsc1 hsc2 hφ_eq
    rcases hsgn with rfl | rfl <;> linarith
  have hc_eq : c₁ = c₂ := Prod.ext hc1_eq (Prod.ext
    (by simpa using congrArg (fun w : Euc2 => w 0) hv_eq)
    (by simpa using congrArg (fun w : Euc2 => w 1) hv_eq))
  have hp_eq := bendCoords3D_injOn
    ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans (by linarith [hz₁.2.2]),
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans (by linarith [hz₁.2.2])⟩
    ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 0).trans (by linarith [hz₂.2.2]),
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 1).trans (by linarith [hz₂.2.2])⟩ hc_eq
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
    have ht := congrArg Prod.fst hp_eq; unfold bendParamT at ht
    have hdiff : bendT1 - bendT0 > 0 := by linarith [bendT0_lt, bendT1_bounds.1]
    nlinarith
  have hu_eq : u₁ = u₂ := by
    have := congrArg (fun w : Euc2 => ‖u₁‖ • w) hθ_eq
    rw [hnorm_eq] at this
    rw [← hnorm_eq, smul_smul, mul_inv_cancel₀ hu1_pos.ne', one_smul, hnorm_eq,
      smul_smul, mul_inv_cancel₀ hu2_pos.ne', one_smul] at this
    exact this
  have hv_eq' : v₁ = v₂ := by
    ext i; fin_cases i
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hp_eq
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hp_eq
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq')

/-- Auxiliary lemma: `d((1 + a/4) • θ) = 0` with `‖θ‖ = 1` and `1 + a/4 ≠ 0` forces `da = 0 ∧ dθ = 0`. -/
private lemma smul_unit_deriv_eq_zero {θ dθ : Euc2} {a da : ℝ}
    (hθ : ‖θ‖ = 1) (horth : inner ℝ dθ θ = 0) (hne : 1 + (1 / 4 : ℝ) * a ≠ 0)
    (h : ((1 / 4 : ℝ) * da) • θ + (1 + (1 / 4 : ℝ) * a) • dθ = 0) :
    da = 0 ∧ dθ = 0 := by
  have hin : inner ℝ (((1 / 4 : ℝ) * da) • θ + (1 + (1 / 4 : ℝ) * a) • dθ) θ = 0 := by
    rw [h, inner_zero_left]
  rw [inner_add_left, inner_smul_left, inner_smul_left, horth, real_inner_self_eq_norm_sq, hθ] at hin
  simp only [RCLike.conj_to_real, one_pow, mul_one, mul_zero, add_zero] at hin
  have hda : da = 0 := by linarith
  subst hda
  simp only [mul_zero, zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.mp h).resolve_left hne⟩

/-- Bijective differential of `torusBendNeck4D sgn` on a full open neighborhood of `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`. -/
lemma torusBendNeck4D_bijective_fderiv {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {z : Euc4} (hz : z ∈ torusBendOpenDom)
    (hc_v0 : |((bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.1)| < 2)
    (hc_v1 : |((bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.2)| < 2) :
    Function.Bijective (fderiv ℝ (torusBendNeck4D sgn) z) := by
  suffices hinj : Function.Injective (fderiv ℝ (torusBendNeck4D sgn) z) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let du := (euc4ToEuc2Prod w).1
  let dv := (euc4ToEuc2Prod w).2
  have hu_pos : 0 < ‖u‖ := by linarith [hz.1]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  let θ : Euc2 := (‖u‖⁻¹) • u
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  -- Compute differentials of `r(z) = ‖u‖`, `θ(z) = u/‖u‖`, `c(z) = bendCoords3D(...)`, and `φ(z) = rotAngle2D(sgn * c.1) e₀`.
  have hnorm_fd : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖)
      ((innerSL ℝ θ).comp euc4FstCLM) z := by
    have hsq_fd : HasFDerivAt (fun q : Euc2 => ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
      have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
      simp only [id_eq] at h
      have hEqf : (fun q : Euc2 => ‖q‖ ^ 2) = fun q => inner ℝ q q := funext fun q => (real_inner_self_eq_norm_sq q).symm
      rw [hEqf]
      refine h.congr_fderiv ?_
      ext y; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm y u]; ring
    have hsqrt_fd : HasDerivAt Real.sqrt (1 / (2 * ‖u‖)) (‖u‖ ^ 2) := by
      have h := Real.hasDerivAt_sqrt (pow_ne_zero 2 hu_pos.ne')
      rwa [Real.sqrt_sq hu_pos.le] at h
    have h1 : HasFDerivAt (fun q : Euc2 => ‖q‖) (innerSL ℝ θ) u := by
      have h := hsqrt_fd.comp_hasFDerivAt u hsq_fd
      have hEqf : Real.sqrt ∘ (fun q : Euc2 => ‖q‖ ^ 2) = fun q : Euc2 => ‖q‖ :=
        funext fun q => Real.sqrt_sq (norm_nonneg q)
      rw [hEqf] at h
      refine h.congr_fderiv ?_
      ext y; simp only [smul_apply, innerSL_apply_apply, θ, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      field_simp [hu_pos.ne']
    exact h1.comp z euc4FstCLM.hasFDerivAt
  have hinv_fd : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖⁻¹)
      ((-(‖u‖ ^ 2)⁻¹) • ((innerSL ℝ θ).comp euc4FstCLM)) z := by
    have h1 := (hasDerivAt_inv hu_pos.ne').hasFDerivAt.comp z hnorm_fd
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; simp; ring
  have hθ_fd : HasFDerivAt (fun x : Euc4 => (‖(euc4ToEuc2Prod x).1‖⁻¹) • (euc4ToEuc2Prod x).1)
      (((innerSL ℝ θ).comp euc4FstCLM).smulRight ((-(‖u‖⁻¹)) • θ) + (‖u‖⁻¹) • euc4FstCLM) z := by
    have hm := hinv_fd.smul euc4FstCLM.hasFDerivAt
    refine hm.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [add_comm]
    congr 1
    dsimp only [θ, u]
    change ((-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹ * inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod x).1)) •
        (euc4ToEuc2Prod z).1 =
      inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod x).1 •
        (-(‖(euc4ToEuc2Prod z).1‖⁻¹)) • (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1
    rw [smul_smul, smul_smul]
    congr 1; ring
  let p0 : ℝ × ℝ × ℝ := (bendParamT ‖u‖, v 0, v 1)
  have hL_p0 : HasFDerivAt (fun x : Euc4 => (bendParamT ‖(euc4ToEuc2Prod x).1‖,
      (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1))
      (((-2 * (bendT1 - bendT0)) • ((innerSL ℝ θ).comp euc4FstCLM)).prod
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).prod
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
    have ht_fd : HasFDerivAt (fun x : Euc4 => bendParamT ‖(euc4ToEuc2Prod x).1‖)
        ((-2 * (bendT1 - bendT0)) • ((innerSL ℝ θ).comp euc4FstCLM)) z := by
      unfold bendParamT
      have h1 := (hasFDerivAt_const bendT0 z).add
        ((((hasFDerivAt_const (1 : ℝ) z).sub hnorm_fd).const_mul 2).mul_const (bendT1 - bendT0))
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro x; simp; ring
    exact ht_fd.prodMk ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt)
  let Lc : Euc4 →L[ℝ] ℝ × ℝ × ℝ := (fderiv ℝ bendCoords3D p0).comp
    (((-2 * (bendT1 - bendT0)) • ((innerSL ℝ θ).comp euc4FstCLM)).prod
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).prod
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))
  have hc_fd : HasFDerivAt (fun x : Euc4 => bendCoords3D (bendParamT ‖(euc4ToEuc2Prod x).1‖,
      (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1)) Lc z :=
    HasFDerivAt.comp (g := bendCoords3D) z ((contDiff_bendCoords3D.differentiable (by simp) p0).hasFDerivAt) hL_p0
  set c0 := bendCoords3D p0
  let φ : Euc2 := rotAngle2D (sgn * c0.1) torusBaseE0
  let φ_perp : Euc2 := WithLp.toLp 2 ![-Real.sin (sgn * c0.1), Real.cos (sgn * c0.1)]
  have hφ_norm : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφ_orth : inner ℝ φ_perp φ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [φ, φ_perp, rotAngle2D, torusBaseE0]; ring
  have hφ_fd : HasFDerivAt (fun x : Euc4 => rotAngle2D (sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod x).1‖,
      (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1)).1) torusBaseE0)
      (((sgn • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Lc)).smulRight φ_perp)) z := by
    have hc1_fd : HasFDerivAt (fun x : Euc4 => sgn * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod x).1‖,
        (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1)).1)
        (sgn • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Lc)) z :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp z hc_fd).const_mul sgn
    have hrot : HasDerivAt (fun a : ℝ => rotAngle2D a torusBaseE0) φ_perp (sgn * c0.1) := by
      have hEq : (fun a : ℝ => rotAngle2D a torusBaseE0) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun a => ![Real.cos a, Real.sin a] := by
        funext a; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [hEq]
      have hpi : HasDerivAt (fun a : ℝ => ![Real.cos a, Real.sin a]) ![-Real.sin (sgn * c0.1), Real.cos (sgn * c0.1)] (sgn * c0.1) := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact Real.hasDerivAt_cos _
        · exact Real.hasDerivAt_sin _
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hpi)
    have hcomp := hrot.hasFDerivAt.comp z hc1_fd
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; simp [smul_smul]
  have hsc1_fd : HasFDerivAt (fun x : Euc4 => 1 + (1 / 4 : ℝ) * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod x).1‖,
      (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1)).2.1)
      ((1 / 4 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp Lc))) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).add
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp z hc_fd).const_mul (1 / 4 : ℝ))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; simp
  have hsc2_fd : HasFDerivAt (fun x : Euc4 => 1 + (1 / 4 : ℝ) * (bendCoords3D (bendParamT ‖(euc4ToEuc2Prod x).1‖,
      (euc4ToEuc2Prod x).2 0, (euc4ToEuc2Prod x).2 1)).2.2)
      ((1 / 4 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp Lc))) z := by
    have h1 := (hasFDerivAt_const (1 : ℝ) z).add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp z hc_fd).const_mul (1 / 4 : ℝ))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; simp
  have htot_raw := euc2ProdToEuc4CLM.hasFDerivAt.comp z ((hsc1_fd.smul hθ_fd).prodMk (hsc2_fd.smul hφ_fd))
  have htot : HasFDerivAt (torusBendNeck4D sgn) _ z := htot_raw
  rw [htot.fderiv] at hw
  have hw_pair := congrArg euc4ToEuc2Prod hw
  have hzero_pair : euc4ToEuc2Prod 0 = (0, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
  change euc4ToEuc2Prod (euc2ProdToEuc4 _) = euc4ToEuc2Prod 0 at hw_pair
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, hzero_pair] at hw_pair
  have hL1 : ((1 / 4 : ℝ) * (Lc w).2.1) • θ +
      (1 + (1 / 4 : ℝ) * c0.2.1) • (inner ℝ θ du • (-(‖u‖⁻¹) • θ) + (‖u‖⁻¹) • du) = 0 := by
    have h1 := congrArg Prod.fst hw_pair
    dsimp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1
    change (1 + (1 / 4 : ℝ) * c0.2.1) • (inner ℝ θ du • (-(‖u‖⁻¹) • θ) + (‖u‖⁻¹) • du) +
      ((1 / 4 : ℝ) * (Lc w).2.1) • θ = 0 at h1
    rwa [add_comm] at h1
  have hL2 : ((1 / 4 : ℝ) * (Lc w).2.2) • φ +
      (1 + (1 / 4 : ℝ) * c0.2.2) • ((sgn * (Lc w).1) • φ_perp) = 0 := by
    have h2 := congrArg Prod.snd hw_pair
    dsimp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h2
    change (1 + (1 / 4 : ℝ) * c0.2.2) • ((sgn * (Lc w).1) • φ_perp) +
      ((1 / 4 : ℝ) * (Lc w).2.2) • φ = 0 at h2
    rwa [add_comm] at h2
  have hdθ_orth : inner ℝ (inner ℝ θ du • (-(‖u‖⁻¹) • θ) + (‖u‖⁻¹) • du) θ = 0 := by
    rw [inner_add_left, real_inner_smul_left (-(‖u‖⁻¹) • θ) θ, real_inner_smul_left θ θ,
      real_inner_self_eq_norm_sq, hθ_norm, real_inner_smul_left du θ, real_inner_comm du θ]
    ring
  have hdφ_orth : inner ℝ ((sgn * (Lc w).1) • φ_perp) φ = 0 := by
    rw [inner_smul_left, hφ_orth, mul_zero]
  have h1ne : 1 + (1 / 4 : ℝ) * c0.2.1 ≠ 0 := by linarith [(abs_lt.mp hc_v0).1]
  have h2ne : 1 + (1 / 4 : ℝ) * c0.2.2 ≠ 0 := by linarith [(abs_lt.mp hc_v1).1]
  obtain ⟨hLc21, hdθ0⟩ := smul_unit_deriv_eq_zero hθ_norm hdθ_orth h1ne hL1
  obtain ⟨hLc22, hdφ0⟩ := smul_unit_deriv_eq_zero hφ_norm hdφ_orth h2ne hL2
  have hφp_ne : φ_perp ≠ 0 := by
    intro h0
    have hsq : ‖φ_perp‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp [φ_perp, Real.sin_sq_add_cos_sq]
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq; norm_num at hsq
  have hLc1 : (Lc w).1 = 0 := by
    have h := (smul_eq_zero.mp hdφ0).resolve_right hφp_ne
    rcases hsgn with rfl | rfl <;> linarith
  have hLc_zero : Lc w = (0, 0, 0) := Prod.ext hLc1 (Prod.ext hLc21 hLc22)
  have hv0_bd : |v 0| ≤ 3 / 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans (by linarith [hz.2.2])
  have hv1_bd : |v 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans (by linarith [hz.2.2])
  have harg_zero : (((-2 * (bendT1 - bendT0)) • ((innerSL ℝ θ).comp euc4FstCLM)).prod
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).prod
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) w = (0, 0, 0) := by
    have h0 : fderiv ℝ bendCoords3D p0 (0, 0, 0) = (0, 0, 0) := map_zero _
    exact (bendCoords3D_bijective_fderiv (p := p0) hv0_bd hv1_bd).1 (hLc_zero.trans h0.symm)
  have hdu_rad : inner ℝ θ du = 0 := by
    have h := congrArg Prod.fst harg_zero
    change (-2 * (bendT1 - bendT0)) * inner ℝ θ du = 0 at h
    have hdiff : bendT1 - bendT0 > 0 := by linarith [bendT0_lt, bendT1_bounds.1]
    nlinarith
  have hdu0 : du = 0 := by
    rw [hdu_rad, zero_smul, zero_add] at hdθ0
    exact (smul_eq_zero.mp hdθ0).resolve_left (inv_ne_zero hu_pos.ne')
  have hdv0 : dv = 0 := by
    ext i; fin_cases i
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) harg_zero
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) harg_zero
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
  change euc2ProdToEuc4 (du, dv) = 0
  rw [hdu0, hdv0]; exact map_zero euc2ProdToEuc4CLM

/-- Open neighborhood `torusBendImmDom` of `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` on which `torusBendNeck4D sgn`
is `C^∞` with bijective differential everywhere! -/
def torusBendImmDom : Set Euc4 :=
  torusBendOpenDom ∩
    {z : Euc4 | |(bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
        (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.1| < 2 ∧
      |(bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
        (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)).2.2| < 2}

lemma isOpen_torusBendImmDom : IsOpen torusBendImmDom := by
  have hcont : ContinuousOn (fun z : Euc4 => bendCoords3D (bendParamT ‖(euc4ToEuc2Prod z).1‖,
      (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1)) torusBendOpenDom := by
    have hnorm : ContinuousOn (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) torusBendOpenDom :=
      (continuous_norm.comp euc4FstCLM.continuous).continuousOn
    have ht : ContinuousOn (fun z : Euc4 => bendParamT ‖(euc4ToEuc2Prod z).1‖) torusBendOpenDom := by
      unfold bendParamT
      exact continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub hnorm)).mul continuousOn_const)
    exact contDiff_bendCoords3D.continuous.comp_continuousOn
      (ht.prodMk (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).continuousOn.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).continuousOn))
  have h1 := ((continuous_abs.comp (continuous_fst.comp continuous_snd)).comp_continuousOn hcont).isOpen_inter_preimage
    isOpen_torusBendOpenDom (isOpen_Iio (a := (2 : ℝ)))
  have h2 := ((continuous_abs.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hcont).isOpen_inter_preimage
    isOpen_torusBendOpenDom (isOpen_Iio (a := (2 : ℝ)))
  convert h1.inter h2 using 1; ext z; simp [torusBendImmDom]; tauto

lemma torusBendAnnulus_subset_immDom :
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ torusBendImmDom := fun z hz => by
  refine ⟨torusBendAnnulus_subset_openDom hz, ?_⟩
  let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
  have ht_b : bendT0 ≤ bendParamT ‖u‖ ∧ bendParamT ‖u‖ ≤ bendT1 := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; constructor <;> nlinarith [hz.1, hz.2.1]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_expand]; nlinarith [hz.2.2, norm_nonneg v]
  have hb := bendCoords3D_bounds ht_b.1 ht_b.2 hv_sq
  have hsq := hb.2.2.2.1
  constructor
  · rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (bendCoords3D (bendParamT ‖u‖, v 0, v 1)).2.2]
  · rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (bendCoords3D (bendParamT ‖u‖, v 0, v 1)).2.1]

/-- Strict `φ`-separation: for `1/2 ≤ ‖u‖ < 1`, `torusBendNeck4D sgn z` lies in the open arc
`sgn * φ ∈ (bendPhi0, π - 3/64]` (so strictly disjoint from `torusPolar4D '' {1/2 ≤ ‖y‖ ≤ 3/2}`
AND strictly disjoint from the opposite-sign bend neck!). -/
lemma torusBendNeck4D_phi_strict {sgn : ℝ} (_hsgn : sgn = 1 ∨ sgn = -1)
    {z : Euc4} (h1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (h2 : ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ∃ φ : ℝ, bendPhi0 < φ ∧ φ ≤ Real.pi - 3 / 64 ∧
      torusThickInvPhi (torusBendNeck4D sgn z) = rotAngle2D (sgn * φ) torusBaseE0 := by
  let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  have ht_gt : bendT0 < bendParamT ‖u‖ := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; nlinarith
  have ht_hi : bendParamT ‖u‖ ≤ bendT1 := by
    unfold bendParamT; have := bendT0_lt; have := bendT1_bounds.1; nlinarith
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg v]
  have hb := bendCoords3D_bounds ht_gt.le ht_hi hv_sq
  set c := bendCoords3D (bendParamT ‖u‖, v 0, v 1)
  have hθ : ‖(‖u‖⁻¹) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ : ‖rotAngle2D (sgn * c.1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hnv : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; exact hb.2.2.2.1
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c.2.1, c.2.2] : Euc2)]
  exact ⟨c.1, hb.2.2.1 ht_gt, hb.2.1, by
    unfold torusBendNeck4D; dsimp only [u, v, c]
    exact (torusThickInv_leftInverse hθ hφ hnv).2.1⟩

end TorusBendNeck4D

end Poincare4DModern.Core

