import TypeIIRamifiedPhase
import TypeIIHatchComponent

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: the two complete source components of the SAME first piece

`ramifiedComponent_holds : originalRamifiedHatchComponentTarget`.

* **The guard.** By the SAME `successor_holds` / `guard_iff`, a hatch point `q_h z` lies in the piece iff
  `y(z) = (α_h − φ_k (v), C_m v) ∈ tubeChart '' stageT`, with `v = c_n⁻¹ (U_h z − A_k)`. The first coordinate uses
  the VARIABLE phase `angleH φ_k = childPhase`.
* **The angle range.** A guard point has `‖v‖ ≤ 17/64` (`norm_tubeChart_le_seventeen_sixtyfourths`), so
  `|φ_k (v)| ≤ Budget_k < 1`. The angle `α = α_h − φ_k (v)` then lies in `slice_generic`'s range and above the `WI`
  threshold.
* **Arcs I and III at `α`.** These are the straight pieces `(α, ±lq + wtr · frameMap … ζ)` (`tubeChart_arcI` /
  `III`, `WI_of_ge`). Their union over `ζ ∈ B₂` is exactly the two disks `±lq + wtr B₂`.
* **Solving.** Solving `z = U_h⁻¹ (A_k + c_n v)` gives the literal maps `G_b`. The converse reconstructs the guard by
  `frameInv`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr wtr_pos lq norm_lq AI AIII frameMap frameInv
  norm_frameMap norm_frameInv frameMap_frameInv WI WIII WI_of_ge ΘI ΘIII sW1 sW2 sW3 sW4 arcMap tubeChart_arcI
  tubeChart_arcIII slice_generic norm_tubeChart_le_seventeen_sixtyfourths)
open Poincare4D.ActualDesignOpenCharts (angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (hatch)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskU diskUinv hatchParam
  conjIf_conjIf norm_conjIf conjIf_injective conjIf_smul diskUinv_diskU diskU_diskUinv norm_diskU norm_diskUinv
  hatchMap_injective hatch_eq_image continuous_conjIf continuous_hatchMap continuous_diskUinv)

theorem pi_gt_three'' : 3 < Real.pi := by
  have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

/-- The arc parameters of the angle `α`. -/
def sigmaOf (b : Bool) (α : ℝ) : ℝ := if b then (9 * Real.pi - 3 / 4 - α) / 4 else (α + 3 * Real.pi - 3 / 4) / 4

/-- The straight arcs I (`false`) and III (`true`) at an angle `α` in the safe range. -/
theorem arc_at (b : Bool) {α : ℝ} (h1 : 3 / 8 + 1 / 128 ≤ α) (h2 : α < 2 * Real.pi) (ζ : ℂ) :
    tubeChart (((sigmaOf b α : ℝ) : Real.Angle), ζ) =
      ((α : Real.Angle), (if b then -lq else lq) +
        (wtr : ℂ) * frameMap (if b then AIII α else AI α) b ζ) := by
  have hπ := pi_gt_three''
  have hW : WI α = lq := WI_of_ge h1
  cases b
  · have e : ΘI ((α + 3 * Real.pi - 3 / 4) / 4) = α := by unfold ΘI; ring
    simp only [sigmaOf, Bool.false_eq_true, ↓reduceIte]
    rw [tubeChart_arcI (by unfold sW4; linarith) (by unfold sW1; linarith), arcMap, e, hW]
  · have e : ΘIII ((9 * Real.pi - 3 / 4 - α) / 4) = α := by unfold ΘIII; ring
    simp only [sigmaOf, ↓reduceIte]
    rw [tubeChart_arcIII (by unfold sW2; linarith) (by unfold sW3; linarith), arcMap, e]
    show ((α : Real.Angle), WIII α + _) = _
    rw [WIII, hW]

theorem alpha_range (h : Bool) {φ : ℝ} (hφ : |φ| < 1) :
    3 / 8 + 1 / 128 ≤ hatchAlpha h - φ ∧
      15 / 128 + 33 / 4096 < hatchAlpha h - φ ∧ hatchAlpha h - φ < 2 * Real.pi - 15 / 128 - 33 / 4096 := by
  have hπ := pi_gt_three''
  have := abs_lt.1 hφ
  cases h <;> simp only [hatchAlpha, Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem norm_W (b : Bool) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 2) : ‖(if b then -lq else lq) + (wtr : ℂ) * ξ‖ ≤ 33 / 128 := by
  have h1 : ‖(if b then -lq else lq)‖ = 1 / 4 := by cases b <;> simp [norm_lq]
  have h2 : ‖(wtr : ℂ) * ξ‖ ≤ 1 / 128 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg wtr_pos.le]
    unfold wtr; nlinarith
  calc _ ≤ ‖(if b then -lq else lq)‖ + ‖(wtr : ℂ) * ξ‖ := norm_add_le _ _
    _ ≤ 33 / 128 := by rw [h1]; linarith

theorem norm_source {n : ℕ} (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 33 / 128) :
    ‖childA k + childC (n := n) • v‖ ≤ 2 := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Poincare4D.ActualTypeIIHatchMeridian.childA_eq, Poincare4D.ActualTypeIIHatchMeridian.childC_eq]
  calc _ ≤ ‖((2 * (k.val : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)‖ + ‖(7 / (16 * ((n : ℝ) + 1)) : ℝ) • v‖ := norm_add_le _ _
    _ = 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 7 / (16 * ((n : ℝ) + 1)) * ‖v‖ := by
        rw [Complex.norm_real, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ 2 := by
        have e : 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 7 / (16 * ((n : ℝ) + 1)) * ‖v‖ =
            (2 * (k.val : ℝ) + 7 / 16 * ‖v‖) / ((n : ℝ) + 1) := by field_simp
        rw [e, div_le_iff₀ hn]
        nlinarith [norm_nonneg v]

/-- The guard angle, with the full variable phase. -/
theorem guard_angle (h : Bool) {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    angleH.symm ((childPhase sign k v)⁻¹ * angleH (-hatchAngle h)) =
      ((hatchAlpha h - phaseLift sign k v : ℝ) : Real.Angle) := by
  rw [Poincare4D.ActualTypeIIHatchMeridian.angle_θ₀, ← angleH_phaseLift sign k hv]
  apply angleH.injective
  rw [Homeomorph.apply_symm_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Poincare4D.ActualDesignOpenCharts.angleH_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Real.Angle.coe_sub, sub_eq_neg_add, Real.Angle.toCircle_add, Real.Angle.toCircle_neg]
  rfl

theorem budget_lt_one {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (v₀ : Desc T D w 0)
    (hB : phaseBudget (T.children (D + 1) v₀.val).2 < 1 ∨ T.kinkCount (D + 1) w ≤ 9) :
    phaseBudget (T.children (D + 1) v₀.val).2 < 1 := by
  rcases hB with hB | hB
  · exact hB
  · have ha : (T.children (D + 1) v₀.val).1 = w := v₀.property
    have hn : T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1 ≤ 9 := by rw [ha]; exact hB
    exact (budget_small _ hn).2

/-- The source point of a component point. -/
theorem source_of_W (s h : Bool) (A : ℂ) (c : ℝ) (hc0 : c ≠ 0) (z : ℂ) (v : ℂ)
    (he : c⁻¹ • (diskU s (hatchAngle h) z - A) = v) : z = diskUinv s (hatchAngle h) (A + c • v) := by
  rw [← he, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_sub_cancel, diskUinv_diskU]

theorem back_of_W (s h : Bool) (A : ℂ) (c : ℝ) (hc0 : c ≠ 0) (v : ℂ) :
    c⁻¹ • (diskU s (hatchAngle h) (diskUinv s (hatchAngle h) (A + c • v)) - A) = v := by
  rw [diskU_diskUinv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The guard angle for an abstract lifted phase. -/
theorem guard_angle' (h : Bool) (Φ : ℂ → Circle) (φ : ℂ → ℝ) {v : ℂ}
    (hlift : angleH ((φ v : ℝ) : Real.Angle) = Φ v) :
    angleH.symm ((Φ v)⁻¹ * angleH (-hatchAngle h)) = ((hatchAlpha h - φ v : ℝ) : Real.Angle) := by
  rw [Poincare4D.ActualTypeIIHatchMeridian.angle_θ₀, ← hlift]
  apply angleH.injective
  rw [Homeomorph.apply_symm_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Poincare4D.ActualDesignOpenCharts.angleH_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Real.Angle.coe_sub, sub_eq_neg_add, Real.Angle.toCircle_add, Real.Angle.toCircle_neg]
  rfl

/-- **The pointwise reconstruction** of a component point: its source point, its meridian point and its guard. -/
theorem point_generic (h s m : Bool) (A : ℂ) (c : ℝ) (hc0 : c ≠ 0) (Φ : ℂ → Circle) (φ : ℂ → ℝ)
    (hsrc : ∀ v : ℂ, ‖v‖ ≤ 33 / 128 → ‖A + c • v‖ ≤ 2)
    (hlift : ∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((φ v : ℝ) : Real.Angle) = Φ v)
    (hbud : ∀ v : ℂ, ‖v‖ ≤ 17 / 64 → |φ v| < 1) (b : Bool) (ξ : ℂ) (hξ : ‖ξ‖ ≤ 2) :
    let v := conjIf m ((if b then -lq else lq) + (wtr : ℂ) * ξ)
    let z := diskUinv s (hatchAngle h) (A + c • v)
    let α : ℝ := hatchAlpha h - φ v
    let ζ : ℂ := if b then frameInv (AIII α) true ξ else frameInv (AI α) false ξ
    ‖v‖ ≤ 33 / 128 ∧ ‖z‖ ≤ 2 ∧ ‖ζ‖ ≤ 2 ∧
    tubeChart (((sigmaOf b α : ℝ) : Real.Angle), ζ) = ((α : Real.Angle), conjIf m v) ∧
    ((angleH.symm ((Φ (c⁻¹ • (diskU s (hatchAngle h) z - A)))⁻¹ * angleH (-hatchAngle h)),
      conjIf m (c⁻¹ • (diskU s (hatchAngle h) z - A))) : Real.Angle × ℂ) =
      tubeChart (((sigmaOf b α : ℝ) : Real.Angle), ζ) := by
  intro v z α ζ
  have hvW : ‖v‖ ≤ 33 / 128 := by rw [norm_conjIf]; exact norm_W b hξ
  have hz2 : ‖z‖ ≤ 2 := by rw [norm_diskUinv]; exact hsrc v hvW
  have hζ : ‖ζ‖ ≤ 2 := by cases b <;> simp only [ζ, Bool.false_eq_true, ↓reduceIte, norm_frameInv] <;> exact hξ
  have hφ : |φ v| < 1 := hbud v (by linarith)
  obtain ⟨hα1, hα2, hα3⟩ := alpha_range h hφ
  have hπ := pi_gt_three''
  have harc : tubeChart (((sigmaOf b α : ℝ) : Real.Angle), ζ) = ((α : Real.Angle), conjIf m v) := by
    rw [arc_at b hα1 (by linarith), conjIf_conjIf]
    cases b <;> simp only [ζ, α, Bool.false_eq_true, ↓reduceIte, frameMap_frameInv]
  refine ⟨hvW, hz2, hζ, harc, ?_⟩
  rw [harc, back_of_W s h A c hc0 v, guard_angle' h Φ φ (hlift v (by linarith))]

/-- **The two complete components**, for abstract data satisfying the actual guard. -/
theorem components_generic (h s m : Bool) (A : ℂ) (c : ℝ) (hc0 : c ≠ 0) (Φ : ℂ → Circle) (φ : ℂ → ℝ)
    (hsrc : ∀ v : ℂ, ‖v‖ ≤ 33 / 128 → ‖A + c • v‖ ≤ 2)
    (hlift : ∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((φ v : ℝ) : Real.Angle) = Φ v)
    (hbud : ∀ v : ℂ, ‖v‖ ≤ 17 / 64 → |φ v| < 1) (K : Set (ℝ × ℝ)) (hKsub : K ⊆ hatch h)
    (hK : ∀ z : closedBall (0 : ℂ) 2, hatchMap h z ∈ K ↔
      ((angleH.symm ((Φ (c⁻¹ • (diskU s (hatchAngle h) z - A)))⁻¹ * angleH (-hatchAngle h)),
        conjIf m (c⁻¹ • (diskU s (hatchAngle h) z - A))) : Real.Angle × ℂ) ∈ tubeChart '' stageT) :
    let G := fun (b : Bool) (ξ : closedBall (0 : ℂ) 2) =>
      hatchMap h (diskUinv s (hatchAngle h) (A + c • conjIf m ((if b then -lq else lq) + (wtr : ℂ) * ξ)))
    K = range (G false) ∪ range (G true) ∧
    (range (G false)).Nonempty ∧ (range (G true)).Nonempty ∧
    IsCompact (range (G false)) ∧ IsCompact (range (G true)) ∧
    IsConnected (range (G false)) ∧ IsConnected (range (G true)) ∧
    Disjoint (range (G false)) (range (G true)) ∧
    IsClosedEmbedding (G false) ∧ IsClosedEmbedding (G true) ∧
    (∀ p ∈ range (G false), connectedComponentIn K p = range (G false)) ∧
    (∀ p ∈ range (G true), connectedComponentIn K p = range (G true)) := by
  intro G
  have : CompactSpace (closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  have : Nonempty (closedBall (0 : ℂ) 2) := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 2) :=
    isConnected_iff_connectedSpace.mp ((convex_closedBall (0 : ℂ) 2).isConnected ⟨0, mem_closedBall_self (by norm_num)⟩)
  have hWinj : ∀ (b : Bool) (ξ ξ' : ℂ), (if b then -lq else lq) + (wtr : ℂ) * ξ =
      (if b then -lq else lq) + (wtr : ℂ) * ξ' → ξ = ξ' := fun b ξ ξ' he =>
    mul_left_cancel₀ (by exact_mod_cast wtr_pos.ne') (add_left_cancel he)
  have hKeq : K = range (G false) ∪ range (G true) := by
    ext p
    constructor
    · intro hp
      have hph : p ∈ hatch h := hKsub hp
      rw [hatch_eq_image] at hph
      obtain ⟨z₀, hz₀, rfl⟩ := hph
      obtain ⟨x, hx, hxy⟩ := (hK ⟨z₀, hz₀⟩).1 hp
      have hnorm : ‖c⁻¹ • (diskU s (hatchAngle h) z₀ - A)‖ ≤ 17 / 64 := by
        have h2 := congrArg Prod.snd hxy
        simp only at h2
        rw [← norm_conjIf m, ← h2]
        obtain ⟨x1, x2⟩ := x
        exact norm_tubeChart_le_seventeen_sixtyfourths (mem_closedBall_zero_iff.1 hx.2)
      have hφ := hbud _ hnorm
      obtain ⟨hα1, hα2, hα3⟩ := alpha_range h hφ
      have hang : (tubeChart x).1 = ((hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)) : ℝ) : Real.Angle) := by
        rw [hxy]
        exact guard_angle' h Φ φ (hlift _ (by linarith))
      have hsl := (show tubeChart x ∈ tubeChart '' stageT ∩
          {y | y.1 = ((hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)) : ℝ) : Real.Angle)} from
        ⟨⟨x, hx, rfl⟩, hang⟩)
      rw [slice_generic hα2 hα3] at hsl
      have hπ := pi_gt_three''
      have hα4 : hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)) < 2 * Real.pi := by linarith
      have hsrcpt := source_of_W s h A c hc0 z₀ _ rfl
      rcases hsl with ⟨⟨σ', ζ⟩, ⟨hσ', hζ⟩, he⟩ | ⟨⟨σ', ζ⟩, ⟨hσ', hζ⟩, he⟩
      · have e : σ' = ((sigmaOf false (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A))) : ℝ) :
            Real.Angle) := hσ'
        subst e
        rw [arc_at false hα1 hα4, hxy] at he
        have h2 := congrArg Prod.snd he
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        refine Or.inl ⟨⟨frameMap (AI (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)))) false ζ, by
          rw [mem_closedBall_zero_iff, norm_frameMap]; exact mem_closedBall_zero_iff.1 hζ⟩, ?_⟩
        show hatchMap h (diskUinv s (hatchAngle h) (A + c • conjIf m (lq + (wtr : ℂ) *
          frameMap (AI (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)))) false ζ))) = _
        rw [h2, conjIf_conjIf, ← hsrcpt]
      · have e : σ' = ((sigmaOf true (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A))) : ℝ) :
            Real.Angle) := hσ'
        subst e
        rw [arc_at true hα1 hα4, hxy] at he
        have h2 := congrArg Prod.snd he
        simp only [↓reduceIte] at h2
        refine Or.inr ⟨⟨frameMap (AIII (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)))) true ζ, by
          rw [mem_closedBall_zero_iff, norm_frameMap]; exact mem_closedBall_zero_iff.1 hζ⟩, ?_⟩
        show hatchMap h (diskUinv s (hatchAngle h) (A + c • conjIf m (-lq + (wtr : ℂ) *
          frameMap (AIII (hatchAlpha h - φ (c⁻¹ • (diskU s (hatchAngle h) z₀ - A)))) true ζ))) = _
        rw [h2, conjIf_conjIf, ← hsrcpt]
    · have hmem : ∀ (b : Bool) (ξ : closedBall (0 : ℂ) 2), G b ξ ∈ K := by
        intro b ξ
        obtain ⟨-, hz2, hζ, -, hy⟩ := point_generic h s m A c hc0 Φ φ hsrc hlift hbud b ξ
          (mem_closedBall_zero_iff.1 ξ.2)
        refine (hK ⟨_, mem_closedBall_zero_iff.2 hz2⟩).2 ?_
        rw [hy]
        exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ⟩, rfl⟩
      rintro (⟨ξ, rfl⟩ | ⟨ξ, rfl⟩)
      · exact hmem false ξ
      · exact hmem true ξ
  have hcont : ∀ b : Bool, Continuous (G b) := fun b =>
    (continuous_hatchMap h).comp ((continuous_diskUinv s (hatchAngle h)).comp (continuous_const.add
      (((continuous_conjIf m).comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).const_smul c)))
  have hcore : ∀ (b b' : Bool) (ξ ξ' : closedBall (0 : ℂ) 2), G b ξ = G b' ξ' →
      (if b then -lq else lq) + (wtr : ℂ) * ξ = (if b' then -lq else lq) + (wtr : ℂ) * ξ' := by
    intro b b' ξ ξ' he
    have e1 := hatchMap_injective h he
    have e2 := congrArg (diskU s (hatchAngle h)) e1
    rw [diskU_diskUinv, diskU_diskUinv] at e2
    have e3 := add_left_cancel e2
    have e4 := congrArg (fun X : ℂ => c⁻¹ • X) e3
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at e4
    exact conjIf_injective m e4
  have hinj : ∀ b : Bool, Function.Injective (G b) := fun b ξ ξ' he =>
    Subtype.ext (hWinj b ξ ξ' (hcore b b ξ ξ' he))
  have hemb : ∀ b : Bool, IsClosedEmbedding (G b) := fun b => (hcont b).isClosedEmbedding (hinj b)
  have hdisj : Disjoint (range (G false)) (range (G true)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ξ, rfl⟩ ⟨ξ', he⟩
    have e := hcore true false ξ' ξ he
    simp only [↓reduceIte, Bool.false_eq_true] at e
    have h2 : (2 : ℂ) * lq = (wtr : ℂ) * ((ξ' : ℂ) - ξ) := by linear_combination -e
    have hn2 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_lq, Complex.norm_real, Real.norm_of_nonneg wtr_pos.le] at hn2
    have hb : ‖(ξ' : ℂ) - ξ‖ ≤ 4 := (_root_.norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.1 ξ.2, mem_closedBall_zero_iff.1 ξ'.2])
    norm_num at hn2
    unfold wtr at hn2
    nlinarith
  have hclosed : ∀ b : Bool, IsClosed (range (G b)) := fun b => (isCompact_range (hcont b)).isClosed
  have hcomp : ∀ b b' : Bool, Disjoint (range (G b)) (range (G b')) → K = range (G b) ∪ range (G b') →
      ∀ p ∈ range (G b), connectedComponentIn K p = range (G b) := by
    intro b b' hd hK' p hp
    have hpK : p ∈ K := hK' ▸ Or.inl hp
    apply Subset.antisymm
    · have hpre := isPreconnected_connectedComponentIn (F := K) (x := p)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (range (G b)) (range (G b')) (hclosed b)
          (hclosed b') (hK' ▸ connectedComponentIn_subset K p)
          (by rw [Set.disjoint_iff_inter_eq_empty.1 hd, inter_empty]) with h1 | h1
      · exact h1
      · exact absurd (h1 (mem_connectedComponentIn hpK)) (Set.disjoint_left.1 hd hp)
    · exact (isConnected_range (hcont b)).isPreconnected.subset_connectedComponentIn hp
        (hK' ▸ subset_union_left)
  have hKeq' : K = range (G true) ∪ range (G false) := by rw [hKeq, union_comm]
  exact ⟨hKeq, range_nonempty _, range_nonempty _, isCompact_range (hcont false), isCompact_range (hcont true),
    isConnected_range (hcont false), isConnected_range (hcont true), hdisj, hemb false, hemb true,
    hcomp false true hdisj hKeq, hcomp true false hdisj.symm hKeq'⟩

/-- **The SAME original first source piece is exactly two complete source components** (frozen
`originalRamifiedHatchComponentTarget`). -/
theorem ramifiedComponent_holds : originalRamifiedHatchComponentTarget := by
  intro T D w L h v₀ a k m G K hB0
  have hB := budget_lt_one v₀ hB0
  exact components_generic h (parentSign T D w) m (childA k) (childC (n := T.kinkCount (D + 1) a))
    Poincare4D.ActualDesignOpenCharts.childC_ne (childPhase (T.sign (D + 1) a) k) (phaseLift (T.sign (D + 1) a) k)
    (fun v hv => norm_source k hv) (fun v hv => angleH_phaseLift _ k hv)
    (fun v hv => (phaseLift_le _ k hv).trans_lt hB) K (fun p hp => hp.1)
    (fun z => by
      rw [(Poincare4D.ActualTypeIIHatchMeridian.successor_holds T D w L h v₀ z).2,
        Poincare4D.ActualTypeIIHatchMeridian.guard_iff])

end Poincare4D.ActualTypeIIRamifiedHatch
