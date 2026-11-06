import TypeIIHatchMeridian

/-!
# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: the unary first step has two source disk components

`unaryHatchComponent_holds : originalUnaryHatchComponentTarget`, consuming `successor_holds` of the SAME task.

* With one port, `childPhase = 1` (every factor of the product is the `j = k` factor), `childA = 0` and
  `childC = 7/32`. So the successor guard at `(−u_h, U_h z)` says `(θ₀, C_m ((32/7) U_h z)) ∈ tubeChart '' stageT`.
* `slice_generic` at the actual angle `θ₀` gives exactly the two meridian disks `tubeChart '' ({σ} × B₂)`,
  `σ ∈ {σI, σIII}`. Solving for `z` gives the literal maps `G σ`.
* `G σ` is continuous, and injective by `tubeChart.injOn` with the common first coordinate `θ₀`. It is a closed
  embedding of the compact connected `B₂`.
* The two images are disjoint because `σIII − σI = (3π − θ₀)/2 ∈ (0, 2π)`.
* Each image is the connected component in the piece of each of its points. The piece is the disjoint union of the
  two closed connected images.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIHatchMeridian

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (innerPhaseExtension)
open Poincare4D.ActualDepthDesign (stdPattern)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (hatch)
open Poincare4D.ActualTypeIIDescendantTrace (Desc descPiece)

theorem continuous_conjIf (b : Bool) : Continuous (conjIf b) := by
  cases b
  · exact continuous_id
  · exact Complex.continuous_conj

theorem continuous_hatchMap (h : Bool) : Continuous (hatchMap h) := by
  cases h
  · exact (continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
      (continuous_const.mul Complex.continuous_im)
  · exact ((continuous_const.sub continuous_const).sub (continuous_const.mul Complex.continuous_re)).prodMk
      (continuous_const.mul Complex.continuous_im).neg

theorem continuous_diskUinv (s : Bool) (u : Real.Angle) : Continuous (diskUinv s u) :=
  continuous_const.mul (continuous_conjIf s)

theorem norm_diskUinv (s : Bool) (u : Real.Angle) (Z : ℂ) : ‖diskUinv s u Z‖ = ‖Z‖ := by
  unfold diskUinv
  rw [norm_mul, norm_angleH_sq, one_mul, norm_conjIf]

/-- With a single port the phase is trivial. -/
theorem childPhase_unary {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (hk : ∀ j : Fin n, j = k) (z : ℂ) :
    childPhase sign k z = 1 := by
  have h1 : innerPhaseExtension sign k = 1 := by
    unfold innerPhaseExtension
    exact Finset.prod_eq_one fun j _ => by simp [hk j]
  unfold childPhase
  rw [h1, ContinuousMap.one_apply]

/-- The guard is membership in the tube image of `stageT`. -/
theorem guard_iff (y : Real.Angle × ℂ) :
    (y ∈ tubeChart.target ∧ ‖(tubeChart.symm y).2‖ ≤ 2) ↔ y ∈ tubeChart '' stageT := by
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨tubeChart.symm y, ⟨mem_univ _, mem_closedBall_zero_iff.2 hx⟩, tubeChart.right_inv hy⟩
  · rintro ⟨x, hx, rfl⟩
    have hx2 := mem_closedBall_zero_iff.1 hx.2
    have hsrc : x ∈ tubeChart.source := mem_tubeChart_source (by unfold wtR; linarith)
    exact ⟨tubeChart.map_source hsrc, by rw [tubeChart.left_inv hsrc]; exact hx2⟩

theorem angle_θ₀ (h : Bool) :
    (-hatchAngle h : Real.Angle) =
      (((if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16 : ℝ)) : Real.Angle) := by
  cases h
  · simp only [hatchAngle, Bool.false_eq_true, ↓reduceIte, ← Real.Angle.coe_neg]
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub, cA_eq]
    exact ⟨-1, by push_cast; ring⟩
  · simp only [hatchAngle, ↓reduceIte, ← Real.Angle.coe_neg]
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub, cB_eq]
    exact ⟨-2, by push_cast; ring⟩

theorem θ₀_bounds (h : Bool) :
    15 / 128 + 33 / 4096 < (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16 : ℝ) ∧
      (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16 : ℝ) < 2 * Real.pi - 15 / 128 - 33 / 4096 ∧
      (if h then 3 * Real.pi / 2 + 3 / 16 else Real.pi / 2 + 3 / 16 : ℝ) < 3 * Real.pi := by
  have h1 := Real.two_le_pi
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The actual unary first step: two compact connected source disk components of ONE label** (frozen
`originalUnaryHatchComponentTarget`). -/
theorem unaryHatchComponent_holds : originalUnaryHatchComponentTarget := by
  intro T D w L h v₀ hk1 a k m θ₀ σI σIII G K
  have : CompactSpace (closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  have : Nonempty (closedBall (0 : ℂ) 2) := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 2) :=
    isConnected_iff_connectedSpace.mp ((convex_closedBall (0 : ℂ) 2).isConnected ⟨0, mem_closedBall_self (by norm_num)⟩)
  set s := parentSign T D w with hs
  set u := hatchAngle h with hu
  have ha : a = w := v₀.property
  have hn : T.kinkCount (D + 1) a = 1 := by rw [ha]; exact hk1
  have hk1' : k.val < 1 := k.isLt.trans_eq hn
  have hkall : ∀ j : Fin (T.kinkCount (D + 1) a), j = k := fun j =>
    Fin.ext (by have hj : j.val < 1 := j.isLt.trans_eq hn; omega)
  have hk0 : (k.val : ℝ) = 0 := by
    have : k.val = 0 := by omega
    rw [this]; norm_num
  have hA : childA k = 0 := by rw [childA_eq, hk0]; simp
  have hC : childC (n := T.kinkCount (D + 1) a) = 7 / 32 := by rw [childC_eq, hn]; norm_num
  obtain ⟨hθlo, hθhi, hθ3⟩ := θ₀_bounds h
  have hθ : (-u : Real.Angle) = (θ₀ : Real.Angle) := angle_θ₀ h
  have hslice := slice_generic hθlo hθhi
  -- every point of either meridian disk lies over the angle `θ₀`
  have hfst : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → ∀ z : closedBall (0 : ℂ) 2,
      tubeChart ((σ : Real.Angle), (z : ℂ)) ∈ tubeChart '' stageT ∧
        (tubeChart ((σ : Real.Angle), (z : ℂ))).1 = (θ₀ : Real.Angle) := by
    intro σ hσ z
    have hmem : tubeChart ((σ : Real.Angle), (z : ℂ)) ∈
        tubeChart '' ({((σI : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
          tubeChart '' ({((σIII : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) := by
      rcases hσ with rfl | rfl
      · exact Or.inl ⟨_, ⟨mem_singleton _, z.2⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨mem_singleton _, z.2⟩, rfl⟩
    rw [← hslice] at hmem
    exact hmem
  -- the successor guard, specialized to one port
  have hiff : ∀ z : closedBall (0 : ℂ) 2,
      hatchMap h z ∈ K ↔ ((θ₀ : Real.Angle), conjIf m ((32 / 7 : ℝ) • diskU s u z)) ∈ tubeChart '' stageT := by
    intro z
    rw [(successor_holds T D w L h v₀ z).2, guard_iff]
    have hy : ((angleH.symm ((childPhase (T.sign (D + 1) a) k
          ((childC (n := T.kinkCount (D + 1) a))⁻¹ • (diskU s u z - childA k)))⁻¹ * angleH (-u)),
        conjIf (T.sign (D + 1) a k ^^ true)
          ((childC (n := T.kinkCount (D + 1) a))⁻¹ • (diskU s u z - childA k))) : Real.Angle × ℂ) =
        ((θ₀ : Real.Angle), conjIf m ((32 / 7 : ℝ) • diskU s u z)) := by
      rw [childPhase_unary _ k hkall, inv_one, one_mul, Homeomorph.symm_apply_apply, hθ, hA, sub_zero, hC,
        show ((7 / 32 : ℝ))⁻¹ = 32 / 7 by norm_num]
    rw [← hy]
  have hsmul : ∀ X : ℂ, (7 / 32 : ℝ) • ((32 / 7 : ℝ) • X) = X := fun X => by
    rw [smul_smul]; norm_num
  have hsmul' : ∀ X : ℂ, (32 / 7 : ℝ) • ((7 / 32 : ℝ) • X) = X := fun X => by
    rw [smul_smul]; norm_num
  -- the literal source point of a meridian point
  have hG : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → ∀ z : closedBall (0 : ℂ) 2,
      ‖diskUinv s u ((7 / 32 : ℝ) • conjIf m (tubeChart ((σ : Real.Angle), (z : ℂ))).2)‖ ≤ 2 := by
    intro σ _ z
    rw [norm_diskUinv, norm_smul, norm_conjIf, Real.norm_of_nonneg (by norm_num)]
    have := norm_tubeChart_le (u := (σ : Real.Angle)) (mem_closedBall_zero_iff.1 z.2)
    linarith
  have hKeq : K = range (G σI) ∪ range (G σIII) := by
    ext p
    constructor
    · intro hp
      have hph : p ∈ hatch h := hp.1
      rw [hatch_eq_image] at hph
      obtain ⟨z₀, hz₀, rfl⟩ := hph
      have hin := (hiff ⟨z₀, hz₀⟩).1 hp
      have hsl : ((θ₀ : Real.Angle), conjIf m ((32 / 7 : ℝ) • diskU s u z₀)) ∈
          tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} := ⟨hin, rfl⟩
      rw [hslice] at hsl
      have hsolve : ∀ (σ : ℝ) (z' : ℂ) (hz' : z' ∈ closedBall (0 : ℂ) 2),
          tubeChart ((σ : Real.Angle), z') = ((θ₀ : Real.Angle), conjIf m ((32 / 7 : ℝ) • diskU s u z₀)) →
          hatchMap h z₀ = G σ ⟨z', hz'⟩ := by
        intro σ z' hz' he
        have h2 := congrArg Prod.snd he
        simp only at h2
        show hatchMap h z₀ = hatchMap h (diskUinv s u ((7 / 32 : ℝ) • conjIf m (tubeChart ((σ : Real.Angle), z')).2))
        rw [h2, conjIf_conjIf, hsmul, diskUinv_diskU]
      rcases hsl with ⟨⟨σ', z'⟩, ⟨hσ', hz'⟩, he⟩ | ⟨⟨σ', z'⟩, ⟨hσ', hz'⟩, he⟩
      · have e : σ' = ((σI : ℝ) : Real.Angle) := hσ'
        subst e
        exact Or.inl ⟨⟨z', hz'⟩, (hsolve σI z' hz' he).symm⟩
      · have e : σ' = ((σIII : ℝ) : Real.Angle) := hσ'
        subst e
        exact Or.inr ⟨⟨z', hz'⟩, (hsolve σIII z' hz' he).symm⟩
    · have hback : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → ∀ z : closedBall (0 : ℂ) 2, G σ z ∈ K := by
        intro σ hσ z
        have hz2 := hG σ hσ z
        have hk := (hiff ⟨_, mem_closedBall_zero_iff.2 hz2⟩).2
        apply hk
        obtain ⟨hmem, h1⟩ := hfst σ hσ z
        have : ((θ₀ : Real.Angle), conjIf m ((32 / 7 : ℝ) • diskU s u
            (diskUinv s u ((7 / 32 : ℝ) • conjIf m (tubeChart ((σ : Real.Angle), (z : ℂ))).2)))) =
            tubeChart ((σ : Real.Angle), (z : ℂ)) := by
          rw [diskU_diskUinv, hsmul', conjIf_conjIf]
          exact Prod.ext h1.symm rfl
        rw [this]
        exact hmem
      rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact hback σI (Or.inl rfl) z
      · exact hback σIII (Or.inr rfl) z
  -- continuity and injectivity
  have hcont : ∀ σ : ℝ, Continuous (G σ) := by
    intro σ
    have htc : Continuous fun z : closedBall (0 : ℂ) 2 => tubeChart ((σ : Real.Angle), (z : ℂ)) :=
      tubeChart.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun z => mem_tubeChart_source (by
          have := mem_closedBall_zero_iff.1 z.2; unfold wtR; change ‖(z : ℂ)‖ < 3; linarith))
    exact (continuous_hatchMap h).comp ((continuous_diskUinv s u).comp
      (((continuous_conjIf m).comp (continuous_snd.comp htc)).const_smul (7 / 32 : ℝ)))
  have hsnd : ∀ (σ σ' : ℝ) (z z' : closedBall (0 : ℂ) 2), G σ z = G σ' z' →
      (tubeChart ((σ : Real.Angle), (z : ℂ))).2 = (tubeChart ((σ' : Real.Angle), (z' : ℂ))).2 := by
    intro σ σ' z z' he
    have e1 := hatchMap_injective h he
    have e2 := congrArg (diskU s u) e1
    rw [diskU_diskUinv, diskU_diskUinv] at e2
    have e3 := congrArg (fun X : ℂ => (32 / 7 : ℝ) • X) e2
    simp only [hsmul'] at e3
    exact conjIf_injective m e3
  have hsrc : ∀ (σ : ℝ) (z : closedBall (0 : ℂ) 2), ((σ : Real.Angle), (z : ℂ)) ∈ tubeChart.source := fun σ z =>
    mem_tubeChart_source (by have := mem_closedBall_zero_iff.1 z.2; unfold wtR; change ‖(z : ℂ)‖ < 3; linarith)
  have hsame : ∀ (σ σ' : ℝ), (σ = σI ∨ σ = σIII) → (σ' = σI ∨ σ' = σIII) →
      ∀ z z' : closedBall (0 : ℂ) 2, G σ z = G σ' z' → ((σ : Real.Angle), (z : ℂ)) = ((σ' : Real.Angle), (z' : ℂ)) := by
    intro σ σ' hσ hσ' z z' he
    apply tubeChart.injOn (hsrc σ z) (hsrc σ' z')
    exact Prod.ext ((hfst σ hσ z).2.trans (hfst σ' hσ' z').2.symm) (hsnd σ σ' z z' he)
  have hinj : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → Function.Injective (G σ) := fun σ hσ z z' he =>
    Subtype.ext (congrArg Prod.snd (hsame σ σ hσ hσ z z' he))
  have hemb : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → IsClosedEmbedding (G σ) := fun σ hσ =>
    (hcont σ).isClosedEmbedding (hinj σ hσ)
  have hdisj : Disjoint (range (G σI)) (range (G σIII)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', he⟩
    have hang := congrArg Prod.fst (hsame σI σIII (Or.inl rfl) (Or.inr rfl) z z' he.symm)
    simp only at hang
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hπ := Real.pi_pos
    have hd : σI - σIII = -((3 * Real.pi - θ₀) / 2) := by
      show (θ₀ + 3 * Real.pi - 3 / 4) / 4 - (9 * Real.pi - 3 / 4 - θ₀) / 4 = _
      ring
    rw [hd] at hj
    have hθpos : -Real.pi < θ₀ := by
      have : 0 < θ₀ := by linarith
      linarith
    have hj1 : (j : ℝ) < 0 := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith
    have hj2 : -1 < (j : ℝ) := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith
    have hj3 : j < 0 := by exact_mod_cast hj1
    have hj4 : -1 < j := by exact_mod_cast hj2
    omega
  have hclosed : ∀ σ : ℝ, IsClosed (range (G σ)) := fun σ => (isCompact_range (hcont σ)).isClosed
  have hcomp : ∀ σ : ℝ, (σ = σI ∨ σ = σIII) → ∀ σ' : ℝ, (σ' = σI ∨ σ' = σIII) →
      Disjoint (range (G σ)) (range (G σ')) → K = range (G σ) ∪ range (G σ') →
      ∀ p ∈ range (G σ), connectedComponentIn K p = range (G σ) := by
    intro σ _ σ' _ hd hK p hp
    have hpK : p ∈ K := hK ▸ Or.inl hp
    apply Subset.antisymm
    · have hpre := isPreconnected_connectedComponentIn (F := K) (x := p)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (range (G σ)) (range (G σ')) (hclosed σ)
          (hclosed σ') (hK ▸ connectedComponentIn_subset K p)
          (by rw [Set.disjoint_iff_inter_eq_empty.1 hd, inter_empty]) with h1 | h1
      · exact h1
      · exact absurd (h1 (mem_connectedComponentIn hpK)) (Set.disjoint_left.1 hd hp)
    · exact (isConnected_range (hcont σ)).isPreconnected.subset_connectedComponentIn hp
        (hK ▸ subset_union_left)
  have hKeq' : K = range (G σIII) ∪ range (G σI) := by rw [hKeq, union_comm]
  exact ⟨hθ, hθlo, hθhi, hKeq, range_nonempty _, range_nonempty _, isCompact_range (hcont σI),
    isCompact_range (hcont σIII), isConnected_range (hcont σI), isConnected_range (hcont σIII), hdisj,
    hemb σI (Or.inl rfl), hemb σIII (Or.inr rfl),
    hcomp σI (Or.inl rfl) σIII (Or.inr rfl) hdisj hKeq,
    hcomp σIII (Or.inr rfl) σI (Or.inl rfl) hdisj.symm hKeq'⟩

end Poincare4D.ActualTypeIIHatchMeridian
