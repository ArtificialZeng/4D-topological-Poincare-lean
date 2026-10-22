import LongitudeNullTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L4c, part 1: local nullity at a child kink

This is the local step of L4c. It is an intermediate lemma, not a frozen target.

**Statement (`child_lineLoop_null`).** Let `u` be a depth-2 vertex attached to the kink `j` of the
depth-1 vertex `v`, with kink sign `ε`. On the child's face-B torus at `j`, every torus line loop of
slope `±(-ε, 1)` is null in `T₃ − C₁₋₂`.

**Why.**
- **Torus algebra (`lineLoop_null_core`).** Suppose a free homotopy carries the `ε`-th z-rotation to
  the w-rotation and its basepoint track is null. Then, based, `Z^ε ≃ W`, by the square
  `Z^ε · λ ≃ λ · W`. Hence the `(-ε, 1)` line, which is `Z^{-ε} · W` by a straight-line homotopy in
  angle space, is null.
- **The homotopy.** It is the L4a transport family `transportFun`, now in the child block at time
  zero. Child-block points off the child core are in `T₃ − C₁₋₂` (`local_not_core`, `child_mem`).
- **The track.** It is the child generator longitude. Through the depth-one corrected seam it lies in
  the depth-2 block `u` (`seam_one`, `depthTwoLoop`). It is null there, because the joint pushoff
  shrinks it onto the depth-2 core disk (`depthTwoLoop_null`). Every depth-2 point lies in
  `T₃ − C₁₋₂` (`depth2_mem`): depth-0 and depth-2 blocks never meet, and a depth-1 core point never
  meets a depth-2 block.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)

section TorusAlgebra

variable {X : Type*} [TopologicalSpace X]

theorem continuous_phase_zpow (p : ℤ) : Continuous fun θ : loopCircle => phaseCoordinate θ ^ p :=
  (continuous_zpow p).comp phaseCoordinate.continuous

/-- The torus line loop `θ ↦ tor (α φ^p, β φ^q)` with `φ = phase θ`. -/
def lineLoop (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) : C(loopCircle, X) :=
  ⟨fun θ => tor (α * phaseCoordinate θ ^ p, β * phaseCoordinate θ ^ q),
    tor.continuous.comp ((continuous_const.mul (continuous_phase_zpow p)).prodMk
      (continuous_const.mul (continuous_phase_zpow q)))⟩

/-- The torus in angle coordinates. -/
def angleTor (tor : C(Circle × Circle, X)) (α β : Circle) : C(ℝ × ℝ, X) :=
  ⟨fun a => tor (α * Circle.exp a.1, β * Circle.exp a.2),
    tor.continuous.comp ((continuous_const.mul (Circle.exp.continuous.comp continuous_fst)).prodMk
      (continuous_const.mul (Circle.exp.continuous.comp continuous_snd)))⟩

theorem phase_pow_real (t : ℝ) (p : ℤ) :
    phaseCoordinate (t : loopCircle) ^ p = Circle.exp (p * (2 * Real.pi) * t) := by
  rw [phaseCoordinate_real, ← Circle.exp_intCast_mul]
  ring_nf

theorem lineLoop_real (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) (t : ℝ) :
    lineLoop tor α β p q (t : loopCircle) =
      angleTor tor α β (p * (2 * Real.pi) * t, q * (2 * Real.pi) * t) := by
  change tor (α * phaseCoordinate (t : loopCircle) ^ p, β * phaseCoordinate (t : loopCircle) ^ q) = _
  rw [phase_pow_real, phase_pow_real]
  rfl

theorem angleTor_shift (tor : C(Circle × Circle, X)) (α β : Circle) (a : ℝ × ℝ) (m l : ℤ) :
    angleTor tor α β (a.1 + m * (2 * Real.pi), a.2 + l * (2 * Real.pi)) = angleTor tor α β a := by
  change tor (α * Circle.exp (a.1 + m * (2 * Real.pi)), β * Circle.exp (a.2 + l * (2 * Real.pi))) =
    tor (α * Circle.exp a.1, β * Circle.exp a.2)
  rw [exp_add_two_pi_int, exp_add_two_pi_int]

theorem angleTor_eq_of (tor : C(Circle × Circle, X)) (α β : Circle) (a b : ℝ × ℝ) (m l : ℤ)
    (h1 : b.1 = a.1 + m * (2 * Real.pi)) (h2 : b.2 = a.2 + l * (2 * Real.pi)) :
    angleTor tor α β b = angleTor tor α β a := by
  rw [← angleTor_shift tor α β a m l, ← h1, ← h2]

theorem angleTor_zero (tor : C(Circle × Circle, X)) (α β : Circle) :
    angleTor tor α β (0, 0) = tor (α, β) := by
  change tor (α * Circle.exp 0, β * Circle.exp 0) = _
  rw [Circle.exp_zero, mul_one, mul_one]

/-! ### Torus algebra -/

/-- **Torus algebra.** A free homotopy from the `ε`-th z-rotation to the w-rotation whose basepoint
track is a null loop makes the `(-ε, 1)` torus line loop null. -/
theorem lineLoop_null_core (tor : C(Circle × Circle, X)) (α β : Circle) (ε : ℤ)
    (H : C(I × loopCircle, X))
    (h0 : ∀ θ, H (0, θ) = lineLoop tor α β ε 0 θ) (h1 : ∀ θ, H (1, θ) = lineLoop tor α β 0 1 θ)
    (L : C(loopCircle, X)) (hL : ∀ τ : I, L ((τ : ℝ) : loopCircle) = H (τ, 0))
    (hLn : L.Nullhomotopic) :
    (lineLoop tor α β (-ε) 1).Nullhomotopic := by
  set x₀ := tor (α, β) with hx₀
  have hz : ∀ (p q : ℤ), lineLoop tor α β p q 0 = x₀ := by
    intro p q
    have := lineLoop_real tor α β p q 0
    rw [mul_zero, mul_zero, angleTor_zero] at this
    simpa using this
  have hcoe1 : (((1 : I) : ℝ) : loopCircle) = 0 := by simp
  have hcoe0 : (((0 : I) : ℝ) : loopCircle) = 0 := by simp
  have hH0 : H (0, 0) = x₀ := (h0 0).trans (hz ε 0)
  have hH1 : H (1, 0) = x₀ := (h1 0).trans (hz 0 1)
  let B : Path x₀ x₀ :=
    { toFun := fun t => H (0, ((t : ℝ) : loopCircle))
      continuous_toFun := H.continuous.comp (continuous_const.prodMk
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val))
      source' := by simp only [hcoe0]; exact hH0
      target' := by simp only [hcoe1]; exact hH0 }
  let Tp : Path x₀ x₀ :=
    { toFun := fun t => H (1, ((t : ℝ) : loopCircle))
      continuous_toFun := H.continuous.comp (continuous_const.prodMk
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val))
      source' := by simp only [hcoe0]; exact hH1
      target' := by simp only [hcoe1]; exact hH1 }
  let Λ : Path x₀ x₀ :=
    { toFun := fun t => H (t, 0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hH0
      target' := hH1 }
  have hsq := square_boundary_homotopic B Tp Λ Λ
    ⟨fun z : I × I => H (z.1, ((z.2 : ℝ) : loopCircle)), H.continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)))⟩
    (fun s => rfl) (fun s => rfl) (fun t => by
      change H (t, (((0 : I) : ℝ) : loopCircle)) = H (t, 0)
      rw [hcoe0]) (fun t => by
      change H (t, (((1 : I) : ℝ) : loopCircle)) = H (t, 0)
      rw [hcoe1])
  have hΛ : Λ.Homotopic (Path.refl x₀) := by
    apply (pathToCircle_nullhomotopic_iff Λ).mp
    have he : pathToCircle Λ = L := by
      ext θ
      obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
      change pathToCircle Λ ((τ : ℝ) : loopCircle) = L ((τ : ℝ) : loopCircle)
      rw [pathToCircle_coe, hL]
      rfl
    rw [he]
    exact hLn
  have hBT : Path.Homotopic.Quotient.mk B = Path.Homotopic.Quotient.mk Tp := by
    have h := Path.Homotopic.Quotient.eq.mpr hsq
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr hΛ, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h
    exact h
  -- the line path and the L-shaped path in angle coordinates
  let m₁ : Path ((0 : ℝ), (0 : ℝ)) (-ε * (2 * Real.pi), 0) :=
    { toFun := fun t => (-ε * (2 * Real.pi) * t, 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let m₂ : Path ((-ε * (2 * Real.pi) : ℝ), (0 : ℝ)) (-ε * (2 * Real.pi), 2 * Real.pi) :=
    { toFun := fun t => (-ε * (2 * Real.pi), 2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let ℓ : Path x₀ x₀ :=
    { toFun := fun t => lineLoop tor α β (-ε) 1 ((t : ℝ) : loopCircle)
      continuous_toFun := (lineLoop tor α β (-ε) 1).continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
      source' := by simp only [hcoe0]; exact hz _ _
      target' := by simp only [hcoe1]; exact hz _ _ }
  have hsq2 := square_boundary_homotopic ℓ (B.symm.trans Tp) (Path.refl x₀) (Path.refl x₀)
    ⟨fun z : I × I => angleTor tor α β ((1 - (z.1 : ℝ)) • (-ε * (2 * Real.pi) * (z.2 : ℝ),
        2 * Real.pi * (z.2 : ℝ)) + (z.1 : ℝ) • (m₁.trans m₂) z.2),
      (angleTor tor α β).continuous.comp (by fun_prop)⟩
    (fun s => by
      change angleTor tor α β ((1 - ((0 : I) : ℝ)) • _ + ((0 : I) : ℝ) • _) = _
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      change _ = lineLoop tor α β (-ε) 1 ((s : ℝ) : loopCircle)
      rw [lineLoop_real]
      congr 1
      push_cast
      ext <;> simp)
    (fun s => by
      change angleTor tor α β ((1 - ((1 : I) : ℝ)) • _ + ((1 : I) : ℝ) • _) = _
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · change angleTor tor α β (-ε * (2 * Real.pi) * (2 * (s : ℝ)), 0) =
          H (0, (((σ ⟨2 * (s : ℝ), _⟩ : I) : ℝ) : loopCircle))
        rw [h0, lineLoop_real]
        have : ((σ ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ : I) : ℝ) = 1 - 2 * (s : ℝ) := rfl
        rw [this]
        exact angleTor_eq_of tor α β _ _ (-ε) 0 (by simp only; push_cast; ring) (by simp only; push_cast; ring)
      · change angleTor tor α β (-ε * (2 * Real.pi), 2 * Real.pi * (2 * (s : ℝ) - 1)) =
          H (1, ((2 * (s : ℝ) - 1 : ℝ) : loopCircle))
        rw [h1, lineLoop_real]
        exact angleTor_eq_of tor α β _ _ (-ε) 0 (by simp only; push_cast; ring) (by simp only; push_cast; ring))
    (fun t => by
      change angleTor tor α β ((1 - (t : ℝ)) • (-ε * (2 * Real.pi) * ((0 : I) : ℝ), 2 * Real.pi * ((0 : I) : ℝ)) +
        (t : ℝ) • (m₁.trans m₂) 0) = x₀
      rw [Path.source]
      simp only [Set.Icc.coe_zero, mul_zero, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      exact angleTor_zero tor α β)
    (fun t => by
      change angleTor tor α β ((1 - (t : ℝ)) • (-ε * (2 * Real.pi) * ((1 : I) : ℝ), 2 * Real.pi * ((1 : I) : ℝ)) +
        (t : ℝ) • (m₁.trans m₂) 1) = x₀
      rw [Path.target]
      have e1 : ((1 - ((t : I) : ℝ)) • (-ε * (2 * Real.pi) * ((1 : I) : ℝ), 2 * Real.pi * ((1 : I) : ℝ)) +
          ((t : I) : ℝ) • ((-ε * (2 * Real.pi) : ℝ), 2 * Real.pi)).1 = (0 : ℝ) + ((-ε : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.Icc.coe_one]
        push_cast
        ring
      have e2 : ((1 - ((t : I) : ℝ)) • (-ε * (2 * Real.pi) * ((1 : I) : ℝ), 2 * Real.pi * ((1 : I) : ℝ)) +
          ((t : I) : ℝ) • ((-ε * (2 * Real.pi) : ℝ), 2 * Real.pi)).2 = (0 : ℝ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.Icc.coe_one]
        push_cast
        ring
      exact (angleTor_eq_of tor α β (0, 0) _ (-ε) 1 e1 e2).trans (angleTor_zero tor α β))
  have hℓ : ℓ.Homotopic (Path.refl x₀) := by
    apply Path.Homotopic.Quotient.eq.mp
    have h := Path.Homotopic.Quotient.eq.mpr hsq2
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans, ← hBT,
      Path.Homotopic.Quotient.symm_trans] at h
    rw [h, Path.Homotopic.Quotient.mk_refl]
  have he : pathToCircle ℓ = lineLoop tor α β (-ε) 1 := by
    ext θ
    obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
    change pathToCircle ℓ ((τ : ℝ) : loopCircle) = _
    rw [pathToCircle_coe]
    rfl
  rw [← he]
  exact (pathToCircle_nullhomotopic_iff ℓ).mpr hℓ

theorem nullhomotopic_of_homotopic {Y : Type*} [TopologicalSpace Y] {f g : C(Y, X)} (h : f.Homotopic g)
    (hg : g.Nullhomotopic) : f.Nullhomotopic :=
  let ⟨y, hy⟩ := hg
  ⟨y, h.trans hy⟩

/-- Line loops with the same slopes are freely homotopic. -/
theorem lineLoop_homotopic (tor : C(Circle × Circle, X)) (α β α' β' : Circle) (p q : ℤ) :
    (lineLoop tor α β p q).Homotopic (lineLoop tor α' β' p q) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (α⁻¹ * α')
  obtain ⟨b, hb⟩ := Circle.exp_surjective (β⁻¹ * β')
  refine ⟨{ toFun := fun x => tor (α * Circle.exp ((x.1 : ℝ) * a) * phaseCoordinate x.2 ^ p,
      β * Circle.exp ((x.1 : ℝ) * b) * phaseCoordinate x.2 ^ q)
            continuous_toFun := ?_
            map_zero_left := fun θ => ?_
            map_one_left := fun θ => ?_ }⟩
  · have hz : ∀ c : ℝ, Continuous fun x : I × loopCircle => Circle.exp ((x.1 : ℝ) * c) :=
      fun c => Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact tor.continuous.comp
      (((continuous_const.mul (hz a)).mul ((continuous_phase_zpow p).comp continuous_snd)).prodMk
        ((continuous_const.mul (hz b)).mul ((continuous_phase_zpow q).comp continuous_snd)))
  · simp [lineLoop]
  · change tor (α * Circle.exp (((1 : I) : ℝ) * a) * _, β * Circle.exp (((1 : I) : ℝ) * b) * _) = _
    simp only [Set.Icc.coe_one, one_mul, ha, hb, mul_inv_cancel_left]
    rfl

theorem lineLoop_neg (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) :
    lineLoop tor α β (-p) (-q) = (lineLoop tor α β p q).comp ⟨fun θ => -θ, continuous_neg⟩ := by
  ext θ
  have hneg : phaseCoordinate (-θ) = (phaseCoordinate θ)⁻¹ := by
    simp [phaseCoordinate, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg]
  change tor (α * phaseCoordinate θ ^ (-p), β * phaseCoordinate θ ^ (-q)) =
    tor (α * phaseCoordinate (-θ) ^ p, β * phaseCoordinate (-θ) ^ q)
  rw [hneg, inv_zpow', inv_zpow']

/-- **Torus algebra, all bases and both orientations.** -/
theorem lineLoop_null (tor : C(Circle × Circle, X)) (α β : Circle) (ε : ℤ)
    (H : C(I × loopCircle, X))
    (h0 : ∀ θ, H (0, θ) = lineLoop tor α β ε 0 θ) (h1 : ∀ θ, H (1, θ) = lineLoop tor α β 0 1 θ)
    (L : C(loopCircle, X)) (hL : ∀ τ : I, L ((τ : ℝ) : loopCircle) = H (τ, 0))
    (hLn : L.Nullhomotopic) (α' β' : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (lineLoop tor α' β' (-ε * k) k).Nullhomotopic := by
  have hc := lineLoop_null_core tor α β ε H h0 h1 L hL hLn
  rcases hk with rfl | rfl
  · rw [mul_one]
    exact nullhomotopic_of_homotopic (lineLoop_homotopic tor α' β' α β _ _) hc
  · have hr : (lineLoop tor α β (-ε * -1) (-1)).Nullhomotopic := by
      have := lineLoop_neg tor α β (-ε) 1
      rw [neg_neg] at this
      rw [show -ε * -1 = ε by ring, this]
      exact hc.comp_left _
    exact nullhomotopic_of_homotopic (lineLoop_homotopic tor α' β' α β _ _) hr


end TorusAlgebra
/-! ### Child-block points off the child core, and depth-2 points, lie in `T₃ − C₁₋₂` -/

variable {n : ℕ}

open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- A local patch point with both realization coordinates nonzero is off the core. -/
theorem local_not_core (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hy1 : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1 ≠ 0)
    (hy2 : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2 ≠ 0) :
    FiniteKinkPlumbing.localInclusion sign k q ∉ FiniteKinkRetraction.coreSet sign := by
  rintro (⟨o, ho, he⟩ | ⟨p, hp, he⟩)
  · obtain ⟨a, ha, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k, q⟩ o).mp he.symm
    have hz : (a.2.2 : Plane) = 0 := by
      have h2 := congrArg (fun y : FiniteKinkPorts.Outside n => (y.2 : Plane)) hao
      exact h2.trans ho
    have hax : FiniteKinkPlumbing.localPorts sign a ∈ FiniteKinkRetraction.localAxes sign := by
      change GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2, a.2) ∈
        GlobalPlumbingCore.localAxes (sign a.1.1)
      change (KinkyPlumbing.closedRealization _ _ _).1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ _).2 = 0
      rw [GlobalPlumbingCore.localPorts_realization]
      cases a.1.2
      · exact Or.inr hz
      · left
        simp [KinkyPlumbing.signedSwap_apply, hz]
    rw [ha] at hax
    change (KinkyPlumbing.closedRealization _ _ q).1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ q).2 = 0 at hax
    rcases hax with h0 | h0
    · exact hy1 h0
    · exact hy2 h0
  · have hpq := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
    rw [hpq] at hp
    change (KinkyPlumbing.closedRealization _ _ q).1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ q).2 = 0 at hp
    rcases hp with h0 | h0
    · exact hy1 h0
    · exact hy2 h0

/-- A depth-1 block point off its own core lies in `T₃ − C₁₋₂`. -/
theorem child_mem (T : LevelTree) (v : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 v))
    (hq : q ∉ FiniteKinkRetraction.coreSet (T.sign 1 v)) :
    blockIn T 1 v q ∈ threeStagePrefix T \ lowSpine T :=
  ⟨mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨v, _, rfl⟩⟩, child_point_not_mem_lowSpine T v q hq⟩

/-- An explicit attaching-tube point is never a core point. -/
theorem explicitAttach_not_core (sign : Fin n → Bool) (q : ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus q) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k a ∉ FiniteKinkRetraction.coreSet sign := by
  have h := (track_props sign _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary sign (fun _ => q) k a)
    (explicitAttach_ne_outerMark sign q k a) 0).1 (by norm_num)
  rwa [FiniteKinkRetraction.homotopyFun_zero] at h

/-- Root and depth-2 blocks never meet. -/
theorem root_ne_depth2 (T : LevelTree) (r : Vertex T 0) (p : FiniteKinkPlumbing.Space (T.sign 0 r))
    (u : Vertex T 2) (q : FiniteKinkPlumbing.Space (T.sign 2 u)) :
    CassonDesignRealization.ArbitraryTree.nodeBlock T 0 r p ≠
      CassonDesignRealization.ArbitraryTree.nodeBlock T 2 u q := by
  intro h
  obtain rfl : r = (T.children 0 (T.children 1 u).1).1 :=
    (rootVertex_unique T r).trans (rootVertex_unique T _).symm
  have hreg : CassonDesignRealization.ArbitraryTree.nodeBlock T 0 _ p ∈
      CassonDesignRealization.ArbitraryTree.region T 1 (T.children 1 u).1 := by
    rw [h]
    exact CassonDesignRealization.ArbitraryTree.region_nested T 1 u ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T 0 (T.children 1 u).1 p).mp hreg
  have h1 := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0
    (T.children 1 u).1 _ _).mpr ⟨a, rfl, rfl⟩
  rw [h1] at h
  obtain ⟨a', ha', -⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 u _ q).mp h
  exact explicitAttach_ne_outerMark _ _ _ a' _ ha'.symm

/-- A depth-1 core point never meets a depth-2 block. -/
theorem childCore_ne_depth2 (T : LevelTree) (v : Vertex T 1)
    (c : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (u : Vertex T 2) (q : FiniteKinkPlumbing.Space (T.sign 2 u)) :
    CassonDesignRealization.ArbitraryTree.nodeBlock T 1 v (FiniteKinkCore.coreDisk (T.sign 1 v) c) ≠
      CassonDesignRealization.ArbitraryTree.nodeBlock T 2 u q := by
  intro h
  by_cases hv : v = (T.children 1 u).1
  · subst hv
    obtain ⟨a', ha', -⟩ :=
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 u _ q).mp h
    apply explicitAttach_not_core _ _ _ a'
    rw [← ha', ← FiniteKinkRetraction.range_coreDisk]
    exact ⟨c, rfl⟩
  · have h2 : CassonDesignRealization.ArbitraryTree.nodeBlock T 2 u q ∈
        CassonDesignRealization.ArbitraryTree.region T 1 (T.children 1 u).1 :=
      CassonDesignRealization.ArbitraryTree.region_nested T 1 u ⟨_, rfl⟩
    rw [← h] at h2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hv) ⟨_, rfl⟩ h2

/-- Every depth-2 block point lies in `T₃ − C₁₋₂`. -/
theorem depth2_mem (T : LevelTree) (u : Vertex T 2) (q : FiniteKinkPlumbing.Space (T.sign 2 u)) :
    blockIn T 2 u q ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨u, _, rfl⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · obtain ⟨r, c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp h
    exact root_ne_depth2 T r _ u q (blockIn_eq_nodeBlock T he)
  · obtain ⟨v', c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp h
    exact childCore_ne_depth2 T v' c₀ u q (blockIn_eq_nodeBlock T he)
  · obtain ⟨w, ⟨t, z⟩, he⟩ := mem_iUnion.mp h
    exact root_ne_depth2 T _ _ u q (blockIn_eq_nodeBlock T he)

/-- The corrected seam at depth one. -/
theorem seam_one (T : LevelTree) (u : Vertex T 2) (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 u)) :
    blockIn T 1 (T.children 1 u).1
        (CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 u).1) (fun _ => T.kinkCount 2 u)
          (T.children 1 u).2 a) =
      blockIn T 2 u (FiniteCorrectedOuterMark.correctedMark (T.sign 2 u) a) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 u a))



/-! ### The child's face torus and its transport along a child generator -/

/-- The face-B torus point with unit-circle coordinates. -/
def circleAmbient (u : Circle × Circle) : KinkyPlumbing.Ambient :=
  (normalRadius • (u.1 : Plane), faceRadius • (u.2 : Plane))

theorem circleAmbient_mem (u : Circle × Circle) :
    circleAmbient u ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
  faceAmbient_mem (0, 0) |> fun _ => by
    right
    constructor
    · change ‖normalRadius • (u.1 : Plane)‖ ≤ normalRadius
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num [normalRadius])]
    · change ‖faceRadius • (u.2 : Plane)‖ ≤ portRadius
      rw [norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius])]
      norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius]

/-- The face-B torus patch point with unit-circle coordinates. -/
def circlePatch (negative : Bool) (u : Circle × Circle) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨circleAmbient u, circleAmbient_mem u⟩

theorem facePatch_eq_circle (negative : Bool) (a : ℝ × ℝ) :
    facePatch negative a = circlePatch negative (Circle.exp a.1, Circle.exp a.2) := rfl

theorem realization_circlePatch (negative : Bool) (u : Circle × Circle) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (circlePatch negative u) = circleAmbient u := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨circleAmbient u, circleAmbient_mem u⟩) :
      KinkyPlumbing.Ambient) = _
  rw [Homeomorph.apply_symm_apply]

theorem continuous_circlePatch (negative : Bool) : Continuous (circlePatch negative) := by
  unfold circlePatch
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.continuous.comp
  apply Continuous.subtype_mk
  unfold circleAmbient
  fun_prop

/-- The child's face-B torus at its kink `j`. -/
def childTorPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (u : Circle × Circle) :
    BlockUnion T :=
  blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j (circlePatch (T.sign 1 v j) u))

theorem childTorPoint_mem (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (u : Circle × Circle) :
    childTorPoint T v j u ∈ threeStagePrefix T \ lowSpine T := by
  apply child_mem
  apply local_not_core
  · rw [realization_circlePatch]
    exact smul_ne_zero normalRadius_pos.ne' (Circle.coe_ne_zero u.1)
  · rw [realization_circlePatch]
    exact smul_ne_zero (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius])
      (Circle.coe_ne_zero u.2)

def childTor (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(Circle × Circle, ThreeStageLowSpineComplement T) :=
  ⟨fun u => ⟨childTorPoint T v j u, childTorPoint_mem T v j u⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).continuous.comp
      (continuous_circlePatch _))).subtype_mk _⟩

/-- The integer kink sign. -/
def epsZ (negative : Bool) : ℤ := if negative then -1 else 1

theorem epsZ_cast (negative : Bool) : ((epsZ negative : ℤ) : ℝ) = BoundaryPeriodicLocal.epsilon negative := by
  cases negative <;> simp [epsZ, BoundaryPeriodicLocal.epsilon]

/-- The transverse offset of a child generator longitude. -/
def childScale (sign : Fin n → Bool) (k : Fin n) : ℝ :=
  ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * meridianRadius

theorem childScale_pos (sign : Fin n → Bool) (k : Fin n) : 0 < childScale sign k :=
  mul_pos (div_pos (ExplicitFiniteGeneratorTubes.radius_pos _ _) normalRadius_pos) meridianRadius_pos

theorem childScale_eq (sign : Fin n → Bool) (k : Fin n) :
    childScale sign k = ExplicitFiniteGeneratorTubes.radius sign k / 2 := by
  simp only [childScale, meridianRadius]
  field_simp

theorem childScale_width (sign : Fin n → Bool) (k : Fin n) :
    childScale sign k ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width := by
  have h0 := childScale_pos sign k
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt sign k
  have h2 := ExplicitProtectedTube.radius_lt_width (sign k)
  rw [childScale_eq] at h0 ⊢
  constructor <;> linarith

theorem childScale_tube (sign : Fin n → Bool) (k : Fin n) :
    3 / 2 * childScale sign k ≤ ExplicitPeriodicTube.radius (sign k) := by
  have h0 := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt sign k
  have h2 := ExplicitProtectedTube.radius_lt (sign k)
  rw [childScale_eq]
  linarith

theorem childLongitude_block (sign : Fin n → Bool) (q : ℕ) (k : Fin n) (τ : I) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k
        ((FiniteOuterCoordinates.circleCoordinate q).symm (faceTheta (sign k) + ((τ : ℝ) : loopCircle)),
          longitudeNormal) =
      CassonDesignRealization.ArbitraryFinite.block sign k
        ((BoundaryPeriodicFamily.periodicFamily (sign k)
          (((faceLocalTime (sign k) / 2 + (τ : ℝ) : ℝ) : loopCircle),
            offsetQ (childScale sign k) (childScale_width sign k) 0) :
              GlobalPlumbingBoundaryDefs.BoundarySpace _) : GlobalSelfPlumbing.Space _) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  change ExplicitFiniteGeneratorTubes.tube sign k
    ((FiniteOuterCoordinates.circleCoordinate q)
      ((FiniteOuterCoordinates.circleCoordinate q).symm (faceTheta (sign k) + ((τ : ℝ) : loopCircle))),
      BoundaryTubeMarking.diskScale normalRadius (ExplicitFiniteGeneratorTubes.radius sign k)
        (by norm_num [normalRadius]) hδ longitudeNormal) = _
  rw [Homeomorph.apply_symm_apply, ← CassonDesignRealization.ArbitraryFinite.block_tube,
    ExplicitProtectedTube.tube_apply]
  congr 3
  refine Prod.ext ?_ ?_
  · change (((faceLocalTime (sign k) / 2 : ℝ) : loopCircle) + ((τ : ℝ) : loopCircle)) = _
    rw [← AddCircle.coe_add]
  · apply Prod.ext
    · apply Subtype.ext
      change ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • ((meridianRadius : ℝ) : ℂ)).re =
        childScale sign k
      simp [childScale]
    · change ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • ((meridianRadius : ℝ) : ℂ)).im = 0
      simp

/-- Every transport point in a child block lies in `T₃ − C₁₋₂`. -/
theorem childTransport_mem (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (p : I × ℝ) :
    blockIn T 1 v (CassonDesignRealization.ArbitraryFinite.block (T.sign 1 v) j
      (transportFun (T.sign 1 v j) (childScale (T.sign 1 v) j) (childScale_width _ _) p)) ∈
        threeStagePrefix T \ lowSpine T := by
  obtain ⟨hb, -⟩ := transport_good (T.sign 1 v) j (childScale (T.sign 1 v) j) (childScale_width _ _)
    (childScale_pos _ _) (childScale_tube _ _) p
  apply child_mem
  have h := (track_props _ _ hb (block_ne_outerMark (T.sign 1 v) j _) 0).1 (by norm_num)
  rwa [FiniteKinkRetraction.homotopyFun_zero] at h

/-- The transport homotopy in the child block `v` at its kink `j`. -/
def childTransport (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(I × loopCircle, ThreeStageLowSpineComplement T) :=
  let hper := transportFun_periodic (T.sign 1 v j) (childScale (T.sign 1 v) j) (childScale_width _ _)
    (childScale_pos _ _)
  ⟨fun p => ⟨blockIn T 1 v (CassonDesignRealization.ArbitraryFinite.block (T.sign 1 v) j ((hper p.1).lift p.2)),
      by
        obtain ⟨τ, θ⟩ := p
        obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
        exact childTransport_mem T v j (τ, φ)⟩,
    (((blockIn T 1 v).continuous.comp ((CassonDesignRealization.ArbitraryFinite.block _ _).continuous.comp
      (continuous_periodic_family (continuous_transportFun (T.sign 1 v j) _ (childScale_width _ _)
        (childScale_pos _ _)) hper)))).subtype_mk _⟩

theorem childTransport_real (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (τ : I) (φ : ℝ) :
    (childTransport T v j (τ, (φ : loopCircle))).val =
      blockIn T 1 v (CassonDesignRealization.ArbitraryFinite.block (T.sign 1 v) j
        (transportFun (T.sign 1 v j) (childScale (T.sign 1 v) j) (childScale_width _ _) (τ, φ))) := rfl

/-- The crossing angles in the child. -/
def childCross (sign : Fin n → Bool) (k : Fin n) : ℝ × ℝ :=
  facePuncture (sign k) + faceShear (sign k) (childScale sign k) 0

theorem childTransport_zero (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (θ : loopCircle) :
    childTransport T v j (0, θ) = lineLoop (childTor T v j) (Circle.exp (childCross (T.sign 1 v) j).1)
      (Circle.exp (childCross (T.sign 1 v) j).2) (epsZ (T.sign 1 v j)) 0 θ := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  apply Subtype.ext
  rw [childTransport_real, transport_zero _ _ _ (childScale_pos _ _)]
  change _ = childTorPoint T v j _
  change blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j _) = _
  unfold childTorPoint
  congr 3
  rw [facePatch_eq_circle, phase_pow_real, phase_pow_real]
  congr 1
  refine Prod.ext ?_ ?_
  · change Circle.exp (_ + _) = _
    rw [Circle.exp_add, epsZ_cast]
    congr 2
    ring_nf
  · change Circle.exp (_ + 0) = _
    simp [childCross]

theorem childTransport_one (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (θ : loopCircle) :
    childTransport T v j (1, θ) = lineLoop (childTor T v j) (Circle.exp (childCross (T.sign 1 v) j).1)
      (Circle.exp (childCross (T.sign 1 v) j).2) 0 1 θ := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  apply Subtype.ext
  rw [childTransport_real, transport_one]
  change blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j _) = childTorPoint T v j _
  unfold childTorPoint
  congr 3
  rw [facePatch_eq_circle, phase_pow_real, phase_pow_real]
  congr 1
  refine Prod.ext ?_ ?_
  · change Circle.exp (_ + 0) = _
    simp [childCross]
  · change Circle.exp (_ + _) = _
    rw [Circle.exp_add]
    congr 2
    push_cast
    ring_nf

theorem childTransport_track (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (q : ℕ) (τ : I) :
    (childTransport T v j (τ, 0)).val =
      blockIn T 1 v (CoreFramedTubeBridge.explicitAttachMap (T.sign 1 v) (fun _ => q) j
        ((FiniteOuterCoordinates.circleCoordinate q).symm (faceTheta (T.sign 1 v j) + ((τ : ℝ) : loopCircle)),
          longitudeNormal)) := by
  have h0 : ((0 : ℝ) : loopCircle) = 0 := rfl
  rw [← h0, childTransport_real, transport_track, childLongitude_block]

/-! ### The child generator longitude bounds the depth-2 core -/

theorem norm_one_sub_smul_le {r : ℝ} (t : I) {x : Plane} (hx : ‖x‖ ≤ r) : ‖(1 - (t : ℝ)) • x‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - (t : ℝ))]
  have h0 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [t.2.1, t.2.2]

/-- Radial shrinking of the source disk. -/
def shrinkSource (m : ℕ) (t : I) (x : FiniteKinkCore.SourceDisk m) : FiniteKinkCore.SourceDisk m :=
  ⟨(1 - (t : ℝ)) • (x : Plane), mem_closedBall_zero_iff.mpr (norm_one_sub_smul_le t (mem_closedBall_zero_iff.mp x.2))⟩

/-- Radial shrinking of the normal disk. -/
def shrinkNormal (t : I) (w : GlobalPlumbingPushOff.NormalDisk) : GlobalPlumbingPushOff.NormalDisk :=
  ⟨(1 - (t : ℝ)) • (w : Plane), mem_closedBall_zero_iff.mpr (norm_one_sub_smul_le t (mem_closedBall_zero_iff.mp w.2))⟩

theorem continuous_shrinkSource (m : ℕ) : Continuous fun p : I × FiniteKinkCore.SourceDisk m => shrinkSource m p.1 p.2 :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem continuous_shrinkNormal : Continuous fun p : I × GlobalPlumbingPushOff.NormalDisk => shrinkNormal p.1 p.2 :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The depth-2 corrected-mark parameter of the child generator longitude. -/
def depthTwoMark (T : LevelTree) (u : Vertex T 2) (θ : loopCircle) : FiniteKinkPorts.OuterTorus (T.kinkCount 2 u) :=
  FiniteCorrectedOuterMark.markingTwist (T.sign 2 u)
    ((FiniteOuterCoordinates.circleCoordinate _).symm
      (faceTheta (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) + θ), longitudeNormal)

theorem continuous_depthTwoMark (T : LevelTree) (u : Vertex T 2) : Continuous (depthTwoMark T u) :=
  (FiniteCorrectedOuterMark.markingTwist _).continuous.comp
    (((FiniteOuterCoordinates.circleCoordinate _).symm.continuous.comp
      (continuous_const.add continuous_id)).prodMk continuous_const)

/-- The child generator longitude, seen in the depth-2 block. -/
def depthTwoLoop (T : LevelTree) (u : Vertex T 2) : C(loopCircle, ThreeStageLowSpineComplement T) :=
  ⟨fun θ => ⟨blockIn T 2 u (FiniteKinkPlumbing.outerMark (T.sign 2 u) (depthTwoMark T u θ)), depth2_mem T u _⟩,
    ((blockIn T 2 u).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous.comp
      (continuous_depthTwoMark T u))).subtype_mk _⟩

/-- **The child generator longitude is null:** it bounds the depth-2 core. -/
theorem depthTwoLoop_null (T : LevelTree) (u : Vertex T 2) : (depthTwoLoop T u).Nullhomotopic := by
  let base : loopCircle → FiniteKinkCore.SourceDisk (T.kinkCount 2 u) := fun θ =>
    ⟨((depthTwoMark T u θ).1 : Plane), sphere_subset_closedBall (depthTwoMark T u θ).1.2⟩
  have hbase : Continuous base :=
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_depthTwoMark T u))).subtype_mk _
  let K : I × loopCircle → BlockUnion T := fun p =>
    blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ p.1 (base p.2), shrinkNormal p.1 (depthTwoMark T u p.2).2))
  have hK : Continuous K :=
    (blockIn T 2 u).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
      (((continuous_shrinkSource _).comp (continuous_fst.prodMk (hbase.comp continuous_snd))).prodMk
        (continuous_shrinkNormal.comp (continuous_fst.prodMk
          (continuous_snd.comp ((continuous_depthTwoMark T u).comp continuous_snd))))))
  refine ⟨⟨K (1, 0), depth2_mem T u _⟩, ⟨{
    toFun := fun p => ⟨K p, depth2_mem T u _⟩
    continuous_toFun := hK.subtype_mk _
    map_zero_left := fun θ => ?_
    map_one_left := fun θ => ?_ }⟩⟩
  · apply Subtype.ext
    change blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ 0 (base θ), shrinkNormal 0 (depthTwoMark T u θ).2)) = _
    have hs : shrinkSource _ 0 (base θ) = base θ := Subtype.ext (by simp [shrinkSource])
    have hn : shrinkNormal 0 (depthTwoMark T u θ).2 = (depthTwoMark T u θ).2 := Subtype.ext (by simp [shrinkNormal])
    rw [hs, hn]
    change blockIn T 2 u (FiniteNormalPushOff.pushOff (T.sign 2 u) (depthTwoMark T u θ).2 (base θ)) = _
    rw [FiniteNormalPushOff.pushOff_outerCircle]
    rfl
  · apply Subtype.ext
    change blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ 1 (base θ), shrinkNormal 1 (depthTwoMark T u θ).2)) =
      blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ 1 (base 0), shrinkNormal 1 (depthTwoMark T u 0).2))
    have hs : ∀ x, shrinkSource (T.kinkCount 2 u) 1 x =
        ⟨0, by simp [(FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 u)).le]⟩ :=
      fun x => Subtype.ext (by simp [shrinkSource])
    have hn : ∀ w, shrinkNormal 1 w = ⟨0, by simp⟩ := fun w => Subtype.ext (by simp [shrinkNormal])
    rw [hs, hs, hn, hn]

/-- **Local nullity at a child kink.** Every `±(-ε, 1)` line loop on the child's face torus at the kink
carrying `u` is null in `T₃ − C₁₋₂`. -/
theorem child_lineLoop_null (T : LevelTree) (u : Vertex T 2) (α β : Circle) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (lineLoop (childTor T (T.children 1 u).1 (T.children 1 u).2) α β
      (-(epsZ (T.sign 1 (T.children 1 u).1 (T.children 1 u).2)) * k) k).Nullhomotopic := by
  apply lineLoop_null _ _ _ _ (childTransport T (T.children 1 u).1 (T.children 1 u).2)
    (childTransport_zero T _ _) (childTransport_one T _ _) (depthTwoLoop T u) _ (depthTwoLoop_null T u) α β k hk
  intro τ
  apply Subtype.ext
  rw [childTransport_track T _ _ (T.kinkCount 2 u) τ, seam_one]
  rfl

end Poincare4D.ThreeStageMeridian
