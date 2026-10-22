import TransportTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L4a: transport along the tube longitude, proved

We prove the frozen `transportTarget`. The family is built on the root's physical boundary, in one
plumbing block, and then pushed into `T₃ − C₁₋₂` by the parent's actual SDR at time `s`.

**The family.** Let `u = tubeScale > 0` be the transverse offset of the longitude. The transport time
`τ` runs once around the tube parameter from the face-B crossing `θ_B`.
- **Periodic-family arc, `τ ≤ τ_A`.** The loop is `ψ ↦ periodicFamily(θ_B + τ, (u, ψ))`. The arc runs
  through port true, the outside half and port false, up to `σ = gap/2`.
  - There the local weight is `0` or `1` (`collar_weight`), so the loop is closed: a z-rotation near
    port true, a normal circle outside, a w-rotation near port false.
  - At `θ_B` it is the z-rotation `crossAngles + (ε ψ, 0)`.
- **Corner region, `τ ≥ τ_A`.** Through the corner of the local arc, only the w-angle rotates
  (`cornerPoint`). At `τ = 1` it is the w-rotation `crossAngles + (0, ψ)`.

**Avoidance.** Every point is a root boundary point off the outer torus and off the generator core
curve.
- Locally the core points have angles `(β, β)`, where `β` is `π/2`, `3π/2`, or in `[π/2, 3π/2]`
  according to the sign of `σ` (`neg_core_beta`). The offset `u` moves the relevant angle off them
  (`collar_coreFree`, `corner_coreFree`).
- Outside, an interior offset base point is never a core base point. A coincidence would make the
  explicit periodic tube non-injective at transverse `(u, ψ*)`, with `ψ*` chosen to restore the
  normal angle `π/2` (`gamma_offset_ne`).
- `rootBlockTrack_mem` then puts the SDR image in `T₃ − C₁₋₂`, via the CP1b injectivity and block
  disjointness.

**Track.** At `ψ = 0` the family is the tube longitude with real normal `meridianRadius`
(`longitude_block`). So the basepoint track is `tubeLongitude`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open BoundaryPeriodicLocal (gap)

/-! ### Single-plumbing boundary points in local angle coordinates -/

/-- The local boundary point with the given local coordinates. -/
def anglePoint (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates) (hc : c.1 ∈ Icc (-gap) gap) :
    GlobalSelfPlumbing.Space negative :=
  (GlobalPlumbingBoundaryLoop.localBoundaryMap negative (BoundaryPeriodicLocal.physicalPoint c hc) :
    GlobalSelfPlumbing.Space negative)

/-- The local patch point of `anglePoint`. -/
def anglePatch (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates) (hc : c.1 ∈ Icc (-gap) gap) :
    GlobalSelfPlumbing.LocalPatch negative :=
  (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative (BoundaryPeriodicLocal.physicalPoint c hc) :
    GlobalSelfPlumbing.LocalPatch negative)

theorem anglePoint_eq_local (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) :
    anglePoint negative c hc = GlobalSelfPlumbing.localInclusion negative (anglePatch negative c hc) := rfl

theorem realization_anglePoint (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) :
    ∃ q, anglePoint negative c hc = GlobalSelfPlumbing.localInclusion negative q ∧
      KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q =
        BoundaryPeriodicLocal.polarMap c := by
  refine ⟨_, rfl, ?_⟩
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm _) : KinkyPlumbing.Ambient) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem anglePoint_inj (negative : Bool) (c c' : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) (hc' : c'.1 ∈ Icc (-gap) gap)
    (h : anglePoint negative c hc = anglePoint negative c' hc') :
    c.1 = c'.1 ∧ Circle.exp c.2.1 = Circle.exp c'.2.1 ∧ Circle.exp c.2.2 = Circle.exp c'.2.2 := by
  obtain ⟨q, hq, hr⟩ := realization_anglePoint negative c hc
  obtain ⟨q', hq', hr'⟩ := realization_anglePoint negative c' hc'
  rw [hq, hq'] at h
  have hqq := (GlobalSelfPlumbing.isClosedEmbedding_localInclusion negative).injective h
  rw [hqq, hr'] at hr
  have hσ := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.1‖ - ‖p.2‖) hr
  simp only [BoundaryPeriodicCore.polarMap_norm_difference] at hσ
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  change LocalPlumbingBoundary.firstRadius normalRadius c'.1 • (Circle.exp c'.2.1 : Plane) =
    LocalPlumbingBoundary.firstRadius normalRadius c.1 • (Circle.exp c.2.1 : Plane) at h1
  change LocalPlumbingBoundary.secondRadius normalRadius c'.1 • (Circle.exp c'.2.2 : Plane) =
    LocalPlumbingBoundary.secondRadius normalRadius c.1 • (Circle.exp c.2.2 : Plane) at h2
  rw [hσ] at h1 h2
  have hr1 : LocalPlumbingBoundary.firstRadius normalRadius c.1 ≠ 0 := by
    dsimp [LocalPlumbingBoundary.firstRadius]
    linarith [le_max_right c.1 0, normalRadius_pos]
  have hr2 : LocalPlumbingBoundary.secondRadius normalRadius c.1 ≠ 0 := by
    dsimp [LocalPlumbingBoundary.secondRadius]
    linarith [le_max_right (-c.1) 0, normalRadius_pos]
  exact ⟨hσ.symm, Circle.coe_injective ((smul_right_injective Plane hr1) h1).symm,
    Circle.coe_injective ((smul_right_injective Plane hr2) h2).symm⟩

/-- A local boundary point that is also an outside point lies on a port face. -/
theorem anglePoint_port (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) (o : GlobalSelfPlumbing.Outside)
    (h : anglePoint negative c hc = GlobalSelfPlumbing.outsideInclusion negative o) :
    c.1 = gap ∨ c.1 = -gap := by
  obtain ⟨q, hq, hr⟩ := realization_anglePoint negative c hc
  rw [hq] at h
  obtain ⟨⟨b, s, w⟩, ha, -⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts negative)
    GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts q o).mp h
  have hrr := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) ha
  rw [GlobalPlumbingCore.localPorts_realization, hr] at hrr
  have hs := mem_sphere_zero_iff_norm.mp s.2
  have hg := BoundaryPeriodicLocal.gap_pos
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrr
    have h1 := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.1‖) hrr
    simp only at h1
    rw [hs] at h1
    change portRadius = ‖LocalPlumbingBoundary.firstRadius normalRadius c.1 • (Circle.exp c.2.1 : Plane)‖ at h1
    rw [norm_smul, Circle.norm_coe, mul_one] at h1
    left
    dsimp [LocalPlumbingBoundary.firstRadius] at h1
    rw [abs_of_nonneg (by linarith [le_max_right c.1 0, normalRadius_pos])] at h1
    have hm : max c.1 0 = gap := by rw [gap]; linarith
    rcases le_total c.1 0 with h0 | h0
    · rw [max_eq_right h0] at hm; linarith
    · rw [max_eq_left h0] at hm; exact hm
  · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply] at hrr
    have h2 := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) hrr
    simp only [norm_planeTwist] at h2
    rw [hs] at h2
    change portRadius = ‖LocalPlumbingBoundary.secondRadius normalRadius c.1 • (Circle.exp c.2.2 : Plane)‖ at h2
    rw [norm_smul, Circle.norm_coe, mul_one] at h2
    right
    dsimp [LocalPlumbingBoundary.secondRadius] at h2
    rw [abs_of_nonneg (by linarith [le_max_right (-c.1) 0, normalRadius_pos])] at h2
    have hm : max (-c.1) 0 = gap := by rw [gap]; linarith
    rcases le_total (-c.1) 0 with h0 | h0
    · rw [max_eq_right h0] at hm; linarith
    · rw [max_eq_left h0] at hm; linarith


theorem two_mul_mem (t : I) (ht : (t : ℝ) ≤ 1 / 2) : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
  constructor <;> linarith [t.2.1]

theorem two_sub_two_mul_mem (t : I) (ht : 1 / 2 ≤ (t : ℝ)) : 2 - 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
  constructor <;> linarith [t.2.2]

/-- The local half of the periodic family. -/
theorem periodicFamily_local_eq (negative : Bool) (t : I) (ht : (t : ℝ) ≤ 1 / 2)
    (q : BoundaryPeriodicFamily.Transverse) :
    ((BoundaryPeriodicFamily.periodicFamily negative (((t : ℝ) : loopCircle), q) :
        GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) =
      anglePoint negative (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative ⟨2 * (t : ℝ), two_mul_mem t ht⟩, (q.1 : ℝ), q.2))
        (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
          (BoundaryPeriodicLocal.longitudinal_mem negative _)
          (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse q).1.2)) := by
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left_of_eq_true (eq_true ht)]
  rfl

/-- The outside half of the periodic family. -/
theorem periodicFamily_outside_eq (negative : Bool) (t : I) (ht : 1 / 2 ≤ (t : ℝ))
    (q : BoundaryPeriodicFamily.Transverse) :
    ((BoundaryPeriodicFamily.periodicFamily negative (((t : ℝ) : loopCircle), q) :
        GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.outsideInclusion negative
        (BoundaryPeriodicFamily.outsidePoint negative ⟨2 - 2 * (t : ℝ), two_sub_two_mul_mem t ht⟩ q) := by
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply]
  split_ifs with h
  · have ht' : (t : ℝ) = 1 / 2 := le_antisymm h ht
    have hface := BoundaryPeriodicFamily.faces_one negative q
    have h2 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ : I) = 1 := Subtype.ext (by
      change 2 * (t : ℝ) = 1
      linarith)
    have h3 : (⟨2 - 2 * (t : ℝ), two_sub_two_mul_mem t ht⟩ : I) = 1 := Subtype.ext (by
      change 2 - 2 * (t : ℝ) = 1
      linarith)
    change ((BoundaryPeriodicFamily.localFamily negative (⟨2 * (t : ℝ), _⟩, q) :
      GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) = _
    rw [h2, hface, h3]
    rfl
  · change ((BoundaryPeriodicFamily.outsideFamily negative
      (unitInterval.symm ⟨2 * (t : ℝ) - 1, _⟩, q) : GlobalPlumbingBoundaryDefs.BoundarySpace negative) :
        GlobalSelfPlumbing.Space negative) = _
    have h3 : unitInterval.symm (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : I) =
        ⟨2 - 2 * (t : ℝ), two_sub_two_mul_mem t ht⟩ := Subtype.ext (by
      change 1 - (2 * (t : ℝ) - 1) = 2 - 2 * (t : ℝ)
      ring)
    rw [h3]
    rfl


/-! ### The generator core curve in local and outside form -/

theorem exp_ne_of_sub (a b : ℝ) (h₀ : 0 < b - a) (h₁ : b - a < 2 * Real.pi) :
    Circle.exp a ≠ Circle.exp b := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hπ := Real.pi_pos
  have hm1 : (m : ℝ) * (2 * Real.pi) = a - b := by linarith
  have hlt : (m : ℝ) < 0 := by nlinarith
  have hgt : -1 < (m : ℝ) := by nlinarith
  have : m < 0 := by exact_mod_cast hlt
  have : -1 < m := by exact_mod_cast hgt
  omega

theorem anglePoint_congr (negative : Bool) (c c' : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) (hc' : c'.1 ∈ Icc (-gap) gap) (h1 : c.1 = c'.1)
    (h2 : Circle.exp c.2.1 = Circle.exp c'.2.1) (h3 : Circle.exp c.2.2 = Circle.exp c'.2.2) :
    anglePoint negative c hc = anglePoint negative c' hc' := by
  have hp : BoundaryPeriodicLocal.polarMap c = BoundaryPeriodicLocal.polarMap c' := by
    simp only [BoundaryPeriodicLocal.polarMap, h1, h2, h3]
  unfold anglePoint
  congr 2
  exact Subtype.ext hp

theorem core_cases (negative : Bool) (θ : loopCircle) :
    (∃ (t : I) (ht : (t : ℝ) ≤ 1 / 2), (BoundaryPeriodicFamily.coreCircle negative θ :
        GlobalSelfPlumbing.Space negative) =
      anglePoint negative (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative ⟨2 * (t : ℝ), two_mul_mem t ht⟩, 0, 0))
        (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
          (BoundaryPeriodicLocal.longitudinal_mem negative _)
          (abs_lt.mpr (BoundaryPeriodicFamily.localTransverse BoundaryPeriodicFamily.zeroTransverse).1.2))) ∨
    (∃ t₀ : I, (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.outsideInclusion negative
        (BoundaryPeriodicFamily.outsidePoint negative t₀ BoundaryPeriodicFamily.zeroTransverse)) := by
  obtain ⟨t, rfl⟩ := exists_interval_rep θ
  rw [BoundaryPeriodicFamily.coreCircle_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨t, ht, periodicFamily_local_eq negative t ht _⟩
  · exact Or.inr ⟨_, periodicFamily_outside_eq negative t (le_of_lt (lt_of_not_ge ht)) _⟩

/-- No point of the core curve has the same local radial coordinate and the same angles. -/
def CoreFree (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates) : Prop :=
  ∀ ℓ : ℝ, (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).1 = c.1 →
    ¬ (Circle.exp c.2.1 = Circle.exp (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).2.1 ∧
      Circle.exp c.2.2 = Circle.exp (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).2.2)

theorem anglePoint_ne_core (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) (hfree : CoreFree negative c) (θ : loopCircle) :
    anglePoint negative c hc ≠
      (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) := by
  have local_case : ∀ (ℓ : ℝ) (hℓ : (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).1 ∈ Icc (-gap) gap),
      anglePoint negative c hc ≠ anglePoint negative
        (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)) hℓ := by
    intro ℓ hℓ h
    obtain ⟨h1, h2, h3⟩ := anglePoint_inj negative _ _ hc hℓ h
    exact hfree ℓ h1.symm ⟨h2, h3⟩
  intro h
  rcases core_cases negative θ with ⟨t, ht, he⟩ | ⟨t₀, he⟩
  · exact local_case _ _ (h.trans he)
  · obtain ⟨q, hq, -⟩ := realization_anglePoint negative c hc
    have h' := (h.trans he)
    rw [hq] at h'
    obtain ⟨a, -, ha⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts negative)
      GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts q _).mp h'
    rcases BoundaryPeriodicCore.outside_core_eq_port negative t₀ a ha with h0 | h1
    · subst h0
      have hf := congrArg (fun p : GlobalPlumbingBoundaryDefs.BoundarySpace negative =>
        (p : GlobalSelfPlumbing.Space negative)) (BoundaryPeriodicFamily.faces_zero negative
          BoundaryPeriodicFamily.zeroTransverse)
      have he' : (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) =
          ((BoundaryPeriodicFamily.localFamily negative (0, BoundaryPeriodicFamily.zeroTransverse) :
            GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) :=
        he.trans hf.symm
      exact local_case _ _ (h.trans he')
    · subst h1
      have hf := congrArg (fun p : GlobalPlumbingBoundaryDefs.BoundarySpace negative =>
        (p : GlobalSelfPlumbing.Space negative)) (BoundaryPeriodicFamily.faces_one negative
          BoundaryPeriodicFamily.zeroTransverse)
      have he' : (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) =
          ((BoundaryPeriodicFamily.localFamily negative (1, BoundaryPeriodicFamily.zeroTransverse) :
            GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) :=
        he.trans hf.symm
      exact local_case _ _ (h.trans he')


/-! ### The outside arc with a transverse offset misses the core curve -/

theorem outside_param_mem (t₀ : I) : 1 - (t₀ : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := by
  constructor <;> linarith [t₀.2.1, t₀.2.2]

/-- The tube trick: an offset outside base point is never a core base point. -/
theorem gamma_offset_ne (negative : Bool) (t₀ t₀' : I) (u : ℝ) (hu0 : 0 < u)
    (hu : 3 / 2 * u ≤ ExplicitPeriodicTube.radius negative)
    (h : BoundaryPeriodicOutside.gamma t₀ u = BoundaryPeriodicOutside.gamma t₀' 0) : False := by
  set ψ : ℝ := BoundaryPeriodicLocal.epsilon negative *
    (1 - 2 * BoundaryPeriodicOutside.smoothstep t₀) * u / 2 with hψ
  have hsm := BoundaryPeriodicOutside.smoothstep_mem (t := (t₀ : ℝ)) ⟨t₀.2.1, t₀.2.2⟩
  have hψb : |ψ| ≤ u / 2 := by
    have he : |BoundaryPeriodicLocal.epsilon negative| = 1 := by
      cases negative <;> simp [BoundaryPeriodicLocal.epsilon]
    have hc : |1 - 2 * BoundaryPeriodicOutside.smoothstep t₀| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hsm.1, hsm.2]
    rw [hψ, abs_div, abs_mul, abs_mul, he, abs_of_pos hu0, abs_two]
    nlinarith [abs_nonneg (1 - 2 * BoundaryPeriodicOutside.smoothstep t₀)]
  have hw : ‖((u : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤ ExplicitPeriodicTube.radius negative := by
    calc ‖((u : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤ ‖(u : ℂ)‖ + ‖(ψ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = u + |ψ| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hu0.le, Real.norm_eq_abs]
      _ ≤ ExplicitPeriodicTube.radius negative := by linarith
  set w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative) :=
    ⟨(u : ℂ) + (ψ : ℂ) * Complex.I, mem_closedBall_zero_iff.mpr hw⟩
  set θ : loopCircle := ((((⟨1 - (t₀ : ℝ) / 2, outside_param_mem t₀⟩ : I) : ℝ)) : loopCircle)
  set θ' : loopCircle := ((((⟨1 - (t₀' : ℝ) / 2, outside_param_mem t₀'⟩ : I) : ℝ)) : loopCircle)
  have hge : 1 / 2 ≤ ((⟨1 - (t₀ : ℝ) / 2, outside_param_mem t₀⟩ : I) : ℝ) := by
    change 1 / 2 ≤ 1 - (t₀ : ℝ) / 2; linarith [t₀.2.2]
  have hge' : 1 / 2 ≤ ((⟨1 - (t₀' : ℝ) / 2, outside_param_mem t₀'⟩ : I) : ℝ) := by
    change 1 / 2 ≤ 1 - (t₀' : ℝ) / 2; linarith [t₀'.2.2]
  have ht : (⟨2 - 2 * (1 - (t₀ : ℝ) / 2), by constructor <;> linarith [t₀.2.1, t₀.2.2]⟩ : I) = t₀ :=
    Subtype.ext (by change 2 - 2 * (1 - (t₀ : ℝ) / 2) = t₀; ring)
  have ht' : (⟨2 - 2 * (1 - (t₀' : ℝ) / 2), by constructor <;> linarith [t₀'.2.1, t₀'.2.2]⟩ : I) = t₀' :=
    Subtype.ext (by change 2 - 2 * (1 - (t₀' : ℝ) / 2) = t₀'; ring)
  have h1 := periodicFamily_outside_eq negative _ hge
    (⟨(w : Plane).re, ExplicitPeriodicTube.re_mem_width (ExplicitPeriodicTube.radius_lt_width negative) w⟩,
      (w : Plane).im)
  have h2 := periodicFamily_outside_eq negative _ hge' BoundaryPeriodicFamily.zeroTransverse
  rw [ht] at h1
  rw [ht'] at h2
  have heq : ExplicitPeriodicTube.tube negative (θ, w) =
      ExplicitPeriodicTube.tube negative (θ', ExplicitPeriodicTube.center negative) := by
    rw [ExplicitPeriodicTube.tube_center, ExplicitPeriodicTube.tube_apply]
    apply Subtype.ext
    rw [h1, BoundaryPeriodicFamily.coreCircle_apply, h2]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      change BoundaryPeriodicOutside.gamma t₀ (w : Plane).re = BoundaryPeriodicOutside.gamma t₀' 0
      have hre : (w : Plane).re = u := by simp [w]
      rw [hre, h]
    · apply Subtype.ext
      change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t₀
          (w : Plane).re (w : Plane).im) : Plane) =
        normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t₀' 0 0) : Plane)
      have hre : (w : Plane).re = u := by simp [w]
      have him : (w : Plane).im = ψ := by simp [w]
      rw [hre, him]
      congr 3
      simp only [BoundaryPeriodicFamily.normalAngle, hψ]
      ring
  have hh := congrArg (fun p : ExplicitPeriodicTube.SolidTorus negative => ((p.2 : Plane)).re)
    ((ExplicitPeriodicTube.isClosedEmbedding_tube negative).injective heq)
  change ((u : ℂ) + (ψ : ℂ) * Complex.I).re = (0 : ℂ).re at hh
  simp at hh
  linarith


/-- An interior outside point of the offset periodic family is not a core point. -/
theorem outsideG_ne_core (negative : Bool) (t₀ : I) (ht₀ : (t₀ : ℝ) ∈ Ioo (0 : ℝ) 1)
    (q : BoundaryPeriodicFamily.Transverse) (hu0 : 0 < (q.1 : ℝ))
    (hu : 3 / 2 * (q.1 : ℝ) ≤ ExplicitPeriodicTube.radius negative) (θ : loopCircle) :
    GlobalSelfPlumbing.outsideInclusion negative (BoundaryPeriodicFamily.outsidePoint negative t₀ q) ≠
      (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) := by
  intro h
  rcases core_cases negative θ with ⟨t, ht, he⟩ | ⟨t₀', he⟩
  · rw [he, anglePoint_eq_local] at h
    obtain ⟨⟨b, sv⟩, -, ha⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts negative)
      GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts _ _).mp h.symm
    have hbase := congrArg (fun p : GlobalSelfPlumbing.Outside => (p.1 : Plane)) ha
    change GlobalSelfPlumbing.center b + (sv.1 : Plane) = BoundaryPeriodicOutside.gamma t₀ (q.1 : ℝ) at hbase
    have hstrip := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.2.2 t₀ ht₀ (q.1 : ℝ)
      (BoundaryPeriodicFamily.abs_u_lt_outside q)
    have hs := mem_sphere_zero_iff_norm.mp sv.1.2
    rw [← hbase] at hstrip
    obtain ⟨-, h1, h2⟩ := hstrip
    cases b
    · change portRadius < dist (1 + (sv.1 : Plane)) 1 at h1
      rw [dist_eq_norm, add_sub_cancel_left, hs] at h1
      exact lt_irrefl _ h1
    · change portRadius < dist (-1 + (sv.1 : Plane)) (-1) at h2
      rw [dist_eq_norm, add_sub_cancel_left, hs] at h2
      exact lt_irrefl _ h2
  · rw [he] at h
    have ho := (GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion negative).injective h
    have hb := congrArg (fun p : GlobalSelfPlumbing.Outside => (p.1 : Plane)) ho
    exact gamma_offset_ne negative t₀ t₀' (q.1 : ℝ) hu0 hu hb


/-! ### Root-block points: SDR images off the core curve lie in `T₃ − C₁₋₂` -/

variable {n : ℕ}

theorem block_ne_outerMark (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k))
    (a : FiniteKinkPorts.OuterTorus n) :
    CassonDesignRealization.ArbitraryFinite.block sign k y ≠ FiniteKinkPlumbing.outerMark sign a := by
  induction y using Quot.ind with
  | mk y =>
    cases y with
    | inl q =>
      intro h
      exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign) ⟨a, h.symm⟩ ⟨⟨k, q⟩, rfl⟩
    | inr o =>
      intro h
      have ho := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
      have hb := congrArg (fun p : FiniteKinkPorts.Outside n => ‖(p.1 : Plane)‖) ho
      change ‖CassonDesignRealization.ArbitraryFinite.blockBase k (o.1 : Plane)‖ = ‖(a.1 : Plane)‖ at hb
      rw [mem_sphere_zero_iff_norm.mp a.1.2] at hb
      have hd := CassonDesignRealization.ArbitraryFinite.blockBase_mem_disk k
        (mem_closedBall_zero_iff.mp o.1.2.1)
      rw [mem_closedBall, dist_eq_norm] at hd
      have htri := norm_le_insert' (CassonDesignRealization.ArbitraryFinite.blockBase k (o.1 : Plane))
        (FiniteKinkGeneratorTubes.blockCenter k)
      have hc : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k : ℝ) := by
        change ‖(((4 * (k : ℝ) : ℝ)) : Plane)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have hR : FiniteKinkPorts.outerRadius n = 4 * ((n : ℝ) + 1) := rfl
      rw [hc] at htri
      linarith

theorem rootBlockTrack_ne_cylinder (T : LevelTree) (v : Vertex T 1) (s : I) (hs : (s : ℝ) < 1)
    (w' : Vertex T 1) (t' : I) (z' : ChildCircle T w') (ht' : (t' : ℝ) < 1) :
    ∀ y₀ : GlobalSelfPlumbing.Space (T.sign 0 (T.children 0 v).1 (T.children 0 v).2),
      CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 y₀ ∈
        FiniteKinkBoundary.boundarySet (T.sign 0 (T.children 0 v).1) →
      (∀ θ, y₀ ≠ (BoundaryPeriodicFamily.coreCircle (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) θ :
        GlobalSelfPlumbing.Space _)) →
      blockIn T 0 (T.children 0 v).1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
          (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (T.children 0 v).1)
            (T.children 0 v).2 y₀)) ≠
        blockIn T 0 (T.children 0 w').1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w').1)
          (t', CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w').1)
            (fun _ => T.kinkCount 1 w') (T.children 0 w').2 (z', GlobalPlumbingCore.normalZero))) := by
  generalize T.children 0 v = c
  generalize T.children 0 w' = c'
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  obtain rfl : u' = u := (rootVertex_unique T u').trans (rootVertex_unique T u).symm
  intro y₀ hb hcore h
  have hp := blockIn_root_injective T u' h
  by_cases hkk : k = k'
  · subst hkk
    obtain ⟨-, hy⟩ := track_injective (T.sign 0 u') _ _ hb
      (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w') k _)
      (block_ne_outerMark (T.sign 0 u') k y₀)
      (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w') k _) s t' hs ht' hp
    rw [explicitAttach_core_eq_block] at hy
    exact hcore _ (CassonDesignRealization.ArbitraryFinite.injective_block _ k hy)
  · have m1 := track_mem_block (T.sign 0 u') k y₀ s
    have m2 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w') k'
      (z', GlobalPlumbingCore.normalZero) t'
    rw [← hp] at m2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryFinite.disjoint_blocks (T.sign 0 u') hkk) m1 m2

/-- **SDR images of root-block boundary points off the core curve lie in `T₃ − C₁₋₂`.** -/
theorem rootBlockTrack_mem (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)
    (y₀ : GlobalSelfPlumbing.Space (T.sign 0 (parentOf T v) (kinkOf T v)))
    (hb : CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v) y₀ ∈
      FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T v)))
    (hcore : ∀ θ, y₀ ≠ (BoundaryPeriodicFamily.coreCircle (T.sign 0 (parentOf T v) (kinkOf T v)) θ :
      GlobalSelfPlumbing.Space _)) :
    blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v) y₀)) ∈
        threeStagePrefix T \ lowSpine T := by
  have ho := block_ne_outerMark (T.sign 0 (parentOf T v)) (kinkOf T v) y₀
  have notRoot : blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v) y₀)) ∉
        rootCore T := by
    intro hm
    obtain ⟨u, c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp hm
    have h' := blockIn_eq_nodeBlock T he
    obtain rfl : u = parentOf T v := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
    have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective h'
    apply (track_props _ _ hb ho s).1 hs
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact ⟨c₀, hcq⟩
  refine ⟨mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨parentOf T v, ⟨_, rfl⟩⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · exact notRoot h
  · obtain ⟨w', c', ⟨c₁, rfl⟩, he⟩ := mem_iUnion.mp h
    have hbd := (root_child_coincidence T _ _ w' _ (blockIn_eq_nodeBlock T he.symm)).1
    exact (track_props _ _ hb ho s).2 hs0 hbd
  · obtain ⟨w', ⟨t', z'⟩, he⟩ := mem_iUnion.mp h
    by_cases ht' : (t' : ℝ) = 1
    · obtain rfl : t' = 1 := Subtype.ext ht'
      apply notRoot
      rw [← he]
      exact mem_iUnion.mpr ⟨parentOf T w', attachCylinder_one T w' z'⟩
    · exact rootBlockTrack_ne_cylinder T v s hs w' t' z' (t_lt_one_of_ne ht') y₀ hb hcore he.symm


/-! ### Local angle formulas and the core-free checks -/

theorem lc_false (ℓ u v : ℝ) :
    BoundaryPeriodicLocal.localCoordinates false (ℓ, u, v) =
      (-ℓ, Real.pi / 2 + u / 2 + BoundaryPeriodicLocal.weight (-ℓ) * v,
        Real.pi / 2 - u / 2 + (1 - BoundaryPeriodicLocal.weight (-ℓ)) * v) := by
  change BoundaryPeriodicLocal.angleMap false (-ℓ, Real.pi / 2 + u / 2, v) = _
  simp only [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant, Bool.false_eq_true, ↓reduceIte]
  ext <;> simp <;> ring

theorem lc_true (ℓ u v : ℝ) :
    BoundaryPeriodicLocal.localCoordinates true (ℓ, u, v) =
      ((BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).1,
        (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).2 -
          BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).1 * v,
        (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).2 +
          (1 - BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).1) * v) := by
  change BoundaryPeriodicLocal.angleMap true ((BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).1,
    (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).2, v) = _
  simp only [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon,
    BoundaryPeriodicLocal.phaseConstant, ↓reduceIte]
  ext <;> simp <;> ring

theorem negBase_fst (ℓ u : ℝ) : (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).1 =
    (BoundaryLocalFlowbox.graph (ℓ + u / 2) - ℓ + u / 2) / 2 := rfl

theorem negBase_snd (ℓ u : ℝ) : (BoundaryPeriodicLocal.negativeBaseMap (ℓ, u)).2 =
    (BoundaryLocalFlowbox.graph (ℓ + u / 2) + ℓ + 3 * u / 2) / 2 := rfl

theorem weight_eq_one {x : ℝ} (h : x ≤ -(gap / 2)) : BoundaryPeriodicLocal.weight x = 1 := by
  have hg := BoundaryPeriodicLocal.gap_pos
  unfold BoundaryPeriodicLocal.weight
  rw [min_eq_left]
  rw [le_max_iff]; right
  rw [le_div_iff₀ hg]; linarith

theorem weight_eq_zero {x : ℝ} (h : gap / 2 ≤ x) : BoundaryPeriodicLocal.weight x = 0 := by
  have hg := BoundaryPeriodicLocal.gap_pos
  unfold BoundaryPeriodicLocal.weight
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le), min_eq_right zero_le_one]

theorem coreFree_pos (c : BoundaryPeriodicLocal.Coordinates)
    (h : Circle.exp c.2.1 ≠ Circle.exp (Real.pi / 2) ∨ Circle.exp c.2.2 ≠ Circle.exp (Real.pi / 2)) :
    CoreFree false c := by
  intro ℓ _ ⟨h1, h2⟩
  rw [lc_false] at h1 h2
  simp only [mul_zero, add_zero, zero_div, sub_zero] at h1 h2
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem neg_core_beta (ℓ : ℝ) :
    (0 < (BoundaryLocalFlowbox.graph ℓ - ℓ) / 2 → (BoundaryLocalFlowbox.graph ℓ + ℓ) / 2 = Real.pi / 2) ∧
    ((BoundaryLocalFlowbox.graph ℓ - ℓ) / 2 < 0 → (BoundaryLocalFlowbox.graph ℓ + ℓ) / 2 = 3 * Real.pi / 2) ∧
    Real.pi / 2 ≤ (BoundaryLocalFlowbox.graph ℓ + ℓ) / 2 ∧
    (BoundaryLocalFlowbox.graph ℓ + ℓ) / 2 ≤ 3 * Real.pi / 2 := by
  have hπ := Real.pi_pos
  by_cases h1 : ℓ ≤ Real.pi / 2
  · have hg := BoundaryLocalFlowbox.graph_left h1
    rw [hg]
    refine ⟨fun _ => by ring, fun h => by linarith, by linarith, by linarith⟩
  · by_cases h2 : ℓ ≤ 3 * Real.pi / 2
    · have hg := BoundaryLocalFlowbox.graph_middle (le_of_not_ge h1) h2
      rw [hg]
      refine ⟨fun h => by linarith, fun h => by linarith, by linarith, by linarith⟩
    · have hg := BoundaryLocalFlowbox.graph_right (le_of_not_ge h2)
      rw [hg]
      refine ⟨fun h => by linarith, fun _ => by ring, by linarith, by linarith⟩

theorem coreFree_neg (c : BoundaryPeriodicLocal.Coordinates)
    (h : ∀ β', Real.pi / 2 ≤ β' → β' ≤ 3 * Real.pi / 2 → (0 < c.1 → β' = Real.pi / 2) →
      (c.1 < 0 → β' = 3 * Real.pi / 2) →
        Circle.exp c.2.1 ≠ Circle.exp β' ∨ Circle.exp c.2.2 ≠ Circle.exp β') :
    CoreFree true c := by
  intro ℓ hσ ⟨h1, h2⟩
  rw [lc_true] at hσ h1 h2
  simp only [mul_zero, sub_zero, add_zero] at h1 h2
  rw [negBase_fst] at hσ
  rw [negBase_snd] at h1 h2
  simp only [zero_div, add_zero, mul_zero] at hσ h1 h2
  obtain ⟨hp, hn, hlo, hhi⟩ := neg_core_beta ℓ
  rcases h _ hlo hhi (fun hc => hp (hσ ▸ hc)) (fun hc => hn (hσ ▸ hc)) with h | h
  · exact h h1
  · exact h h2

/-- Corner region: only the w-angle rotates. Core-free for every `ℓ`. -/
theorem gap_val : gap = 1 / 8 := by norm_num [gap, portRadius, normalRadius]

theorem corner_coreFree (negative : Bool) (u : ℝ) (hu0 : 0 < u) (hu : u < gap) (ℓ ψ : ℝ) :
    CoreFree negative ((BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1,
      (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).2.1,
      (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).2.2 + ψ) := by
  have hπ := Real.two_le_pi
  have hg := gap_val
  cases negative
  · apply coreFree_pos
    left
    simp only [lc_false, mul_zero, add_zero]
    exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm
  · apply coreFree_neg
    intro β' hlo hhi hp hn
    left
    simp only [lc_true, mul_zero, sub_zero, add_zero] at hp hn ⊢
    rw [negBase_fst] at hp hn
    rw [negBase_snd]
    by_cases h1 : ℓ + u / 2 ≤ Real.pi / 2
    · have hgr := BoundaryLocalFlowbox.graph_left h1
      rw [hgr] at hp ⊢
      have : β' = Real.pi / 2 := hp (by linarith)
      subst this
      exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm
    · by_cases h2 : ℓ + u / 2 ≤ 3 * Real.pi / 2
      · have hgr := BoundaryLocalFlowbox.graph_middle (le_of_not_ge h1) h2
        rw [hgr] at hp ⊢
        have : β' = Real.pi / 2 := hp (by linarith)
        subst this
        exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm
      · have hgr := BoundaryLocalFlowbox.graph_right (le_of_not_ge h2)
        rw [hgr] at hp hn ⊢
        exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm

/-- Port collars: the periodic family is core-free there. -/
theorem collar_coreFree (negative : Bool) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ gap) (ℓ ψ : ℝ)
    (hℓ : ℓ ≤ (if negative then Real.pi / 2 - gap / 2 else -(gap / 2)) ∨ faceLongitudinal negative ≤ ℓ) :
    CoreFree negative (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ)) := by
  have hπ := Real.two_le_pi
  have hg := gap_val
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte, faceLongitudinal] at hℓ
    apply coreFree_pos
    rw [lc_false]
    rcases hℓ with h | h
    · left
      rw [weight_eq_zero (by linarith), zero_mul, add_zero]
      exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm
    · right
      rw [weight_eq_one (by linarith), sub_self, zero_mul, add_zero]
      exact exp_ne_of_sub _ _ (by linarith) (by linarith)
  · simp only [↓reduceIte, faceLongitudinal] at hℓ
    apply coreFree_neg
    intro β' hlo hhi hp hn
    rw [lc_true] at hp hn ⊢
    simp only at hp hn ⊢
    rw [negBase_fst] at hp hn ⊢
    rw [negBase_snd]
    rcases hℓ with h | h
    · have h1 : ℓ + u / 2 ≤ Real.pi / 2 := by linarith
      have hgr := BoundaryLocalFlowbox.graph_left h1
      rw [hgr] at hp ⊢
      have : β' = Real.pi / 2 := hp (by linarith)
      subst this
      left
      rw [weight_eq_zero (by linarith), zero_mul, sub_zero]
      exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm
    · have h1 : 3 * Real.pi / 2 ≤ ℓ + u / 2 := by linarith
      have hgr := BoundaryLocalFlowbox.graph_right h1
      rw [hgr] at hp hn ⊢
      have : β' = 3 * Real.pi / 2 := hn (by linarith)
      subst this
      right
      rw [weight_eq_one (by linarith), sub_self, zero_mul, add_zero]
      exact (exp_ne_of_sub _ _ (by linarith) (by linarith)).symm


/-! ### Transport parameters -/

/-- Local longitudinal parameter where the w-rotation region starts (`σ = gap/2`). -/
def cornerLongitudinal (negative : Bool) : ℝ :=
  if negative then Real.pi / 2 - gap / 2 else -(gap / 2)

def cornerLocalTime (negative : Bool) : ℝ :=
  (cornerLongitudinal negative - BoundaryPeriodicLocal.leftParameter negative) /
    (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative)

theorem width_lr (negative : Bool) :
    0 < BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative := by
  have hg := BoundaryPeriodicLocal.gap_pos
  have hπ := Real.pi_pos
  cases negative <;> simp [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter] <;>
    linarith

theorem longitudinal_apply (negative : Bool) (x : I) :
    BoundaryPeriodicLocal.longitudinal negative x = BoundaryPeriodicLocal.leftParameter negative +
      (x : ℝ) * (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative) := by
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring']
  ring

theorem cornerLocalTime_bounds (negative : Bool) :
    0 ≤ cornerLocalTime negative ∧ cornerLocalTime negative ≤ faceLocalTime negative ∧
      faceLocalTime negative ≤ 1 := by
  have hw := width_lr negative
  have hg := BoundaryPeriodicLocal.gap_pos
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, (faceLocalTime_mem negative).2⟩
  · apply div_nonneg _ hw.le
    cases negative <;> simp [cornerLongitudinal, BoundaryPeriodicLocal.leftParameter] <;> linarith
  · apply div_le_div_of_nonneg_right _ hw.le
    cases negative <;> simp [cornerLongitudinal, faceLongitudinal] <;> linarith

theorem cornerLocalTime_lt (negative : Bool) : cornerLocalTime negative < faceLocalTime negative := by
  have hw := width_lr negative
  have hg := BoundaryPeriodicLocal.gap_pos
  have hπ := Real.pi_pos
  apply div_lt_div_of_pos_right _ hw
  cases negative <;> simp [cornerLongitudinal, faceLongitudinal] <;> linarith

/-- The value of `τ` at which the transport switches to the w-rotation family. -/
def switchTime (negative : Bool) : ℝ := 1 - (faceLocalTime negative - cornerLocalTime negative) / 2

theorem switchTime_bounds (negative : Bool) : 1 / 2 ≤ switchTime negative ∧ switchTime negative ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := cornerLocalTime_bounds negative
  constructor <;> simp only [switchTime] <;> linarith

/-- The periodic-family arc from the face-B crossing, through the outside half, to the corner start:
each point has a port-collar local form or an interior outside form. -/
theorem garc_cases (negative : Bool) (x : ℝ) (hx₀ : faceLocalTime negative / 2 ≤ x)
    (hx₁ : x ≤ 1 + cornerLocalTime negative / 2) :
    (∃ ℓ : ℝ, (ℓ ≤ cornerLongitudinal negative ∨ faceLongitudinal negative ≤ ℓ) ∧
      ∀ q : BoundaryPeriodicFamily.Transverse, ∃ hc,
        ((BoundaryPeriodicFamily.periodicFamily negative ((x : loopCircle), q) :
          GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) =
          anglePoint negative (BoundaryPeriodicLocal.localCoordinates negative (ℓ, (q.1 : ℝ), q.2)) hc) ∨
    (∃ t₀ : I, (t₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ ∀ q : BoundaryPeriodicFamily.Transverse,
        ((BoundaryPeriodicFamily.periodicFamily negative ((x : loopCircle), q) :
          GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) =
          GlobalSelfPlumbing.outsideInclusion negative (BoundaryPeriodicFamily.outsidePoint negative t₀ q)) := by
  obtain ⟨hA0, hAB, hB1⟩ := cornerLocalTime_bounds negative
  have hw := width_lr negative
  by_cases h1 : x ≤ 1 / 2
  · left
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨BoundaryPeriodicLocal.longitudinal negative ⟨2 * x, by constructor <;> linarith⟩, Or.inr ?_,
      fun q => ⟨_, periodicFamily_local_eq negative ⟨x, hxI⟩ h1 q⟩⟩
    rw [longitudinal_apply]
    change faceLongitudinal negative ≤ _ + 2 * x * _
    have hf : faceLongitudinal negative = BoundaryPeriodicLocal.leftParameter negative +
        faceLocalTime negative * (BoundaryPeriodicLocal.rightParameter negative -
          BoundaryPeriodicLocal.leftParameter negative) := by
      unfold faceLocalTime; field_simp; ring
    rw [hf]
    nlinarith
  · by_cases h2 : x < 1
    · right
      refine ⟨⟨2 - 2 * x, by constructor <;> linarith⟩, ⟨by change 0 < 2 - 2 * x; linarith,
        by change 2 - 2 * x < 1; linarith⟩, fun q => ?_⟩
      have := periodicFamily_outside_eq negative ⟨x, by constructor <;> linarith⟩ (by
        change 1 / 2 ≤ x; linarith) q
      exact this
    · left
      have hy : x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hy2 : ((⟨x - 1, hy⟩ : I) : ℝ) ≤ 1 / 2 := by change x - 1 ≤ 1 / 2; linarith
      have hcoe : ((x : ℝ) : loopCircle) = (((⟨x - 1, hy⟩ : I) : ℝ) : loopCircle) := by
        change ((x : ℝ) : loopCircle) = ((x - 1 : ℝ) : loopCircle)
        have := AddCircle.coe_add_period (1 : ℝ) (x - 1)
        rw [sub_add_cancel] at this
        exact this
      refine ⟨BoundaryPeriodicLocal.longitudinal negative ⟨2 * (x - 1), by constructor <;> linarith⟩,
        Or.inl ?_, fun q => ⟨_, by rw [hcoe]; exact periodicFamily_local_eq negative ⟨x - 1, hy⟩ hy2 q⟩⟩
      rw [longitudinal_apply]
      change _ + 2 * (x - 1) * _ ≤ cornerLongitudinal negative
      have hc : cornerLongitudinal negative = BoundaryPeriodicLocal.leftParameter negative +
          cornerLocalTime negative * (BoundaryPeriodicLocal.rightParameter negative -
            BoundaryPeriodicLocal.leftParameter negative) := by
        unfold cornerLocalTime; field_simp; ring
      rw [hc]
      nlinarith


/-! ### The transport family in one plumbing -/

/-- The offset transverse with normal angle parameter `ψ`. -/
def offsetQ (u : ℝ) (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (ψ : ℝ) :
    BoundaryPeriodicFamily.Transverse := (⟨u, hu⟩, ψ)

/-- The periodic-family arc, with normal parameter `2πφ`. -/
def garcPoint (negative : Bool) (u : ℝ) (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width)
    (τ φ : ℝ) : GlobalSelfPlumbing.Space negative :=
  ((BoundaryPeriodicFamily.periodicFamily negative
    (((faceLocalTime negative / 2 + τ : ℝ) : loopCircle), offsetQ u hu (2 * Real.pi * φ)) :
      GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative)

theorem continuous_garcPoint (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) :
    Continuous fun p : ℝ × ℝ => garcPoint negative u hu p.1 p.2 := by
  unfold garcPoint offsetQ
  apply continuous_subtype_val.comp
  apply (BoundaryPeriodicFamily.periodicFamily negative).continuous.comp
  refine ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_fst)).prodMk ?_
  exact continuous_const.prodMk (continuous_const.mul continuous_snd)

theorem u_gap {u : ℝ} (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) :
    |u| < gap :=
  abs_lt.mpr ⟨by linarith [hu.1, BoundaryPeriodicFamily.width_lt_local],
    by linarith [hu.2, BoundaryPeriodicFamily.width_lt_local]⟩

/-- The corner local parameter at transport time `τ`. -/
def cornerEll (negative : Bool) (τ : ℝ) : ℝ :=
  BoundaryPeriodicLocal.longitudinal negative
    (Set.projIcc (0 : ℝ) 1 zero_le_one (cornerLocalTime negative + 2 * (τ - switchTime negative)))

/-- The corner coordinates: only the w-angle rotates, by `2πφ`. -/
def cornerCoords (negative : Bool) (u τ φ : ℝ) : BoundaryPeriodicLocal.Coordinates :=
  ((BoundaryPeriodicLocal.localCoordinates negative (cornerEll negative τ, u, 0)).1,
    (BoundaryPeriodicLocal.localCoordinates negative (cornerEll negative τ, u, 0)).2.1,
    (BoundaryPeriodicLocal.localCoordinates negative (cornerEll negative τ, u, 0)).2.2 + 2 * Real.pi * φ)

theorem cornerCoords_mem (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (τ φ : ℝ) :
    (cornerCoords negative u τ φ).1 ∈ Icc (-gap) gap :=
  BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
    (BoundaryPeriodicLocal.longitudinal_mem negative _) (u_gap hu)

/-- The corner region point. -/
def cornerPoint (negative : Bool) (u : ℝ) (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width)
    (τ φ : ℝ) : GlobalSelfPlumbing.Space negative :=
  anglePoint negative (cornerCoords negative u τ φ) (cornerCoords_mem negative u hu τ φ)

theorem continuous_anglePoint_comp {X : Type*} [TopologicalSpace X] (negative : Bool)
    (c : X → BoundaryPeriodicLocal.Coordinates) (hc : Continuous c) (hmem : ∀ x, (c x).1 ∈ Icc (-gap) gap) :
    Continuous fun x => anglePoint negative (c x) (hmem x) := by
  unfold anglePoint
  apply continuous_subtype_val.comp
  apply (GlobalPlumbingBoundaryLoop.continuous_localBoundaryMap negative).comp
  exact (BoundaryPeriodicLocal.continuous_polarMap.comp hc).subtype_mk _

theorem continuous_cornerEll (negative : Bool) : Continuous (cornerEll negative) := by
  unfold cornerEll
  have : Continuous (BoundaryPeriodicLocal.longitudinal negative) := by
    unfold BoundaryPeriodicLocal.longitudinal
    fun_prop
  exact this.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul
    (continuous_id.sub continuous_const))))

theorem continuous_cornerPoint (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) :
    Continuous fun p : ℝ × ℝ => cornerPoint negative u hu p.1 p.2 := by
  have hl : Continuous fun p : ℝ × ℝ => BoundaryPeriodicLocal.localCoordinates negative
      (cornerEll negative p.1, u, 0) :=
    (BoundaryPeriodicLocal.localCoordinates negative).continuous.comp
      (((continuous_cornerEll negative).comp continuous_fst).prodMk continuous_const)
  have hc : Continuous fun p : ℝ × ℝ => cornerCoords negative u p.1 p.2 :=
    (continuous_fst.comp hl).prodMk ((continuous_fst.comp (continuous_snd.comp hl)).prodMk
      ((continuous_snd.comp (continuous_snd.comp hl)).add (continuous_const.mul continuous_snd)))
  exact continuous_anglePoint_comp negative (fun p : ℝ × ℝ => cornerCoords negative u p.1 p.2) hc
    (fun p => cornerCoords_mem negative u hu p.1 p.2)


theorem lc_weight_zero (negative : Bool) (ℓ u ψ : ℝ)
    (hw : BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1 = 0) :
    BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ) =
      ((BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1,
        (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).2.1,
        (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).2.2 + ψ) := by
  cases negative
  · rw [lc_false] at hw ⊢
    rw [lc_false]
    simp only at hw
    rw [hw]
    ext <;> simp
  · rw [lc_true] at hw ⊢
    rw [lc_true]
    simp only at hw
    rw [hw]
    ext <;> simp

theorem projIcc_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx⟩ := Set.projIcc_of_mem _ hx

theorem cornerEll_switch (negative : Bool) :
    cornerEll negative (switchTime negative) = cornerLongitudinal negative := by
  obtain ⟨h0, h1, h2⟩ := cornerLocalTime_bounds negative
  unfold cornerEll
  rw [sub_self, mul_zero, add_zero, projIcc_eq ⟨h0, by linarith⟩, longitudinal_apply]
  change _ + cornerLocalTime negative * _ = _
  unfold cornerLocalTime
  have hw := width_lr negative
  field_simp
  ring

theorem cornerEll_one (negative : Bool) : cornerEll negative 1 = faceLongitudinal negative := by
  obtain ⟨h0, h1, h2⟩ := cornerLocalTime_bounds negative
  unfold cornerEll
  have he : cornerLocalTime negative + 2 * (1 - switchTime negative) = faceLocalTime negative := by
    unfold switchTime; ring
  rw [he, projIcc_eq ⟨by linarith, h2⟩, longitudinal_apply]
  change _ + faceLocalTime negative * _ = _
  unfold faceLocalTime
  have hw := width_lr negative
  field_simp
  ring

theorem corner_weight_zero (negative : Bool) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ gap) :
    BoundaryPeriodicLocal.weight
      (BoundaryPeriodicLocal.localCoordinates negative (cornerLongitudinal negative, u, 0)).1 = 0 := by
  apply weight_eq_zero
  cases negative
  · rw [lc_false]; simp [cornerLongitudinal]
  · rw [lc_true]
    simp only
    rw [negBase_fst]
    have h1 : cornerLongitudinal true + u / 2 ≤ Real.pi / 2 := by
      simp only [cornerLongitudinal, ↓reduceIte]; linarith
    rw [BoundaryLocalFlowbox.graph_left h1]
    simp only [cornerLongitudinal, ↓reduceIte]
    linarith

theorem faceLocalTime_half (negative : Bool) : faceLocalTime negative / 2 ∈ Icc (0 : ℝ) 1 := by
  have := faceLocalTime_mem negative
  constructor <;> linarith [this.1, this.2]

theorem cornerLocalTime_half (negative : Bool) : cornerLocalTime negative / 2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2⟩ := cornerLocalTime_bounds negative
  constructor <;> linarith

theorem garc_switch (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u) (φ : ℝ) :
    garcPoint negative u hu (switchTime negative) φ = cornerPoint negative u hu (switchTime negative) φ := by
  obtain ⟨h0, h1, h2⟩ := cornerLocalTime_bounds negative
  have hcoe : ((faceLocalTime negative / 2 + switchTime negative : ℝ) : loopCircle) =
      (((⟨cornerLocalTime negative / 2, cornerLocalTime_half negative⟩ : I) : ℝ) : loopCircle) := by
    change _ = ((cornerLocalTime negative / 2 : ℝ) : loopCircle)
    have he : faceLocalTime negative / 2 + switchTime negative = cornerLocalTime negative / 2 + 1 := by
      unfold switchTime; ring
    rw [he]
    exact AddCircle.coe_add_period (1 : ℝ) _
  unfold garcPoint
  rw [hcoe, periodicFamily_local_eq negative _ (by change cornerLocalTime negative / 2 ≤ 1 / 2; linarith)]
  unfold cornerPoint
  have hl : BoundaryPeriodicLocal.longitudinal negative
      ⟨2 * ((⟨cornerLocalTime negative / 2, cornerLocalTime_half negative⟩ : I) : ℝ),
        two_mul_mem _ (by change cornerLocalTime negative / 2 ≤ 1 / 2; linarith)⟩ =
      cornerLongitudinal negative := by
    rw [longitudinal_apply]
    change _ + 2 * (cornerLocalTime negative / 2) * _ = _
    unfold cornerLocalTime
    have hw := width_lr negative
    field_simp
    ring
  have hcw := lc_weight_zero negative (cornerLongitudinal negative) u (2 * Real.pi * φ)
    (corner_weight_zero negative u hu0 (le_of_lt (lt_of_le_of_lt (le_abs_self u) (u_gap hu))))
  apply anglePoint_congr
  · simp only [offsetQ, hl, hcw, cornerCoords, cornerEll_switch]
  · simp only [offsetQ, hl, hcw, cornerCoords, cornerEll_switch]
  · simp only [offsetQ, hl, hcw, cornerCoords, cornerEll_switch]


/-- The transport family: the periodic-family arc, then the corner w-rotations. -/
def transportFun (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (p : I × ℝ) :
    GlobalSelfPlumbing.Space negative :=
  if (p.1 : ℝ) ≤ switchTime negative then garcPoint negative u hu p.1 p.2
  else cornerPoint negative u hu p.1 p.2

theorem continuous_transportFun (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u) :
    Continuous (transportFun negative u hu) := by
  have hτ : Continuous fun p : I × ℝ => ((p.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
  have hf : Continuous fun p : I × ℝ => garcPoint negative u hu ((p.1 : I) : ℝ) p.2 := by
    unfold garcPoint offsetQ
    apply continuous_subtype_val.comp
    apply (BoundaryPeriodicFamily.periodicFamily negative).continuous.comp
    refine ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add hτ)).prodMk ?_
    exact continuous_const.prodMk (continuous_const.mul continuous_snd)
  have hg : Continuous fun p : I × ℝ => cornerPoint negative u hu ((p.1 : I) : ℝ) p.2 := by
    have hl : Continuous fun p : I × ℝ => BoundaryPeriodicLocal.localCoordinates negative
        (cornerEll negative ((p.1 : I) : ℝ), u, 0) :=
      (BoundaryPeriodicLocal.localCoordinates negative).continuous.comp
        (((continuous_cornerEll negative).comp hτ).prodMk continuous_const)
    have hc : Continuous fun p : I × ℝ => cornerCoords negative u ((p.1 : I) : ℝ) p.2 :=
      (continuous_fst.comp hl).prodMk ((continuous_fst.comp (continuous_snd.comp hl)).prodMk
        ((continuous_snd.comp (continuous_snd.comp hl)).add (continuous_const.mul continuous_snd)))
    exact continuous_anglePoint_comp negative (fun p : I × ℝ => cornerCoords negative u ((p.1 : I) : ℝ) p.2)
      hc (fun p => cornerCoords_mem negative u hu _ p.2)
  have key : ∀ p : I × ℝ, ((p.1 : I) : ℝ) = switchTime negative →
      garcPoint negative u hu ((p.1 : I) : ℝ) p.2 = cornerPoint negative u hu ((p.1 : I) : ℝ) p.2 := by
    intro p hp
    rw [hp]
    exact garc_switch negative u hu hu0 p.2
  unfold transportFun
  exact Continuous.if_le hf hg hτ continuous_const key

theorem exp_add_two_pi_int (x : ℝ) (m : ℤ) : Circle.exp (x + m * (2 * Real.pi)) = Circle.exp x :=
  Circle.exp_eq_exp.mpr ⟨m, rfl⟩

theorem cornerPoint_periodic (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (τ φ : ℝ) :
    cornerPoint negative u hu τ (φ + 1) = cornerPoint negative u hu τ φ := by
  unfold cornerPoint
  apply anglePoint_congr
  · rfl
  · rfl
  · change Circle.exp (_ + 2 * Real.pi * (φ + 1)) = Circle.exp (_ + 2 * Real.pi * φ)
    have := exp_add_two_pi_int ((BoundaryPeriodicLocal.localCoordinates negative (cornerEll negative τ, u, 0)).2.2 +
      2 * Real.pi * φ) 1
    rw [← this]
    congr 1
    push_cast
    ring

/-- In a port collar the weight is `0` or `1`. -/
theorem collar_weight (negative : Bool) (u : ℝ) (hu0 : 0 < u) (hu : u ≤ gap) (ℓ : ℝ)
    (hℓ : ℓ ≤ cornerLongitudinal negative ∨ faceLongitudinal negative ≤ ℓ) :
    BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1 = 0 ∨
      BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1 = 1 := by
  have hπ := Real.pi_pos
  have hg := BoundaryPeriodicLocal.gap_pos
  cases negative
  · rw [lc_false]
    simp only [cornerLongitudinal, faceLongitudinal, Bool.false_eq_true, ↓reduceIte] at hℓ ⊢
    rcases hℓ with h | h
    · left; exact weight_eq_zero (by linarith)
    · right; exact weight_eq_one (by linarith)
  · rw [lc_true]
    simp only [cornerLongitudinal, faceLongitudinal, ↓reduceIte] at hℓ ⊢
    rw [negBase_fst]
    rcases hℓ with h | h
    · left
      rw [BoundaryLocalFlowbox.graph_left (by linarith)]
      exact weight_eq_zero (by linarith)
    · right
      rw [BoundaryLocalFlowbox.graph_right (by linarith)]
      exact weight_eq_one (by linarith)

theorem lc_shift (negative : Bool) (ℓ u ψ : ℝ) :
    BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ + 2 * Real.pi) =
      ((BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ)).1,
        (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ)).2.1 +
          BoundaryPeriodicLocal.epsilon negative *
            BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1 *
              (2 * Real.pi),
        (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, ψ)).2.2 +
          (1 - BoundaryPeriodicLocal.weight (BoundaryPeriodicLocal.localCoordinates negative (ℓ, u, 0)).1) *
            (2 * Real.pi)) := by
  cases negative
  · simp only [lc_false, BoundaryPeriodicLocal.epsilon, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp <;> ring
  · simp only [lc_true, BoundaryPeriodicLocal.epsilon, ↓reduceIte]
    ext <;> simp <;> ring

theorem garc_periodic (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u) (τ φ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ switchTime negative) :
    garcPoint negative u hu τ (φ + 1) = garcPoint negative u hu τ φ := by
  have hx₁ : faceLocalTime negative / 2 + τ ≤ 1 + cornerLocalTime negative / 2 := by
    unfold switchTime at hτ; linarith
  unfold garcPoint
  rcases garc_cases negative _ (by linarith) hx₁ with ⟨ℓ, hℓ, hrep⟩ | ⟨t₀, -, hrep⟩
  · obtain ⟨hc1, e1⟩ := hrep (offsetQ u hu (2 * Real.pi * (φ + 1)))
    obtain ⟨hc2, e2⟩ := hrep (offsetQ u hu (2 * Real.pi * φ))
    rw [e1, e2]
    have hsh := lc_shift negative ℓ u (2 * Real.pi * φ)
    have hψ : 2 * Real.pi * (φ + 1) = 2 * Real.pi * φ + 2 * Real.pi := by ring
    simp only [offsetQ] at hc1 ⊢
    apply anglePoint_congr
    · rw [hψ, hsh]
    · rw [hψ, hsh]
      rcases collar_weight negative u hu0 (le_of_lt (lt_of_le_of_lt (le_abs_self u) (u_gap hu))) ℓ hℓ with
        hw | hw <;> rw [hw]
      · simp
      · cases negative
        · simpa [BoundaryPeriodicLocal.epsilon] using exp_add_two_pi_int _ 1
        · simpa [BoundaryPeriodicLocal.epsilon] using exp_add_two_pi_int _ (-1)
    · rw [hψ, hsh]
      rcases collar_weight negative u hu0 (le_of_lt (lt_of_le_of_lt (le_abs_self u) (u_gap hu))) ℓ hℓ with
        hw | hw <;> rw [hw]
      · simpa using exp_add_two_pi_int _ 1
      · simp
  · rw [hrep, hrep]
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t₀ u
        (2 * Real.pi * (φ + 1))) : Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t₀ u (2 * Real.pi * φ)) : Plane)
    congr 2
    rw [← exp_add_two_pi_int (BoundaryPeriodicFamily.normalAngle negative t₀ u (2 * Real.pi * φ)) 1]
    congr 1
    simp only [BoundaryPeriodicFamily.normalAngle]
    push_cast
    ring

theorem transportFun_periodic (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u) (τ : I) :
    Function.Periodic (fun φ => transportFun negative u hu (τ, φ)) 1 := by
  intro φ
  simp only [transportFun]
  split_ifs with h
  · exact garc_periodic negative u hu hu0 τ φ τ.2.1 h
  · exact cornerPoint_periodic negative u hu τ φ


/-! ### Every transport point is a boundary point off the core curve -/

theorem anglePatch_boundary (negative : Bool) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) :
    anglePatch negative c hc ∈ GlobalPlumbingBoundaryDefs.localBoundary negative :=
  (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative (BoundaryPeriodicLocal.physicalPoint c hc)).2

theorem block_anglePoint_boundary (sign : Fin n → Bool) (k : Fin n) (c : BoundaryPeriodicLocal.Coordinates)
    (hc : c.1 ∈ Icc (-gap) gap) :
    CassonDesignRealization.ArbitraryFinite.block sign k (anglePoint (sign k) c hc) ∈
      FiniteKinkBoundary.boundarySet sign :=
  (FiniteKinkBoundary.localInclusion_mem_iff sign k _).mpr (anglePatch_boundary (sign k) c hc)

theorem block_outsidePoint_boundary (sign : Fin n → Bool) (k : Fin n) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) :
    CassonDesignRealization.ArbitraryFinite.block sign k (GlobalSelfPlumbing.outsideInclusion (sign k)
      (BoundaryPeriodicFamily.outsidePoint (sign k) t q)) ∈ FiniteKinkBoundary.boundarySet sign := by
  rw [CassonDesignRealization.ArbitraryFinite.block_outside, FiniteKinkBoundary.outsideInclusion_mem_iff,
    FiniteKinkBoundary.outsideBoundary_iff]
  right
  change ‖normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle (sign k) t q.1 q.2) : Plane)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg normalRadius_pos.le]

theorem transport_good (sign : Fin n → Bool) (k : Fin n) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u)
    (hut : 3 / 2 * u ≤ ExplicitPeriodicTube.radius (sign k)) (p : I × ℝ) :
    CassonDesignRealization.ArbitraryFinite.block sign k (transportFun (sign k) u hu p) ∈
        FiniteKinkBoundary.boundarySet sign ∧
      ∀ θ, transportFun (sign k) u hu p ≠
        (BoundaryPeriodicFamily.coreCircle (sign k) θ : GlobalSelfPlumbing.Space (sign k)) := by
  have hug : u ≤ gap := le_of_lt (lt_of_le_of_lt (le_abs_self u) (u_gap hu))
  unfold transportFun
  split_ifs with h
  · have hx₁ : faceLocalTime (sign k) / 2 + (p.1 : ℝ) ≤ 1 + cornerLocalTime (sign k) / 2 := by
      unfold switchTime at h; linarith
    unfold garcPoint
    rcases garc_cases (sign k) _ (by linarith [p.1.2.1]) hx₁ with ⟨ℓ, hℓ, hrep⟩ | ⟨t₀, ht₀, hrep⟩
    · obtain ⟨hc, e⟩ := hrep (offsetQ u hu (2 * Real.pi * p.2))
      rw [e]
      refine ⟨block_anglePoint_boundary sign k _ hc, anglePoint_ne_core (sign k) _ hc ?_⟩
      exact collar_coreFree (sign k) u hu0 hug ℓ _ hℓ
    · rw [hrep]
      exact ⟨block_outsidePoint_boundary sign k t₀ _,
        outsideG_ne_core (sign k) t₀ ht₀ (offsetQ u hu (2 * Real.pi * p.2)) hu0 hut⟩
  · unfold cornerPoint
    refine ⟨block_anglePoint_boundary sign k _ _, anglePoint_ne_core (sign k) _ _ ?_⟩
    exact corner_coreFree (sign k) u hu0 (lt_of_le_of_lt (le_abs_self u) (u_gap hu)) _ _

/-! ### Endpoints and track -/

theorem anglePoint_face (negative : Bool) (a : ℝ × ℝ) (hc : (-(gap / 2), a.1, a.2).1 ∈ Icc (-gap) gap) :
    anglePoint negative (-(gap / 2), a.1, a.2) hc =
      GlobalSelfPlumbing.localInclusion negative (facePatch negative a) := by
  rw [anglePoint_eq_local]
  congr 1
  unfold anglePatch facePatch
  change (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm _ = _
  congr 1
  exact Subtype.ext (polarMap_face a)

theorem faceShear_add (negative : Bool) (u ψ : ℝ) :
    faceShear negative u ψ = faceShear negative u 0 + (BoundaryPeriodicLocal.epsilon negative * ψ, 0) := by
  cases negative <;> simp [faceShear, BoundaryPeriodicLocal.epsilon] <;> ring

theorem transport_zero (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (hu0 : 0 < u) (φ : ℝ) :
    transportFun negative u hu (0, φ) = GlobalSelfPlumbing.localInclusion negative (facePatch negative
      (facePuncture negative + faceShear negative u 0 +
        (BoundaryPeriodicLocal.epsilon negative * (2 * Real.pi * φ), 0))) := by
  have hs := (switchTime_bounds negative).1
  have h0 : (((0 : I) : ℝ)) ≤ switchTime negative := by change (0 : ℝ) ≤ switchTime negative; linarith
  unfold transportFun
  simp only [h0, ↓reduceIte]
  unfold garcPoint
  have hB := faceLocalTime_half negative
  have hcoe : ((faceLocalTime negative / 2 + ((0 : I) : ℝ) : ℝ) : loopCircle) =
      (((⟨faceLocalTime negative / 2, hB⟩ : I) : ℝ) : loopCircle) := by
    simp
  have hle : ((⟨faceLocalTime negative / 2, hB⟩ : I) : ℝ) ≤ 1 / 2 := by
    change faceLocalTime negative / 2 ≤ 1 / 2; linarith [(faceLocalTime_mem negative).2]
  rw [hcoe, periodicFamily_local_eq negative _ hle]
  have hl : BoundaryPeriodicLocal.longitudinal negative
      ⟨2 * ((⟨faceLocalTime negative / 2, hB⟩ : I) : ℝ), two_mul_mem _ hle⟩ = faceLongitudinal negative := by
    rw [← longitudinal_faceLocalTime]
    congr 1
    apply Subtype.ext
    change 2 * (faceLocalTime negative / 2) = faceLocalTime negative
    ring
  have hlc := localCoordinates_face negative u (2 * Real.pi * φ) (abs_lt.mp (u_gap hu)).1
  rw [← anglePoint_face]
  · apply anglePoint_congr
    · simp only [offsetQ, hl, hlc]
    · simp only [offsetQ, hl, hlc, Prod.fst_add]
      rw [faceShear_add negative u (2 * Real.pi * φ)]
      simp only [Prod.fst_add, add_assoc]
    · simp only [offsetQ, hl, hlc, Prod.snd_add]
      rw [faceShear_add negative u (2 * Real.pi * φ)]
      simp only [Prod.snd_add, add_zero, add_assoc]
  · simp only
    constructor <;> linarith [BoundaryPeriodicLocal.gap_pos]


theorem switchTime_lt_one (negative : Bool) : switchTime negative < 1 := by
  have := cornerLocalTime_lt negative
  unfold switchTime; linarith

theorem transport_one (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (φ : ℝ) :
    transportFun negative u hu (1, φ) = GlobalSelfPlumbing.localInclusion negative (facePatch negative
      (facePuncture negative + faceShear negative u 0 + (0, 2 * Real.pi * φ))) := by
  have h1 : ¬ (((1 : I) : ℝ)) ≤ switchTime negative := by
    change ¬ (1 : ℝ) ≤ switchTime negative; linarith [switchTime_lt_one negative]
  unfold transportFun
  simp only [h1, ↓reduceIte]
  unfold cornerPoint
  have hlc := localCoordinates_face negative u 0 (abs_lt.mp (u_gap hu)).1
  rw [← anglePoint_face]
  · apply anglePoint_congr
    · simp only [cornerCoords, Set.Icc.coe_one, cornerEll_one, hlc]
    · simp only [cornerCoords, Set.Icc.coe_one, cornerEll_one, hlc, Prod.fst_add, add_zero]
    · simp only [cornerCoords, Set.Icc.coe_one, cornerEll_one, hlc, Prod.snd_add]
  · simp only
    constructor <;> linarith [BoundaryPeriodicLocal.gap_pos]

theorem transport_track (negative : Bool) (u : ℝ)
    (hu : u ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width) (τ : I) :
    transportFun negative u hu (τ, 0) =
      ((BoundaryPeriodicFamily.periodicFamily negative
        (((faceLocalTime negative / 2 + (τ : ℝ) : ℝ) : loopCircle), offsetQ u hu 0) :
          GlobalPlumbingBoundaryDefs.BoundarySpace negative) : GlobalSelfPlumbing.Space negative) := by
  unfold transportFun
  split_ifs with h
  · unfold garcPoint
    rw [mul_zero]
  · obtain ⟨hA0, hAB, hB1⟩ := cornerLocalTime_bounds negative
    have hτ : switchTime negative < (τ : ℝ) := lt_of_not_ge h
    have hy : faceLocalTime negative / 2 + (τ : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := by
      unfold switchTime at hτ
      constructor <;> linarith [τ.2.2]
    have hy2 : ((⟨faceLocalTime negative / 2 + (τ : ℝ) - 1, hy⟩ : I) : ℝ) ≤ 1 / 2 := by
      change faceLocalTime negative / 2 + (τ : ℝ) - 1 ≤ 1 / 2; linarith [τ.2.2]
    have hcoe : ((faceLocalTime negative / 2 + (τ : ℝ) : ℝ) : loopCircle) =
        (((⟨faceLocalTime negative / 2 + (τ : ℝ) - 1, hy⟩ : I) : ℝ) : loopCircle) := by
      change _ = ((faceLocalTime negative / 2 + (τ : ℝ) - 1 : ℝ) : loopCircle)
      have := AddCircle.coe_add_period (1 : ℝ) (faceLocalTime negative / 2 + (τ : ℝ) - 1)
      rw [sub_add_cancel] at this
      exact this
    rw [hcoe, periodicFamily_local_eq negative _ hy2]
    unfold cornerPoint
    have hell : cornerEll negative (τ : ℝ) = BoundaryPeriodicLocal.longitudinal negative
        ⟨2 * ((⟨faceLocalTime negative / 2 + (τ : ℝ) - 1, hy⟩ : I) : ℝ), two_mul_mem _ hy2⟩ := by
      unfold cornerEll
      congr 1
      have he : cornerLocalTime negative + 2 * ((τ : ℝ) - switchTime negative) =
          2 * (faceLocalTime negative / 2 + (τ : ℝ) - 1) := by unfold switchTime; ring
      rw [he, projIcc_eq]
    apply anglePoint_congr
    · simp only [cornerCoords, hell, offsetQ]
    · simp only [cornerCoords, hell, offsetQ]
    · simp only [cornerCoords, hell, offsetQ, mul_zero, add_zero]


/-! ### Assembly in the actual quotient -/

theorem tubeScale_eq (T : LevelTree) (v : Vertex T 1) :
    tubeScale T v = ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / 2 := by
  simp only [tubeScale, meridianRadius]
  field_simp

theorem tubeScale_width (T : LevelTree) (v : Vertex T 1) :
    tubeScale T v ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width := by
  have h0 := tubeScale_pos T v
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt (T.sign 0 (parentOf T v)) (kinkOf T v)
  have h2 := ExplicitProtectedTube.radius_lt_width (T.sign 0 (parentOf T v) (kinkOf T v))
  rw [tubeScale_eq] at h0 ⊢
  constructor <;> linarith

theorem tubeScale_tube (T : LevelTree) (v : Vertex T 1) :
    3 / 2 * tubeScale T v ≤ ExplicitPeriodicTube.radius (T.sign 0 (parentOf T v) (kinkOf T v)) := by
  have h0 := ExplicitFiniteGeneratorTubes.radius_pos (T.sign 0 (parentOf T v)) (kinkOf T v)
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt (T.sign 0 (parentOf T v)) (kinkOf T v)
  have h2 := ExplicitProtectedTube.radius_lt (T.sign 0 (parentOf T v) (kinkOf T v))
  rw [tubeScale_eq]
  linarith

theorem longitude_block (T : LevelTree) (v : Vertex T 1) (τ : I) :
    CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v) (kinkOf T v)
        ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
          (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)) + ((τ : ℝ) : loopCircle)), longitudeNormal) =
      CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
        ((BoundaryPeriodicFamily.periodicFamily (T.sign 0 (parentOf T v) (kinkOf T v))
          (((faceLocalTime (T.sign 0 (parentOf T v) (kinkOf T v)) / 2 + (τ : ℝ) : ℝ) : loopCircle),
            offsetQ (tubeScale T v) (tubeScale_width T v) 0) :
              GlobalPlumbingBoundaryDefs.BoundarySpace _) : GlobalSelfPlumbing.Space _) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos (T.sign 0 (parentOf T v)) (kinkOf T v)
  change ExplicitFiniteGeneratorTubes.tube (T.sign 0 (parentOf T v)) (kinkOf T v)
    ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v))
      ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
        (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)) + ((τ : ℝ) : loopCircle))),
      BoundaryTubeMarking.diskScale normalRadius
        (ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v))
        (by norm_num [normalRadius]) hδ longitudeNormal) = _
  rw [Homeomorph.apply_symm_apply, ← CassonDesignRealization.ArbitraryFinite.block_tube,
    ExplicitProtectedTube.tube_apply]
  congr 3
  refine Prod.ext ?_ ?_
  · change (((faceLocalTime (T.sign 0 (parentOf T v) (kinkOf T v)) / 2 : ℝ) : loopCircle) +
      ((τ : ℝ) : loopCircle)) = _
    rw [← AddCircle.coe_add]
  · apply Prod.ext
    · apply Subtype.ext
      change ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
        ((meridianRadius : ℝ) : ℂ)).re = tubeScale T v
      simp [tubeScale]
    · change ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
        ((meridianRadius : ℝ) : ℂ)).im = 0
      simp

/-- **L4a.** -/
theorem transport_holds : transportTarget := by
  intro T v s hs0 hs
  have hu := tubeScale_width T v
  have hu0 := tubeScale_pos T v
  have hut := tubeScale_tube T v
  have hper := transportFun_periodic (T.sign 0 (parentOf T v) (kinkOf T v)) (tubeScale T v) hu hu0
  have hFc := continuous_transportFun (T.sign 0 (parentOf T v) (kinkOf T v)) (tubeScale T v) hu hu0
  have hLc : Continuous fun p : I × loopCircle => (hper p.1).lift p.2 :=
    continuous_periodic_family hFc hper
  have hDc : Continuous fun y : GlobalSelfPlumbing.Space (T.sign 0 (parentOf T v) (kinkOf T v)) =>
      blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
        (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v) y)) :=
    (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
      (continuous_const.prodMk (CassonDesignRealization.ArbitraryFinite.block _ _).continuous))
  have hmem : ∀ p : I × loopCircle,
      blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
        (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
          ((hper p.1).lift p.2))) ∈ threeStagePrefix T \ lowSpine T := by
    rintro ⟨τ, θ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨hb, hcore⟩ := transport_good (T.sign 0 (parentOf T v)) (kinkOf T v) (tubeScale T v) hu hu0 hut (τ, φ)
    exact rootBlockTrack_mem T v s hs0 hs _ hb hcore
  refine ⟨⟨fun p => ⟨_, hmem p⟩, (hDc.comp hLc).subtype_mk _⟩, fun φ => ?_, fun φ => ?_, fun τ => ?_⟩
  · change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
        (transportFun _ (tubeScale T v) hu (0, φ)))) = _
    rw [transport_zero _ _ hu hu0]
    rfl
  · change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
        (transportFun _ (tubeScale T v) hu (1, φ)))) = _
    rw [transport_one _ _ hu]
    rfl
  · change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
      (s, CassonDesignRealization.ArbitraryFinite.block (T.sign 0 (parentOf T v)) (kinkOf T v)
        (transportFun _ (tubeScale T v) hu (τ, 0)))) = _
    rw [transport_track, ← longitude_block]
    rfl

end Poincare4D.ThreeStageMeridian
