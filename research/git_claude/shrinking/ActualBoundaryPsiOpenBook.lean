import ActualBoundaryPsiWindowParam

/-!
# CP2.1: the open book of the plumbing boundary

Same task (CL-ACTUAL-BOUNDARY-PSI), CP2 design `CP2-GLUING-DESIGN.md`, steps OB1–OB2.

**`openBook`**: every point of the plumbing boundary is either on the parent region or on a phase-flow orbit of a page
point.
* Parent region `outerRegion`: the outer solid torus `‖q‖ = 3` of the outside piece.
* Outside (OB1): `outsideGood = {‖q‖ < 3 ∧ ‖v‖ < nr}`. So an outside boundary point off the parent has `‖v‖ = nr`, and
  it is `outsideAction φ` of the page point `(q, nr · sp q)`.
* Local (OB2): `localGood = {‖p₁‖ < nr ∨ ‖p₂‖ < nr}`. So a local boundary point has a Hopf product of norm
  `‖p₁‖ ‖p₂‖ > 0`. The local action turns the Hopf product at speed `ε = ±1` and preserves both norms
  (`physicalAction_hopfProduct`), so one time `φ` takes the point onto the page.

**`orbitTiling`** (OB3 and OT). The page points on the orbit of `p` are `pageAt p k = flow (2πk, p)`. Take the
greatest `k` with `2πk + ceilAt (pageAt k) ≤ φ`; such a `k` exists because `−ρ ≤ ceilAt ≤ 2π − 1/4`. Then
`flow (φ, p)` is one of:
* a slab-phase point `flow (φ', p')`, with `ceilAt p' ≤ φ' ≤ floorAt p'`;
* a window column point `windowCol (p', t)`.

Not claimed: the slab tiling over a page point near the tube (ST), the source cover, CP2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingBoundaryDefs
open Poincare4D.CoreFramedTubeBridge.GeneratorHopfBand Poincare4D.CoreFramedTubeBridge.GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-- The parent region of the plumbing boundary: the outer solid torus `‖q‖ = 3` of the outside piece. -/
def outerRegion : Set (BoundarySpace s) :=
  {x | ∃ p : Outside, ‖(p.1 : Plane)‖ = 3 ∧ (x : Space s) = outsideInclusion s p}

/-- A unit-speed rotation onto a prescribed direction. -/
theorem exists_exp_mul {u c : ℂ} {r : ℝ} (_hr : 0 < r) (hu : ‖u‖ = r) (hc : ‖c‖ = r) :
    ∃ φ : ℝ, (Circle.exp φ : ℂ) * c = u := by
  have hu' := Complex.norm_mul_exp_arg_mul_I u
  have hc' := Complex.norm_mul_exp_arg_mul_I c
  set α := Complex.arg u
  set β := Complex.arg c
  refine ⟨α - β, ?_⟩
  rw [Circle.coe_exp, ← hu', ← hc', hu, hc]
  rw [show ((α - β : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I - (β : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_sub]
  have hne : Complex.exp ((β : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- **The open book of the plumbing boundary.** -/
theorem openBook (x : BoundarySpace s) :
    x ∈ outerRegion s ∨ ∃ φ : ℝ, ∃ p : Page s,
      x = CassonNormalProduct.boundaryAction s (φ, (p : BoundarySpace s)) := by
  obtain ⟨xv, hx⟩ := x
  induction xv using Quot.ind with
  | mk y =>
  cases y with
  | inl p =>
    -- a local boundary point
    have hpb : p ∈ localBoundary s := (localInclusion_mem_iff s p).mp hx
    have hn := (LocalPlumbingBoundary.localBoundary_iff_norms_ge s p).mp hpb
    set r := KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius) p with hr
    have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    have ha : 0 < ‖r.1‖ * ‖r.2‖ := mul_pos (hnr.trans_le hn.1) (hnr.trans_le hn.2)
    have hnorm : ‖hopfProduct s r‖ = ‖r.1‖ * ‖r.2‖ := by
      unfold hopfProduct
      rw [norm_mul]
      congr 1
      unfold KinkyPlumbing.planeTwist; cases s <;> simp
    obtain ⟨φ, hφ⟩ := exists_exp_mul ha (show ‖((‖r.1‖ * ‖r.2‖ : ℝ) : ℂ) *
      (Circle.exp (phaseConstant s) : ℂ)‖ = ‖r.1‖ * ‖r.2‖ by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]) hnorm
    -- the page point `p₀ = localAction (ε φ) p`
    set p₀ := CassonNormalProduct.localAction s (epsilon s * φ) p with hp₀
    have hp₀b : p₀ ∈ localBoundary s := (CassonNormalProduct.localAction_mem_boundary s _ p).mpr hpb
    have hp₀c : localCondition s p₀ := by
      refine ⟨hp₀b, ?_⟩
      rw [hp₀, CassonNormalProduct.localAction_realization, CassonNormalProduct.physicalAction_hopfProduct,
        (CassonNormalProduct.norm_physicalAction s _ _).1, (CassonNormalProduct.norm_physicalAction s _ _).2,
        ← mul_assoc, epsilon_mul_self, one_mul, ← hr, hφ]
      simp [Complex.real_smul]
    right
    refine ⟨-(epsilon s * φ), ⟨⟨localInclusion s p₀, (localInclusion_mem_iff s p₀).mpr hp₀b⟩, hp₀c⟩, ?_⟩
    apply Subtype.ext
    show localInclusion s p = CassonNormalProduct.parentAction s (-(epsilon s * φ), localInclusion s p₀)
    rw [CassonNormalProduct.parentAction_local, hp₀, CassonNormalProduct.localAction_add, neg_add_cancel,
      CassonNormalProduct.localAction_zero]
  | inr p =>
    -- an outside boundary point
    have hpb : p ∈ outsideBoundary := (outsideInclusion_mem_iff s p).mp hx
    have hq3 : ‖(p.1 : Plane)‖ ≤ 3 := mem_closedBall_zero_iff.mp p.1.2.1
    have hv : ‖(p.2 : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp p.2.2
    by_cases h3 : ‖(p.1 : Plane)‖ = 3
    · exact Or.inl ⟨p, h3, rfl⟩
    · have hq : ‖(p.1 : Plane)‖ < 3 := lt_of_le_of_ne hq3 h3
      have hvn : ‖(p.2 : Plane)‖ = normalRadius := by
        by_contra hne
        exact hpb ⟨hq, lt_of_le_of_ne hv hne⟩
      have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
      set c : ℂ := (normalRadius : ℂ) * (Poincare4D.CoreFramedTubeBridge.GeneratorOutsideSurface.surfacePhase s p.1 : ℂ) with hc
      have hcn : ‖c‖ = normalRadius := by
        rw [hc, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnr]
      obtain ⟨φ, hφ⟩ := exists_exp_mul hnr hvn hcn
      let p₀ : Outside := (p.1, ⟨c, mem_closedBall_zero_iff.mpr hcn.le⟩)
      have hp₀b : p₀ ∈ outsideBoundary := fun h => by
        have := h.2; simp only [p₀] at this; rw [hcn] at this; exact lt_irrefl _ this
      have hp₀c : outsideCondition s p₀ := by
        show c = normalRadius • (Poincare4D.CoreFramedTubeBridge.GeneratorOutsideSurface.surfacePhase s p.1 : ℂ)
        rw [hc, Complex.real_smul]
      right
      refine ⟨φ, ⟨⟨outsideInclusion s p₀, (outsideInclusion_mem_iff s p₀).mpr hp₀b⟩, hp₀c⟩, ?_⟩
      apply Subtype.ext
      show outsideInclusion s p = CassonNormalProduct.parentAction s (φ, outsideInclusion s p₀)
      rw [CassonNormalProduct.parentAction_outside]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      show (p.2 : ℂ) = (Circle.exp φ : ℂ) * c
      exact hφ.symm


/-! ### The orbit tiling -/

theorem neg_rho_le_levelHgt_thC (x : ℝ) : -rho s ≤ levelHgt s thC x := by
  rw [levelHgt_eq_convex]
  have hρ := rho_pos s
  have h1 : thC ∈ Icc (-rho s) (2 * Real.pi) := ⟨by rw [thC_eq]; linarith, by rw [thC_eq]; linarith [Real.two_le_pi]⟩
  have h2 : hR s thC ∈ Icc (-rho s) (2 * Real.pi) :=
    ⟨(abs_le.mp (abs_hR_le s thC)).1, by linarith [(abs_le.mp (abs_hR_le s thC)).2, rho_lt_eighth s, Real.two_le_pi]⟩
  have h3 : hL s thC ∈ Icc (-rho s) (2 * Real.pi) :=
    ⟨(abs_le.mp (abs_hL_le s thC)).1, by linarith [(abs_le.mp (abs_hL_le s thC)).2, rho_lt_eighth s, Real.two_le_pi]⟩
  exact (convex3_mem (betaC_mem s x).1 (betaC_mem s x).2 (sigC_mem s x).1 (sigC_mem s x).2 h1 h2 h3).1

theorem neg_rho_le_ceilBump (x : ℝ) : -rho s ≤ ceilBump s x := by
  unfold ceilBump
  have hρ := rho_pos s
  have hs : Real.sqrt (rho s ^ 2 - x ^ 2) ≤ rho s := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg x]
  have hm : 0 ≤ 2 * max 0 (|x| - rho s) / rho s := div_nonneg (by positivity) hρ.le
  linarith

theorem neg_rho_le_ceilAt (p : Page s) : -rho s ≤ ceilAt s p := by
  by_cases hp : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hp
    rw [ceilAt_chart]
    exact le_min (neg_rho_le_levelHgt_thC s _) (neg_rho_le_ceilBump s _)
  · rw [ceilAt_of_not_mem s hp, thC_eq]; linarith [rho_pos s]

/-- The page point on the orbit of `p` at time `2πk`. -/
def pageAt (p : Page s) (k : ℤ) : Page s :=
  ⟨CassonNormalProduct.boundaryAction s (2 * Real.pi * k, (p : BoundarySpace s)),
    (CassonNormalProduct.parentAction_surface_iff s (2 * Real.pi * k) _ p.2).2 (by
      rw [mul_comm]; exact Circle.exp_int_mul_two_pi k)⟩

theorem pageAt_val (p : Page s) (k : ℤ) :
    ((pageAt s p k : Page s) : BoundarySpace s) =
      CassonNormalProduct.boundaryAction s (2 * Real.pi * k, (p : BoundarySpace s)) := rfl

theorem pageTau_pageAt (p : Page s) (k : ℤ) : pageTau s (pageAt s p k) = pageAt s p (k + 1) := by
  apply Subtype.ext; apply Subtype.ext
  show ((CassonNormalProduct.boundaryAction s (2 * Real.pi, CassonNormalProduct.boundaryAction s
    (2 * Real.pi * k, (p : BoundarySpace s))) : BoundarySpace s) : Space s) = _
  rw [boundaryAction_add]
  congr 3; push_cast; ring

theorem flow_pageAt (p : Page s) (k : ℤ) (φ : ℝ) :
    CassonNormalProduct.boundaryAction s (φ, (p : BoundarySpace s)) =
      CassonNormalProduct.boundaryAction s (φ - 2 * Real.pi * k, ((pageAt s p k : Page s) : BoundarySpace s)) := by
  rw [pageAt_val, boundaryAction_add, sub_add_cancel]

/-- **The orbit tiling**: every orbit point is a slab-phase point over a page point of its orbit, or a window column
point. -/
theorem orbitTiling (p : Page s) (φ : ℝ) :
    (∃ p' : Page s, ∃ φ' : ℝ, ceilAt s p' ≤ φ' ∧ φ' ≤ floorAt s p' ∧
      CassonNormalProduct.boundaryAction s (φ, (p : BoundarySpace s)) =
        CassonNormalProduct.boundaryAction s (φ', (p' : BoundarySpace s))) ∨
    ∃ q : Page s × unitInterval, CassonNormalProduct.boundaryAction s (φ, (p : BoundarySpace s)) = windowCol s q := by
  -- the greatest `k` with `2πk + ceilAt (pageAt k) ≤ φ`
  let g : ℤ → ℝ := fun k => 2 * Real.pi * k + ceilAt s (pageAt s p k)
  have hpi := Real.pi_pos
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, g k ≤ φ → k ≤ b := by
    refine ⟨⌈(φ + rho s) / (2 * Real.pi)⌉, fun k hk => ?_⟩
    have h1 := neg_rho_le_ceilAt s (pageAt s p k)
    have h2 : (k : ℝ) ≤ (φ + rho s) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; simp only [g] at hk; nlinarith
    exact_mod_cast h2.trans (Int.le_ceil _)
  have hne : ∃ k : ℤ, g k ≤ φ := by
    refine ⟨⌊(φ - 2 * Real.pi) / (2 * Real.pi)⌋, ?_⟩
    have h1 := ceilAt_le s (pageAt s p ⌊(φ - 2 * Real.pi) / (2 * Real.pi)⌋)
    have h2 : ((⌊(φ - 2 * Real.pi) / (2 * Real.pi)⌋ : ℤ) : ℝ) ≤ (φ - 2 * Real.pi) / (2 * Real.pi) := Int.floor_le _
    rw [le_div_iff₀ (by positivity)] at h2
    simp only [g]; nlinarith
  obtain ⟨k, hk, hkmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  have hk1 : φ < g (k + 1) := by
    by_contra h
    have := hkmax (k + 1) (not_lt.mp h)
    omega
  set p' := pageAt s p k with hp'
  set φ' := φ - 2 * Real.pi * k with hφ'
  have hflow := flow_pageAt s p k φ
  have hlo : ceilAt s p' ≤ φ' := by simp only [g] at hk; rw [hφ']; linarith
  have hhi : φ' < 2 * Real.pi + ceilAt s (pageTau s p') := by
    rw [hp', pageTau_pageAt]; simp only [g] at hk1; push_cast at hk1; rw [hφ']; linarith
  by_cases hf : φ' ≤ floorAt s p'
  · exact Or.inl ⟨p', φ', hlo, hf, hflow⟩
  · right
    have hfl := not_le.mp hf
    have hpos : 0 < 2 * Real.pi + ceilAt s (pageTau s p') - floorAt s p' := by linarith
    set t : ℝ := (φ' - floorAt s p') / (2 * Real.pi + ceilAt s (pageTau s p') - floorAt s p') with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    refine ⟨(p', ⟨t, ht0, ht1⟩), ?_⟩
    rw [hflow]
    unfold windowCol
    congr 2
    show φ' = (1 - t) * floorAt s p' + t * (2 * Real.pi + ceilAt s (pageTau s p'))
    rw [ht]; field_simp; ring

end Poincare4D.ActualBoundaryPsi
