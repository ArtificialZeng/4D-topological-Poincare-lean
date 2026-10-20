import ActualBoundaryPsiTilted

/-!
# E2.1: the source window as flow columns over the whole Seifert page

Same task (CL-ACTUAL-BOUNDARY-PSI), small boundary at `ρ = smallRadius (tubeRadius (sgn s))`. The big slab of E1 uses
the target levels `θ ∈ [1/4, 2π - 1/4]`. The source window is what lies between its top level `θF = 2π - 1/4` (the
window floor) and its bottom level `θC = 1/4`, one flow turn later (the window ceiling).

Over a page point the floor is the slab level `θF`, raised to the top of the small tube on the tube shadow; the ceiling
is the slab level `θC`, lowered to the bottom of the small tube. Both are explicit functions of the strip coordinate
`x` on the page chart and constants off it:
* `floorH x = max (levelHgt θF x) √(ρ² - x²)`;
* `ceilH x = min (levelHgt θC x) (-√(ρ² - x²) + 2 max 0 (|x| - ρ) / ρ)`.

The **window column** over the page point `p` runs, along the phase flow, from the floor over `p` up to the ceiling over
the return point `τ p = flow (2π, p)`:
`windowCol (p, t) = flow ((1 - t) floorAt p + t (2π + ceilAt (τ p)), p)`.

Proved here: continuity, `ceilAt < floorAt` everywhere, injectivity (by the return law of the flow: a coincidence one
turn apart would put the floor over `τ p` below the ceiling over `τ p`), and that `windowCol` is a closed embedding of
`Page × I`. The column bottom over the stretched kept page is the floor slab point, and the column top is the ceiling
slab point over `τ p`.

Not claimed: the identification of the image with the complement of slab, parent and coface; any target-side map; E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

/-! ### Floor and ceiling levels -/

/-- The window floor: the top level `2π - 1/4` of the big slab. -/
abbrev thF : ℝ := 2 * Real.pi - 1 / 4

/-- The window ceiling: the bottom level `1/4` of the big slab (reached one flow turn later). -/
abbrev thC : ℝ := 1 / 4

theorem thC_eq : thC = 1 / 4 := rfl

theorem thF_eq : thF = 2 * Real.pi - 1 / 4 := rfl

theorem thC_mem : thC ∈ levelRange := ⟨le_rfl, by rw [thC_eq]; linarith [Real.two_le_pi]⟩

theorem thF_mem : thF ∈ levelRange := ⟨by rw [thF_eq]; linarith [Real.two_le_pi], le_rfl⟩

theorem thC_lt_thF : thC < thF := by rw [thC_eq, thF_eq]; linarith [Real.two_le_pi]

theorem thF_pos : 0 < thF := by rw [thF_eq]; linarith [Real.two_le_pi]

/-! ### The floor and ceiling heights on the strip -/

/-- **The floor height** over the strip coordinate `x`: the floor slab level, raised to the top of the small tube. -/
def floorH (x : ℝ) : ℝ := max (levelHgt s thF x) (Real.sqrt (rho s ^ 2 - x ^ 2))

/-- The ceiling bump: the bottom `-√(ρ²-x²)` of the small tube, rising steeply off the tube. -/
def ceilBump (x : ℝ) : ℝ := -Real.sqrt (rho s ^ 2 - x ^ 2) + 2 * max 0 (|x| - rho s) / rho s

/-- **The ceiling height** over the strip coordinate `x`: the ceiling slab level, lowered to the bottom of the small
tube. -/
def ceilH (x : ℝ) : ℝ := min (levelHgt s thC x) (ceilBump s x)

theorem continuous_floorH : Continuous (floorH s) := by
  have h := (continuous_levelHgt s).comp (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => (thF, x)))
  unfold floorH
  exact h.max (by fun_prop)

theorem continuous_ceilH : Continuous (ceilH s) := by
  have h := (continuous_levelHgt s).comp (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => (thC, x)))
  unfold ceilH ceilBump
  exact h.min (by fun_prop)

theorem sqrt_eq_zero_of_rho_le {x : ℝ} (h : rho s ≤ |x|) : Real.sqrt (rho s ^ 2 - x ^ 2) = 0 := by
  apply Real.sqrt_eq_zero'.2
  have hρ := rho_pos s
  have : rho s ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ hρ.le h 2
  linarith

theorem floorH_of_ge {x : ℝ} (h : rhoTr s ≤ |x|) : floorH s x = thF := by
  have hρ := rho_pos s
  unfold floorH
  rw [levelHgt_of_ge s thF h, sqrt_eq_zero_of_rho_le s (by unfold rhoTr at h; linarith)]
  exact max_eq_left (thF_pos).le

theorem ceilH_of_ge {x : ℝ} (h : rhoTr s ≤ |x|) : ceilH s x = thC := by
  have hρ := rho_pos s
  unfold ceilH ceilBump
  rw [levelHgt_of_ge s thC h, sqrt_eq_zero_of_rho_le s (by unfold rhoTr at h; linarith)]
  apply min_eq_left
  have h1 : 3 * rho s / 4 ≤ max 0 (|x| - rho s) := le_max_of_le_right (by unfold rhoTr at h; linarith)
  have h2 : 3 / 2 ≤ 2 * max 0 (|x| - rho s) / rho s := by
    rw [le_div_iff₀ hρ]; linarith
  rw [thC_eq]; linarith

theorem levelHgt_thC_lt_thF (x : ℝ) : levelHgt s thC x < levelHgt s thF x :=
  levelHgt_strictMonoOn s x (thC_mem) (thF_mem) thC_lt_thF

/-- **The ceiling is below the floor** at every strip coordinate. -/
theorem ceilH_lt_floorH (x : ℝ) : ceilH s x < floorH s x :=
  (min_le_left _ _).trans_lt ((levelHgt_thC_lt_thF s x).trans_le (le_max_left _ _))

theorem neg_rho_le_floorH (x : ℝ) : -rho s ≤ floorH s x :=
  (levelHgt_mem s thF_mem x).1.trans (le_max_left _ _)

theorem ceilH_le (x : ℝ) : ceilH s x ≤ 2 * Real.pi - 1 / 4 :=
  (min_le_left _ _).trans (levelHgt_mem s thC_mem x).2

/-! ### The floor and ceiling heights on the page -/

/-- **The floor height on the page**: `floorH` on the page chart, `θF` off it. -/
def floorAt (p : Page s) : ℝ := Function.extend (pageChart s) (fun y => floorH s (y.2 : ℝ)) (fun _ => thF) p

/-- **The ceiling height on the page**: `ceilH` on the page chart, `θC` off it. -/
def ceilAt (p : Page s) : ℝ := Function.extend (pageChart s) (fun y => ceilH s (y.2 : ℝ)) (fun _ => thC) p

theorem floorAt_chart (y : loopCircle × Strip s) : floorAt s (pageChart s y) = floorH s (y.2 : ℝ) :=
  (pageChart_injective s).extend_apply _ _ y

theorem ceilAt_chart (y : loopCircle × Strip s) : ceilAt s (pageChart s y) = ceilH s (y.2 : ℝ) :=
  (pageChart_injective s).extend_apply _ _ y

theorem floorAt_of_not_mem {p : Page s} (hp : p ∉ range (pageChart s)) : floorAt s p = thF :=
  Function.extend_apply' _ _ p hp

theorem ceilAt_of_not_mem {p : Page s} (hp : p ∉ range (pageChart s)) : ceilAt s p = thC :=
  Function.extend_apply' _ _ p hp

theorem floorAt_of_not_mem_support {p : Page s} (hp : p ∉ pageChart s '' supportSet s) : floorAt s p = thF := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : y ∉ supportSet s := fun hm => hp ⟨y, hm, rfl⟩
    rw [floorAt_chart]
    exact floorH_of_ge s (rhoTr_lt_abs_of_not_mem s y hy).le
  · exact floorAt_of_not_mem s hr

theorem ceilAt_of_not_mem_support {p : Page s} (hp : p ∉ pageChart s '' supportSet s) : ceilAt s p = thC := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : y ∉ supportSet s := fun hm => hp ⟨y, hm, rfl⟩
    rw [ceilAt_chart]
    exact ceilH_of_ge s (rhoTr_lt_abs_of_not_mem s y hy).le
  · exact ceilAt_of_not_mem s hr

theorem continuous_floorAt : Continuous (floorAt s) := by
  have h : Continuous (fun q : Unit × Page s => floorAt s q.2) := by
    refine continuous_of_openChart_paste (isOpenEmbedding_pageChart s) (isCompact_supportSet s)
      (g := fun q : Unit × (loopCircle × Strip s) => floorH s (q.2.2 : ℝ)) ?_
      (f₀ := fun _ : Unit × Page s => thF) continuous_const ?_ ?_
    · exact (continuous_floorH s).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · intro _ y; exact floorAt_chart s y
    · intro _ x hx; exact floorAt_of_not_mem_support s hx
  exact h.comp ((continuous_const : Continuous (fun _ : Page s => ())).prodMk continuous_id)

theorem continuous_ceilAt : Continuous (ceilAt s) := by
  have h : Continuous (fun q : Unit × Page s => ceilAt s q.2) := by
    refine continuous_of_openChart_paste (isOpenEmbedding_pageChart s) (isCompact_supportSet s)
      (g := fun q : Unit × (loopCircle × Strip s) => ceilH s (q.2.2 : ℝ)) ?_
      (f₀ := fun _ : Unit × Page s => thC) continuous_const ?_ ?_
    · exact (continuous_ceilH s).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · intro _ y; exact ceilAt_chart s y
    · intro _ x hx; exact ceilAt_of_not_mem_support s hx
  exact h.comp ((continuous_const : Continuous (fun _ : Page s => ())).prodMk continuous_id)

theorem ceilAt_lt_floorAt (p : Page s) : ceilAt s p < floorAt s p := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [ceilAt_chart, floorAt_chart]; exact ceilH_lt_floorH s _
  · rw [ceilAt_of_not_mem s hr, floorAt_of_not_mem s hr]; exact thC_lt_thF

theorem neg_rho_le_floorAt (p : Page s) : -rho s ≤ floorAt s p := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [floorAt_chart]; exact neg_rho_le_floorH s _
  · rw [floorAt_of_not_mem s hr]; linarith [thF_pos, rho_pos s]

theorem ceilAt_le (p : Page s) : ceilAt s p ≤ 2 * Real.pi - 1 / 4 := by
  by_cases hr : p ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    rw [ceilAt_chart]; exact ceilH_le s _
  · rw [ceilAt_of_not_mem s hr, thC_eq]; linarith [Real.two_le_pi]

/-! ### The return map of the page -/

theorem tau_mem (p : Page s) :
    (CassonNormalProduct.boundaryAction s (2 * Real.pi, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) :
      GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s :=
  (CassonNormalProduct.parentAction_surface_iff s (2 * Real.pi) _ p.2).2 Circle.exp_two_pi

/-- **The return map** `τ p = flow (2π, p)` of the Seifert page. -/
def pageTau (p : Page s) : Page s :=
  ⟨CassonNormalProduct.boundaryAction s (2 * Real.pi, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)), tau_mem s p⟩

theorem continuous_pageTau : Continuous (pageTau s) :=
  ((CassonNormalProduct.boundaryAction s).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem pageTau_val (p : Page s) :
    ((pageTau s p : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) =
      CassonNormalProduct.boundaryAction s (2 * Real.pi, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := rfl

/-- The flow law on the plumbing boundary. -/
theorem boundaryAction_add (a b : ℝ) (x : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    CassonNormalProduct.boundaryAction s (a, CassonNormalProduct.boundaryAction s (b, x)) =
      CassonNormalProduct.boundaryAction s (a + b, x) := by
  apply Subtype.ext
  exact CassonNormalProduct.parentAction_add s a b (x : GlobalSelfPlumbing.Space s)

/-- One turn later the column continues over the return point. -/
theorem boundaryAction_two_pi_add (h : ℝ) (p : Page s) :
    CassonNormalProduct.boundaryAction s (2 * Real.pi + h, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
      CassonNormalProduct.boundaryAction s (h, ((pageTau s p : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
  rw [pageTau_val, boundaryAction_add, add_comm]

/-! ### The window columns -/

/-- The column height at parameter `t`: from the floor over `p` to `2π` plus the ceiling over `τ p`. -/
def colH (q : Page s × I) : ℝ :=
  (1 - (q.2 : ℝ)) * floorAt s q.1 + (q.2 : ℝ) * (2 * Real.pi + ceilAt s (pageTau s q.1))

/-- **The window column map** `windowCol (p, t) = flow (colH (p, t), p)`. -/
def windowCol (q : Page s × I) : GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  CassonNormalProduct.boundaryAction s (colH s q, (q.1 : GlobalPlumbingBoundaryDefs.BoundarySpace s))

theorem continuous_colH : Continuous (colH s) := by
  unfold colH
  have hf : Continuous (fun q : Page s × I => q.1) := continuous_fst
  have h1 := (continuous_floorAt s).comp hf
  have h2 := (continuous_ceilAt s).comp ((continuous_pageTau s).comp hf)
  have h3 : Continuous (fun q : Page s × I => (q.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub h3).mul h1).add (h3.mul (continuous_const.add h2))

theorem continuous_windowCol : Continuous (windowCol s) :=
  (CassonNormalProduct.boundaryAction s).continuous.comp
    ((continuous_colH s).prodMk (continuous_subtype_val.comp continuous_fst))

/-- The column top is strictly above the floor. -/
theorem floorAt_lt_top (p : Page s) : floorAt s p < 2 * Real.pi + ceilAt s (pageTau s p) := by
  have h1 : floorAt s p ≤ 2 * Real.pi - 1 / 4 := by
    by_cases hr : p ∈ range (pageChart s)
    · obtain ⟨y, rfl⟩ := hr
      rw [floorAt_chart]
      unfold floorH
      refine max_le (levelHgt_mem s thF_mem _).2 ?_
      have hρ := rho_pos s
      have hρ8 := rho_lt_eighth s
      have : Real.sqrt (rho s ^ 2 - ((y.2 : ℝ)) ^ 2) ≤ rho s := by
        rw [Real.sqrt_le_left hρ.le]; nlinarith
      linarith [Real.two_le_pi]
    · rw [floorAt_of_not_mem s hr, thF_eq]
  have h2 := neg_rho_le_floorAt s (pageTau s p)
  have h3 := ceilAt_lt_floorAt s (pageTau s p)
  have h4 : -rho s ≤ ceilAt s (pageTau s p) := by
    by_cases hr : pageTau s p ∈ range (pageChart s)
    · obtain ⟨y, hy⟩ := hr
      rw [← hy, ceilAt_chart]
      unfold ceilH ceilBump
      refine le_min (levelHgt_mem s thC_mem _).1 ?_
      have hρ := rho_pos s
      have : Real.sqrt (rho s ^ 2 - ((y.2 : ℝ)) ^ 2) ≤ rho s := by
        rw [Real.sqrt_le_left hρ.le]; nlinarith
      have : 0 ≤ 2 * max 0 (|(y.2 : ℝ)| - rho s) / rho s :=
        div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hρ.le
      linarith
    · rw [ceilAt_of_not_mem s hr, thC_eq]; linarith [rho_pos s]
  have hρ8 := rho_lt_eighth s
  linarith

theorem colH_strictMono (p : Page s) : StrictMono (fun t : I => colH s (p, t)) := by
  intro t t' h
  have h' : (t : ℝ) < t' := h
  have hlt := floorAt_lt_top s p
  change (1 - (t : ℝ)) * floorAt s p + (t : ℝ) * (2 * Real.pi + ceilAt s (pageTau s p)) <
    (1 - (t' : ℝ)) * floorAt s p + (t' : ℝ) * (2 * Real.pi + ceilAt s (pageTau s p))
  nlinarith

theorem floorAt_le_colH (q : Page s × I) : floorAt s q.1 ≤ colH s q := by
  have := floorAt_lt_top s q.1
  have h0 := q.2.2.1
  have h1 := q.2.2.2
  unfold colH; nlinarith

theorem colH_le_top (q : Page s × I) : colH s q ≤ 2 * Real.pi + ceilAt s (pageTau s q.1) := by
  have := floorAt_lt_top s q.1
  have h0 := q.2.2.1
  have h1 := q.2.2.2
  unfold colH; nlinarith

theorem colH_mem (q : Page s × I) : colH s q ∈ Icc (-rho s) (4 * Real.pi - 1 / 4) := by
  constructor
  · exact (neg_rho_le_floorAt s q.1).trans (floorAt_le_colH s q)
  · have := colH_le_top s q
    have := ceilAt_le s (pageTau s q.1)
    linarith

/-- The return law of the flow on the page: a coincidence of two flow points gives a whole number of turns. -/
theorem boundaryAction_page_turns {p q : Page s} {a b : ℝ}
    (h : CassonNormalProduct.boundaryAction s (a, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
      CassonNormalProduct.boundaryAction s (b, (q : GlobalPlumbingBoundaryDefs.BoundarySpace s))) :
    ∃ n : ℤ, a - b = n * (2 * Real.pi) ∧
      CassonNormalProduct.boundaryAction s (a - b, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
        (q : GlobalPlumbingBoundaryDefs.BoundarySpace s) := by
  have h2 : CassonNormalProduct.boundaryAction s (a - b, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
      (q : GlobalPlumbingBoundaryDefs.BoundarySpace s) := by
    have := congrArg (fun x => CassonNormalProduct.boundaryAction s (-b, x)) h
    simp only [boundaryAction_add] at this
    rw [neg_add_cancel] at this
    rw [show a - b = -b + a by ring, this]
    apply Subtype.ext
    change CassonNormalProduct.parentAction s (0, (q : GlobalSelfPlumbing.Space s)) = _
    rw [CassonNormalProduct.parentAction_zero]
  have hmem : (CassonNormalProduct.boundaryAction s (a - b, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) :
      GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s := h2 ▸ q.2
  have h3 : Circle.exp (a - b) = 1 := (CassonNormalProduct.parentAction_surface_iff s (a - b) _ p.2).1 hmem
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
  exact ⟨n, hn, h2⟩

/-- **The window column map is injective.** A coincidence one turn apart would put the floor over the return point
below its ceiling. -/
theorem injective_windowCol : Function.Injective (windowCol s) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  obtain ⟨n, hn, hflow⟩ := boundaryAction_page_turns s h
  have hm := colH_mem s (p, t)
  have hm' := colH_mem s (p', t')
  have hρ8 := rho_lt_eighth s
  have hρ := rho_pos s
  have hπ := Real.two_le_pi
  -- `|n| ≤ 1`
  have hlt : |(n : ℝ)| * (2 * Real.pi) < 4 * Real.pi := by
    have : |colH s (p, t) - colH s (p', t')| < 4 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]
    rw [hn, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at this
    exact this
  have hn2 : |(n : ℝ)| < 2 := by nlinarith
  have hcases : n = 0 ∨ n = 1 ∨ n = -1 := by
    have := abs_lt.1 hn2
    have h1 : (n : ℝ) < 2 := this.2
    have h2 : (-2 : ℝ) < n := this.1
    have : n < 2 := by exact_mod_cast h1
    have : -2 < n := by exact_mod_cast h2
    omega
  rcases hcases with rfl | rfl | rfl
  · -- the same turn
    simp only [Int.cast_zero, zero_mul] at hn
    have hab : colH s (p, t) = colH s (p', t') := by linarith
    rw [hab, sub_self] at hflow
    have hpp : p = p' := by
      apply Subtype.ext
      rw [← hflow]
      apply Subtype.ext
      change (p : GlobalSelfPlumbing.Space s) = CassonNormalProduct.parentAction s (0, (p : GlobalSelfPlumbing.Space s))
      rw [CassonNormalProduct.parentAction_zero]
    subst hpp
    rw [(colH_strictMono s p).injective hab]
  · -- one turn ahead: `p' = τ p`
    simp only [Int.cast_one, one_mul] at hn
    rw [hn] at hflow
    have hp' : p' = pageTau s p := (Subtype.ext hflow).symm
    have htop : colH s (p, t) ≤ 2 * Real.pi + ceilAt s (pageTau s p) := colH_le_top s (p, t)
    have hbot : floorAt s p' ≤ colH s (p', t') := floorAt_le_colH s (p', t')
    have hgap := ceilAt_lt_floorAt s (pageTau s p)
    rw [← hp'] at hgap htop
    linarith
  · -- one turn behind: `p = τ p'`
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hn
    rw [hn] at hflow
    have hflow' : CassonNormalProduct.boundaryAction s (2 * Real.pi, (p' : GlobalPlumbingBoundaryDefs.BoundarySpace s)) =
        (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) := by
      rw [← hflow, boundaryAction_add, show 2 * Real.pi + -(2 * Real.pi) = 0 by ring]
      apply Subtype.ext
      exact CassonNormalProduct.parentAction_zero s _
    have hp : p = pageTau s p' := (Subtype.ext hflow').symm
    have htop : colH s (p', t') ≤ 2 * Real.pi + ceilAt s (pageTau s p') := colH_le_top s (p', t')
    have hbot : floorAt s p ≤ colH s (p, t) := floorAt_le_colH s (p, t)
    have hgap := ceilAt_lt_floorAt s (pageTau s p')
    rw [← hp] at hgap htop
    linarith

instance : CompactSpace (Page s) :=
  isCompact_iff_compactSpace.mp ((GeneratorSeifertSurface.isCompact_surfaceSet s).isClosed.preimage
    continuous_subtype_val).isCompact

/-- **The window column map is a closed embedding** of `Page × I`. -/
theorem isClosedEmbedding_windowCol : Topology.IsClosedEmbedding (windowCol s) :=
  (continuous_windowCol s).isClosedEmbedding (injective_windowCol s)

/-! ### Column ends -/

theorem windowCol_zero (p : Page s) :
    windowCol s (p, 0) = CassonNormalProduct.boundaryAction s (floorAt s p, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
  unfold windowCol colH; simp

/-- The column top is the ceiling point over the return point. -/
theorem windowCol_one (p : Page s) :
    windowCol s (p, 1) = CassonNormalProduct.boundaryAction s
      (ceilAt s (pageTau s p), ((pageTau s p : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s)) := by
  unfold windowCol colH
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  exact boundaryAction_two_pi_add s _ p

/-! ### Floor and ceiling against the slab levels and the small tube -/

theorem hR_thF_pos : 0 < hR s thF := by
  unfold hR vR
  apply mul_pos (rho_pos s)
  apply Real.sin_pos_of_pos_of_lt_pi <;> rw [thF_eq] <;> linarith [Real.two_le_pi, Real.pi_le_four]

theorem hL_thF_pos : 0 < hL s thF := by
  unfold hL vL
  apply mul_pos (rho_pos s)
  apply Real.sin_pos_of_pos_of_lt_pi <;> rw [thF_eq] <;> linarith [Real.two_le_pi, Real.pi_le_four]

theorem hR_thC_neg : hR s thC < 0 := by
  unfold hR vR
  apply mul_neg_of_pos_of_neg (rho_pos s)
  apply Real.sin_neg_of_neg_of_neg_pi_lt <;> rw [thC_eq] <;> linarith [Real.two_le_pi, Real.pi_le_four]

theorem hL_thC_neg : hL s thC < 0 := by
  unfold hL vL
  apply mul_neg_of_pos_of_neg (rho_pos s)
  apply Real.sin_neg_of_neg_of_neg_pi_lt <;> rw [thC_eq] <;> linarith [Real.two_le_pi, Real.pi_le_four]

/-- Off a meridian edge of height `h ≥ 0` the tube height is at most `h`. -/
theorem sqrt_le_edge {e h x : ℝ} (hh : 0 ≤ h) (heh : e ^ 2 + h ^ 2 = rho s ^ 2) (hx : e ^ 2 ≤ x ^ 2) :
    Real.sqrt (rho s ^ 2 - x ^ 2) ≤ h := by
  rw [show h = Real.sqrt (h ^ 2) from (Real.sqrt_sq hh).symm]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Inside a meridian edge of height `h ≥ 0` the tube height is at least `h`. -/
theorem edge_le_sqrt {e h x : ℝ} (hh : 0 ≤ h) (heh : e ^ 2 + h ^ 2 = rho s ^ 2) (hx : x ^ 2 ≤ e ^ 2) :
    h ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := by
  rw [show h = Real.sqrt (h ^ 2) from (Real.sqrt_sq hh).symm]
  exact Real.sqrt_le_sqrt (by linarith)

theorem betaC_mem (x : ℝ) : 0 ≤ betaC s x ∧ betaC s x ≤ 1 := ⟨clampI_nonneg _, clampI_le_one _⟩

theorem sigC_mem (x : ℝ) : 0 ≤ sigC s x ∧ sigC s x ≤ 1 := ⟨clampI_nonneg _, clampI_le_one _⟩

theorem sq_le_sq_of_abs {a b : ℝ} (h : |a| ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a, ← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg a) h 2

/-- Right of the floor edge the floor is the slab level. -/
theorem floorH_right {x : ℝ} (hx : eR s thF ≤ x) : floorH s x = levelHgt s thF x := by
  have hρ := rho_pos s
  have he := eR_ge s thF_mem
  unfold floorH
  apply max_eq_left
  by_cases h2 : x ≤ rhoOne s
  · rw [levelHgt_right s thF (by linarith) h2]
    exact sqrt_le_edge s (hR_thF_pos s).le (eR_sq_add_hR_sq s thF)
      (sq_le_sq_of_abs (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hx))
  · rw [not_le] at h2
    rw [sqrt_eq_zero_of_rho_le s (by rw [abs_of_nonneg (by linarith)]; linarith [rho_lt_rhoOne s]),
      levelHgt_eq_convex, sigC_of_ge s (by linarith [rho_lt_rhoOne s])]
    have hb := betaC_mem s x
    have := hR_thF_pos s
    have := thF_pos
    nlinarith

/-- Left of the floor edge the floor is the slab level. -/
theorem floorH_left {x : ℝ} (hx : x ≤ eL s thF) : floorH s x = levelHgt s thF x := by
  have hρ := rho_pos s
  have he := eL_le s thF_mem
  unfold floorH
  apply max_eq_left
  by_cases h2 : -rhoOne s ≤ x
  · rw [levelHgt_left s thF h2 (by linarith)]
    exact sqrt_le_edge s (hL_thF_pos s).le (eL_sq_add_hL_sq s thF)
      (sq_le_sq_of_abs (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith))
  · rw [not_le] at h2
    rw [sqrt_eq_zero_of_rho_le s (by rw [abs_of_neg (by linarith)]; linarith [rho_lt_rhoOne s]),
      levelHgt_eq_convex, sigC_of_le s (by linarith [rho_lt_rhoOne s])]
    have hb := betaC_mem s x
    have := hL_thF_pos s
    have := thF_pos
    nlinarith

/-- Right of the ceiling edge the ceiling is the slab level. -/
theorem ceilH_right {x : ℝ} (hx : eR s thC ≤ x) : ceilH s x = levelHgt s thC x := by
  have hρ := rho_pos s
  have he := eR_ge s thC_mem
  unfold ceilH ceilBump
  apply min_eq_left
  have hbump : 0 ≤ 2 * max 0 (|x| - rho s) / rho s := div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hρ.le
  by_cases h2 : x ≤ rhoOne s
  · rw [levelHgt_right s thC (by linarith) h2]
    have hneg := hR_thC_neg s
    have := sqrt_le_edge s (h := -hR s thC) (e := eR s thC) (x := x) (by linarith)
      (by rw [neg_sq]; exact eR_sq_add_hR_sq s thC)
      (sq_le_sq_of_abs (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hx))
    linarith
  · rw [not_le] at h2
    have hx0 : 0 ≤ x := by linarith [rho_lt_rhoOne s]
    rw [sqrt_eq_zero_of_rho_le s (by rw [abs_of_nonneg hx0]; linarith [rho_lt_rhoOne s]),
      levelHgt_eq_convex, sigC_of_ge s (by linarith [rho_lt_rhoOne s])]
    have hb := betaC_mem s x
    have := hR_thC_neg s
    have h3 : 1 ≤ 2 * max 0 (|x| - rho s) / rho s := by
      rw [abs_of_nonneg hx0, le_div_iff₀ hρ]
      have : rho s / 2 ≤ max 0 (x - rho s) := le_max_of_le_right (by unfold rhoOne at h2; linarith)
      linarith
    rw [thC_eq] at *
    nlinarith

/-- Left of the ceiling edge the ceiling is the slab level. -/
theorem ceilH_left {x : ℝ} (hx : x ≤ eL s thC) : ceilH s x = levelHgt s thC x := by
  have hρ := rho_pos s
  have he := eL_le s thC_mem
  unfold ceilH ceilBump
  apply min_eq_left
  have hbump : 0 ≤ 2 * max 0 (|x| - rho s) / rho s := div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hρ.le
  by_cases h2 : -rhoOne s ≤ x
  · rw [levelHgt_left s thC h2 (by linarith)]
    have hneg := hL_thC_neg s
    have := sqrt_le_edge s (h := -hL s thC) (e := eL s thC) (x := x) (by linarith)
      (by rw [neg_sq]; exact eL_sq_add_hL_sq s thC)
      (sq_le_sq_of_abs (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith))
    linarith
  · rw [not_le] at h2
    have hx0 : x < 0 := by linarith [rho_lt_rhoOne s]
    rw [sqrt_eq_zero_of_rho_le s (by rw [abs_of_neg hx0]; linarith [rho_lt_rhoOne s]),
      levelHgt_eq_convex, sigC_of_le s (by linarith [rho_lt_rhoOne s])]
    have hb := betaC_mem s x
    have := hL_thC_neg s
    have h3 : 1 ≤ 2 * max 0 (|x| - rho s) / rho s := by
      rw [abs_of_neg hx0, le_div_iff₀ hρ]
      have : rho s / 2 ≤ max 0 (-x - rho s) := le_max_of_le_right (by unfold rhoOne at h2; linarith)
      linarith
    rw [thC_eq] at *
    nlinarith

/-- The floor slab level is below the top of the small tube on its shadow. -/
theorem levelHgt_thF_le_sqrt {x : ℝ} (h1 : eL s thF ≤ x) (h2 : x ≤ eR s thF) :
    levelHgt s thF x ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := by
  have hρ := rho_pos s
  have heR := eR_ge s thF_mem
  have heL := eL_le s thF_mem
  have heR1 := eR_le s thF
  have heL1 := eL_ge s thF
  have hRp := hR_thF_pos s
  have hLp := hL_thF_pos s
  have hR' : |x| ≤ eR s thF → hR s thF ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := fun hx =>
    edge_le_sqrt s (e := eR s thF) hRp.le (eR_sq_add_hR_sq s thF)
      (sq_le_sq_of_abs (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ eR s thF)]; exact hx))
  have hL' : |x| ≤ -eL s thF → hL s thF ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := fun hx =>
    edge_le_sqrt s (e := eL s thF) hLp.le (eL_sq_add_hL_sq s thF)
      (sq_le_sq_of_abs (by rw [abs_of_neg (by linarith : eL s thF < 0)]; exact hx))
  by_cases hA : rho s / 2 ≤ x
  · rw [levelHgt_right s thF hA (by linarith [rho_lt_rhoOne s])]
    exact hR' (abs_le.2 ⟨by linarith, h2⟩)
  by_cases hB : x ≤ -(rho s / 2)
  · rw [levelHgt_left s thF (by linarith [rho_lt_rhoOne s]) hB]
    exact hL' (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [not_le] at hA hB
  have hx : |x| ≤ rhoOne s := abs_le.2 ⟨by linarith [rho_lt_rhoOne s], by linarith [rho_lt_rhoOne s]⟩
  have hR'' := hR' (abs_le.2 ⟨by linarith, by linarith⟩)
  have hL'' := hL' (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [levelHgt_eq_convex, betaC_of_le s hx]
  have hc := sigC_mem s x
  nlinarith

/-- On the floor's tube shadow the floor is the top of the small tube. -/
theorem floorH_tube {x : ℝ} (h1 : eL s thF ≤ x) (h2 : x ≤ eR s thF) :
    floorH s x = Real.sqrt (rho s ^ 2 - x ^ 2) :=
  max_eq_right (levelHgt_thF_le_sqrt s h1 h2)

/-- The ceiling slab level is above the bottom of the small tube on its shadow. -/
theorem neg_sqrt_le_levelHgt_thC {x : ℝ} (h1 : eL s thC ≤ x) (h2 : x ≤ eR s thC) :
    -Real.sqrt (rho s ^ 2 - x ^ 2) ≤ levelHgt s thC x := by
  have hρ := rho_pos s
  have heR := eR_ge s thC_mem
  have heL := eL_le s thC_mem
  have heR1 := eR_le s thC
  have heL1 := eL_ge s thC
  have hRn := hR_thC_neg s
  have hLn := hL_thC_neg s
  have hR' : |x| ≤ eR s thC → -hR s thC ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := fun hx =>
    edge_le_sqrt s (e := eR s thC) (h := -hR s thC) (by linarith) (by rw [neg_sq]; exact eR_sq_add_hR_sq s thC)
      (sq_le_sq_of_abs (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ eR s thC)]; exact hx))
  have hL' : |x| ≤ -eL s thC → -hL s thC ≤ Real.sqrt (rho s ^ 2 - x ^ 2) := fun hx =>
    edge_le_sqrt s (e := eL s thC) (h := -hL s thC) (by linarith) (by rw [neg_sq]; exact eL_sq_add_hL_sq s thC)
      (sq_le_sq_of_abs (by rw [abs_of_neg (by linarith : eL s thC < 0)]; exact hx))
  by_cases hA : rho s / 2 ≤ x
  · rw [levelHgt_right s thC hA (by linarith [rho_lt_rhoOne s])]
    linarith [hR' (abs_le.2 ⟨by linarith, h2⟩)]
  by_cases hB : x ≤ -(rho s / 2)
  · rw [levelHgt_left s thC (by linarith [rho_lt_rhoOne s]) hB]
    linarith [hL' (abs_le.2 ⟨by linarith, by linarith⟩)]
  rw [not_le] at hA hB
  have hx : |x| ≤ rhoOne s := abs_le.2 ⟨by linarith [rho_lt_rhoOne s], by linarith [rho_lt_rhoOne s]⟩
  have hR'' := hR' (abs_le.2 ⟨by linarith, by linarith⟩)
  have hL'' := hL' (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [levelHgt_eq_convex, betaC_of_le s hx]
  have hc := sigC_mem s x
  nlinarith

/-- On the ceiling's tube shadow the ceiling is the bottom of the small tube. -/
theorem ceilH_tube {x : ℝ} (h1 : eL s thC ≤ x) (h2 : x ≤ eR s thC) :
    ceilH s x = -Real.sqrt (rho s ^ 2 - x ^ 2) := by
  have heR1 := eR_le s thC
  have heL1 := eL_ge s thC
  have hab : |x| ≤ rho s := abs_le.2 ⟨by linarith, by linarith⟩
  unfold ceilH ceilBump
  rw [max_eq_left (by linarith : |x| - rho s ≤ 0), mul_zero, zero_div, add_zero]
  exact min_eq_right (neg_sqrt_le_levelHgt_thC s h1 h2)

/-! ### The column ends are the slab levels -/

/-- On a stretched kept strip coordinate the floor is the floor slab level. -/
theorem floorH_levelStr {x : ℝ} (hx : rho s ≤ |x|) :
    floorH s (levelStr s thF x) = levelHgt s thF (levelStr s thF x) := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    apply floorH_right
    by_cases h2 : x ≤ rhoOne s
    · exact (levelStr_right_bounds s thF hx h2).1
    · rw [not_le] at h2
      rw [levelStr_of_ge s thF h2.le]; linarith [eR_le s thF, rho_lt_rhoOne s]
  · rw [abs_of_neg h0] at hx
    apply floorH_left
    by_cases h2 : -rhoOne s ≤ x
    · exact (levelStr_left_bounds s thF h2 (by linarith)).2
    · rw [not_le] at h2
      rw [levelStr_of_le s thF h2.le]; linarith [eL_ge s thF, rho_lt_rhoOne s]

/-- On a stretched kept strip coordinate the ceiling is the ceiling slab level. -/
theorem ceilH_levelStr {x : ℝ} (hx : rho s ≤ |x|) :
    ceilH s (levelStr s thC x) = levelHgt s thC (levelStr s thC x) := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    apply ceilH_right
    by_cases h2 : x ≤ rhoOne s
    · exact (levelStr_right_bounds s thC hx h2).1
    · rw [not_le] at h2
      rw [levelStr_of_ge s thC h2.le]; linarith [eR_le s thC, rho_lt_rhoOne s]
  · rw [abs_of_neg h0] at hx
    apply ceilH_left
    by_cases h2 : -rhoOne s ≤ x
    · exact (levelStr_left_bounds s thC h2 (by linarith)).2
    · rw [not_le] at h2
      rw [levelStr_of_le s thC h2.le]; linarith [eL_ge s thC, rho_lt_rhoOne s]

/-- **The floor over the stretched kept page is the floor slab height.** -/
theorem floorAt_pageStr {k : Page s} (hk : k ∈ keptPage s) :
    floorAt s (pageStr s thF k) = pageHgt s thF (pageStr s thF k) := by
  by_cases hr : k ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : rho s ≤ |(y.2 : ℝ)| := hk y rfl
    rw [pageStr_chart, floorAt_chart, pageHgt_chart]
    exact floorH_levelStr s hy
  · rw [pageStr_of_not_mem s thF hr, floorAt_of_not_mem s hr, pageHgt_of_not_mem s thF hr]

/-- **The ceiling over the stretched kept page is the ceiling slab height.** -/
theorem ceilAt_pageStr {k : Page s} (hk : k ∈ keptPage s) :
    ceilAt s (pageStr s thC k) = pageHgt s thC (pageStr s thC k) := by
  by_cases hr : k ∈ range (pageChart s)
  · obtain ⟨y, rfl⟩ := hr
    have hy : rho s ≤ |(y.2 : ℝ)| := hk y rfl
    rw [pageStr_chart, ceilAt_chart, pageHgt_chart]
    exact ceilH_levelStr s hy
  · rw [pageStr_of_not_mem s thC hr, ceilAt_of_not_mem s hr, pageHgt_of_not_mem s thC hr]

/-- **The column bottom over the stretched kept page is the floor slab point.** -/
theorem windowCol_zero_kept {k : Page s} (hk : k ∈ keptPage s) :
    windowCol s (pageStr s thF k, 0) = slabMap s thF k := by
  rw [windowCol_zero, floorAt_pageStr s hk]; rfl

/-- **The column top is the ceiling slab point over the return point.** -/
theorem windowCol_one_kept {p k : Page s} (hk : k ∈ keptPage s) (hτ : pageTau s p = pageStr s thC k) :
    windowCol s (p, 1) = slabMap s thC k := by
  rw [windowCol_one, hτ, ceilAt_pageStr s hk]; rfl

/-- On the floor's tube shadow the column bottom is the top of the small tube. -/
theorem floorAt_tube (z : loopCircle) (x : Strip s) (h1 : eL s thF ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ eR s thF) :
    floorAt s (pageChart s (z, x)) = Real.sqrt (rho s ^ 2 - (x : ℝ) ^ 2) := by
  rw [floorAt_chart]; exact floorH_tube s h1 h2

/-- On the ceiling's tube shadow the column top lies at the bottom of the small tube. -/
theorem ceilAt_tube (z : loopCircle) (x : Strip s) (h1 : eL s thC ≤ (x : ℝ)) (h2 : (x : ℝ) ≤ eR s thC) :
    ceilAt s (pageChart s (z, x)) = -Real.sqrt (rho s ^ 2 - (x : ℝ) ^ 2) := by
  rw [ceilAt_chart]; exact ceilH_tube s h1 h2

end Poincare4D.ActualBoundaryPsi
