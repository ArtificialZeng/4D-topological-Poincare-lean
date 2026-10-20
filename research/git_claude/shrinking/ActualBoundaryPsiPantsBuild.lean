import ActualBoundaryPsiPantsModel
import ActualBoundaryPsiOrient

/-!
# E1.3c, assembly: the planar pants map `Λ`

Same task. The two cap images of the library capped compression (receipt 56) are straightened onto the round holes
`(3/8)·(±1)` of radius `3/256` by `exists_straighten_two` (receipt 54). The two boundary reflections are opposite by
`reflections_ne` (receipt 55) at the arch-top ribbon charts. This file sets up the straightening.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompression GeneratorOutsideFilledBand GeneratorOutsideCutQuad GeneratorCompressionOutside
open GeneratorOutsideCutSource
open Poincare4D.PlanarOrient (rep sC hC mk reflAt circlePath sC_mk hC_mk mk_sC_hC continuous_sC continuous_hC continuous_mk)

variable (s : Bool)

section PantsBuild

local notation "E2" => Schoenflies.Plane

/-- The unit disk of `ℂ` read from the unit disk of the plane. -/
def toHandle (x : closedBall (0 : E2) 1) : GeneratorRadiusChange.HandleDisk :=
  ⟨rep.symm x, by rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 x.2⟩

theorem continuous_toHandle : Continuous toHandle :=
  (rep.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem injective_toHandle : Function.Injective toHandle := by
  intro x y h
  exact Subtype.ext (rep.symm.injective (congrArg Subtype.val h))

/-- The cap embedding of side `b`, in the plane. -/
def ιE (b : Bool) (x : closedBall (0 : E2) 1) : E2 := rep (Φ s (capPt s b (toHandle x)) : ℂ)

theorem continuous_capPt (b : Bool) : Continuous (capPt s b) :=
  (continuous_adjunctionCell _ _).comp (continuous_const.prodMk continuous_id)

theorem continuous_ιE (b : Bool) : Continuous (ιE s b) :=
  rep.continuous.comp (continuous_subtype_val.comp ((Φ s).continuous.comp
    ((continuous_capPt s b).comp continuous_toHandle)))

theorem injective_capPt (b : Bool) : Function.Injective (capPt s b) := by
  intro d d' h
  have h1 := congrArg (compressionMap s (rho_protected s) (rho_pos s) (rho_le_ribbon s)) h
  rw [compressionMap_capPt, compressionMap_capPt] at h1
  have h2 := Manifold.Attachment.adjunctionCell_injective (GeneratorRadiusChange.handleAttach (rho s))
    (GeneratorRadiusChange.restrictedTube s (rho_protected s)) (injective_restrictedTube_rho s) h1
  exact congrArg Prod.fst h2

theorem injective_ιE (b : Bool) : Function.Injective (ιE s b) := by
  intro x y h
  have h1 := rep.injective h
  have h2 := (Φ s).injective (Subtype.ext h1)
  exact injective_toHandle (injective_capPt s b h2)

theorem ιE_mem_filledBand (b : Bool) (x : closedBall (0 : E2) 1) :
    rep.symm (ιE s b x) ∈ filledBand (rho_le_ribbon s) := by
  unfold ιE; rw [LinearIsometryEquiv.symm_apply_apply]; exact Φ_capPt_mem_filledBand s b _

theorem range_ιE_subset (b : Bool) : range (ιE s b) ⊆ ball (0 : E2) 3 := by
  rintro _ ⟨x, rfl⟩
  rw [mem_ball_zero_iff]
  have h := GeneratorCompressionDiskRecognition.filledBand_norm_lt_three (rho_le_ribbon s)
    ⟨_, ιE_mem_filledBand s b x⟩
  change ‖rep.symm (ιE s b x)‖ < 3 at h
  rwa [LinearIsometryEquiv.norm_map] at h

theorem disjoint_range_ιE : Disjoint (range (ιE s false)) (range (ιE s true)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 := rep.injective hy
  have h2 := (Φ s).injective (Subtype.ext h1)
  exact capPt_ne s false _ _ h2

/-! ### The round targets -/

/-- The target hole centre of side `b`: `(3/8)·(+1)` for the left edge (hole I), `(3/8)·(-1)` for the right edge. -/
def tgtC (b : Bool) : ℝ := if b then -(3 / 8) else 3 / 8

theorem abs_tgtC (b : Bool) : |tgtC b| = 3 / 8 := by unfold tgtC; cases b <;> norm_num

/-- The target radius `(3/8)·(1/32)`. -/
abbrev tgtR : ℝ := 3 / 256

theorem tgt_double_subset (b : Bool) : closedBall (rep (tgtC b : ℂ)) (2 * tgtR) ⊆ ball (0 : E2) 3 := by
  intro z hz
  rw [mem_ball_zero_iff]
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖rep (tgtC b : ℂ)‖ = 3 / 8 := by
    rw [LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs, abs_tgtC]
  have := norm_le_norm_add_norm_sub' z (rep (tgtC b : ℂ))
  norm_num [tgtR] at hz
  linarith

theorem tgt_double_disjoint_ιE (b c : Bool) :
    Disjoint (closedBall (rep (tgtC b : ℂ)) (2 * tgtR)) (range (ιE s c)) := by
  rw [disjoint_left]
  rintro z hz ⟨x, rfl⟩
  have hd := dist_filledBand_round s (ιE_mem_filledBand s c x) (abs_tgtC b)
  rw [mem_closedBall, dist_eq_norm] at hz
  have : ‖rep.symm (ιE s c x) - (tgtC b : ℂ)‖ = ‖ιE s c x - rep (tgtC b : ℂ)‖ := by
    rw [← LinearIsometryEquiv.norm_map rep, map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [this] at hd
  norm_num at hz hd
  linarith

theorem tgt_doubles_disjoint :
    Disjoint (closedBall (rep (tgtC false : ℂ)) (2 * tgtR)) (closedBall (rep (tgtC true : ℂ)) (2 * tgtR)) := by
  rw [disjoint_left]
  intro z h1 h2
  rw [mem_closedBall, dist_eq_norm] at h1 h2
  have h3 : ‖rep (tgtC false : ℂ) - rep (tgtC true : ℂ)‖ = 3 / 4 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold tgtC; norm_num
  have := norm_sub_le_norm_sub_add_norm_sub (rep (tgtC false : ℂ)) z (rep (tgtC true : ℂ))
  rw [norm_sub_rev (rep (tgtC false : ℂ)) z] at this
  norm_num at h1 h2
  linarith

/-- **The straightening of the two caps.** -/
theorem exists_capStraighten : ∃ G : E2 ≃ₜ E2, EqOn G id (ball (0 : E2) 3)ᶜ ∧
    G '' range (ιE s false) = closedBall (rep (tgtC false : ℂ)) tgtR ∧
    G '' range (ιE s true) = closedBall (rep (tgtC true : ℂ)) tgtR ∧
    ∃ LA LB : E2 ≃ₗᵢ[ℝ] E2, (LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection) ∧
      (LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection) ∧
      (∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s false x) = rep (tgtC false : ℂ) + tgtR • LA x) ∧
      (∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s true x) = rep (tgtC true : ℂ) + tgtR • LB x) :=
  PlanarStraighten.exists_straighten_two (continuous_ιE s false) (injective_ιE s false) (continuous_ιE s true)
    (injective_ιE s true) (by norm_num : (0 : ℝ) < 3) (range_ιE_subset s false) (range_ιE_subset s true)
    (disjoint_range_ιE s) _ _ (by norm_num : (0 : ℝ) < tgtR) (by norm_num : (0 : ℝ) < tgtR)
    (tgt_double_subset false) (tgt_double_subset true) (tgt_double_disjoint_ιE s false true) tgt_doubles_disjoint

/-! ### The interior of a straightened disk goes into the open round disk -/

theorem straight_interior {G : E2 ≃ₜ E2} {ι : closedBall (0 : E2) 1 → E2} (hinj : Function.Injective ι)
    {c : E2} {r : ℝ} (hr : 0 < r) {L : E2 ≃ₗᵢ[ℝ] E2}
    (hL : L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection)
    (himg : G '' range ι = closedBall c r) (hbd : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ι x) = c + r • L x)
    (x : closedBall (0 : E2) 1) (hx : ‖(x : E2)‖ < 1) : ‖G (ι x) - c‖ < r := by
  have hmem : G (ι x) ∈ closedBall c r := himg ▸ ⟨ι x, mem_range_self x, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hmem
  rcases hmem.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    set w : E2 := r⁻¹ • (G (ι x) - c) with hw
    have hnw : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, heq, inv_mul_cancel₀ hr.ne']
    have hLw : ‖L w‖ = 1 := by rw [L.norm_map]; exact hnw
    let x' : closedBall (0 : E2) 1 := ⟨L w, mem_closedBall_zero_iff.2 hLw.le⟩
    have hG : G (ι x') = G (ι x) := by
      rw [hbd x' hLw]
      change c + r • L (L w) = _
      rw [PlanarStraighten.involutive_of_cases hL, hw, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        add_sub_cancel]
    have := hinj (G.injective hG)
    have h1 : ‖(x : E2)‖ = 1 := by rw [← this]; exact hLw
    linarith

/-! ### The arch-top ribbon charts -/

/-- **The arch-top ribbon chart** across the right edge: `(s, h) ↦ γ(1/2 + s, ρ + h)`. -/
def κB (y : E2) : E2 := rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC y) (rho s + hC y))

theorem continuous_κB : Continuous (κB s) := by
  unfold κB
  exact rep.continuous.comp (BoundaryPeriodicOutside.continuous_gamma.comp
    ((continuous_const.add continuous_sC).prodMk (continuous_const.add continuous_hC)))

/-- The strip domain of the ribbon chart. -/
def stripDom : Set E2 := {y | |sC y| < 1 / 2 ∧ |rho s + hC y| < GeneratorOutsideRibbon.radius}

theorem isOpen_stripDom : IsOpen (stripDom s) :=
  (isOpen_lt (continuous_abs.comp continuous_sC) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_const.add continuous_hC)) continuous_const)

theorem isPreconnected_stripDom : IsPreconnected (stripDom s) := by
  have hbox : IsPreconnected (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ
      Ioo (-GeneratorOutsideRibbon.radius - rho s) (GeneratorOutsideRibbon.radius - rho s)) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have himg : (fun p : ℝ × ℝ => mk p.1 p.2) '' (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ
      Ioo (-GeneratorOutsideRibbon.radius - rho s) (GeneratorOutsideRibbon.radius - rho s)) = stripDom s := by
    ext y
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change |sC (mk a b)| < 1 / 2; rw [sC_mk, abs_lt]; exact ha
      · change |rho s + hC (mk a b)| < _; rw [hC_mk, abs_lt]; constructor <;> linarith [hb.1, hb.2]
    · rintro ⟨h1, h2⟩
      refine ⟨(sC y, hC y), ⟨abs_lt.1 h1, ?_⟩, mk_sC_hC y⟩
      rw [abs_lt] at h2
      constructor <;> linarith
  rw [← himg]
  exact hbox.image _ continuous_mk.continuousOn

/-- The ribbon time `1/2 + s` as a unit interval point. -/
def halfPlus (y : E2) (hy : |sC y| < 1 / 2) : unitInterval :=
  ⟨1 / 2 + sC y, by rw [abs_lt] at hy; constructor <;> linarith⟩

theorem injOn_κB : InjOn (κB s) (stripDom s) := by
  intro y hy z hz h
  have h1 := rep.injective h
  have hyu : |rho s + hC y| ≤ GeneratorOutsideRibbon.radius := hy.2.le
  have hzu : |rho s + hC z| ≤ GeneratorOutsideRibbon.radius := hz.2.le
  have hsrc : (halfPlus y hy.1, (⟨rho s + hC y, by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hyu⟩ :
        closedBall (0 : ℝ) GeneratorOutsideRibbon.radius)) =
      (halfPlus z hz.1, ⟨rho s + hC z, by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hzu⟩) :=
    GeneratorOutsideRibbon.isClosedEmbedding_ribbon.injective h1
  have hs : sC y = sC z := by
    have := congrArg (fun p : GeneratorOutsideRibbon.Source => ((p.1 : unitInterval) : ℝ)) hsrc
    simp only [halfPlus] at this
    linarith
  have hh : hC y = hC z := by
    have := congrArg (fun p : GeneratorOutsideRibbon.Source => (p.2 : ℝ)) hsrc
    simp only at this
    linarith
  rw [← mk_sC_hC y, ← mk_sC_hC z, hs, hh]

/-! ### Traces and sides at the arch top -/

/-- The cap boundary point at ribbon time `t`, in the plane. -/
def capBd (t : unitInterval) : closedBall (0 : E2) 1 :=
  ⟨rep (lowerCap t : ℂ), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 (lowerCap t).2⟩

theorem toHandle_capBd (t : unitInterval) : toHandle (capBd t) = lowerCap t := by
  apply Subtype.ext
  change rep.symm (rep (lowerCap t : ℂ)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem norm_capBd (t : unitInterval) : ‖(capBd t : E2)‖ = 1 := by
  change ‖rep ((Circle.exp (-Real.pi * (t : ℝ)) : Circle) : ℂ)‖ = 1
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]

theorem ribbon_eq_ιE (b : Bool) (t : unitInterval) :
    rep (BoundaryPeriodicOutside.gamma t (edgeU s b)) = ιE s b (capBd t) := by
  unfold ιE
  rw [toHandle_capBd, Φ_capPt_lowerCap]
  rfl

theorem capBd_eq_circlePath (y : E2) (hy : |sC y| < 1 / 2) :
    (capBd (halfPlus y hy) : E2) = circlePath (-(Real.pi / 2)) (-Real.pi) (sC y) := by
  change rep (lowerCap (halfPlus y hy) : ℂ) = rep _
  congr 1
  simp only [lowerCap, halfPlus, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- **The two cap reflections are opposite.** -/
theorem capReflections_ne {G : E2 ≃ₜ E2} (hGfix : EqOn G id (ball (0 : E2) 3)ᶜ)
    (hGA : G '' range (ιE s false) = closedBall (rep (tgtC false : ℂ)) tgtR)
    (hGB : G '' range (ιE s true) = closedBall (rep (tgtC true : ℂ)) tgtR)
    {LA LB : E2 ≃ₗᵢ[ℝ] E2} (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection)
    (hLB : LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection)
    (hbdA : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s false x) = rep (tgtC false : ℂ) + tgtR • LA x)
    (hbdB : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s true x) = rep (tgtC true : ℂ) + tgtR • LB x) :
    LA ≠ LB := by
  obtain ⟨ε₁, hε₁, hcapT⟩ := exists_cap_near_edge s true
  obtain ⟨ε₂, hε₂, hcapF⟩ := exists_cap_near_edge s false
  obtain ⟨ε₃, hε₃, hbeyT⟩ := exists_not_mem_beyond_edge s true
  obtain ⟨ε₄, hε₄, hbeyF⟩ := exists_not_mem_beyond_edge s false
  have hρ := rho_pos s
  have hρ8 := rho_lt_eighth s
  have hw := rho_lt_ribbon s
  set ε := min (min ε₁ ε₂) (min (min ε₃ ε₄) (min (rho s) (GeneratorOutsideRibbon.radius - rho s))) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) (lt_min hρ (by linarith)))
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hερ : ε ≤ rho s := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεw : ε ≤ GeneratorOutsideRibbon.radius - rho s :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let U : Set E2 := {y | |sC y| < ε ∧ |hC y| < ε}
  have hU : IsOpen U := (isOpen_lt (continuous_abs.comp continuous_sC) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_hC) continuous_const)
  have h0U : (0 : E2) ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [PlanarOrient.sC_zero, abs_zero]; exact hεpos
    · rw [PlanarOrient.hC_zero, abs_zero]; exact hεpos
  have hsU : ∀ y ∈ U, |sC y| < 1 / 2 := fun y hy => by have := hy.1; linarith
  -- the two charts
  have hUW : U ⊆ stripDom s := by
    intro y hy
    refine ⟨hsU y hy, ?_⟩
    have := hy.2
    rw [abs_lt] at this ⊢
    constructor <;> linarith
  have hUAW : MapsTo (reflAt (-2 * rho s)) U (stripDom s) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · change |sC (mk (sC y) (-2 * rho s - hC y))| < 1 / 2; rw [sC_mk]; exact hsU y hy
    · change |rho s + hC (mk (sC y) (-2 * rho s - hC y))| < _
      rw [hC_mk]
      have := hy.2
      rw [abs_lt] at this ⊢
      constructor <;> linarith
  have hreflA : ∀ y, κB s (reflAt (-2 * rho s) y) =
      rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC y) (-rho s - hC y)) := by
    intro y
    unfold κB
    change rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC (mk (sC y) (-2 * rho s - hC y)))
      (rho s + hC (mk (sC y) (-2 * rho s - hC y)))) = _
    rw [sC_mk, hC_mk]
    congr 2
    ring
  -- membership facts
  have notmem_of_ιE : ∀ (b : Bool) (z : E2), rep.symm z ∉ filledBand (rho_le_ribbon s) → z ∉ range (ιE s b) := by
    rintro b z hz ⟨x, rfl⟩
    exact hz (ιE_mem_filledBand s b x)
  have outside_far : ∀ (b : Bool) (z : E2), z ∉ range (ιE s b) →
      G '' range (ιE s b) = closedBall (rep (tgtC b : ℂ)) tgtR → tgtR < ‖G z - rep (tgtC b : ℂ)‖ := by
    intro b z hz himg
    by_contra hle
    rw [not_lt] at hle
    have hmem : G z ∈ closedBall (rep (tgtC b : ℂ)) tgtR := by rw [mem_closedBall, dist_eq_norm]; exact hle
    rw [← himg] at hmem
    obtain ⟨w, ⟨x, rfl⟩, hxw⟩ := hmem
    exact hz ⟨x, G.injective hxw⟩
  refine PlanarOrient.reflections_ne (r := tgtR) (φ₀ := -(Real.pi / 2)) (μ := -Real.pi) G
    (isCompact_closedBall (0 : E2) 3) (fun z hz => hGfix (fun h => hz (ball_subset_closedBall h)))
    (rep (tgtC false : ℂ)) (rep (tgtC true : ℂ)) (by norm_num) (by linarith [Real.pi_pos]) LA LB
    (PlanarStraighten.involutive_of_cases hLA) (PlanarStraighten.involutive_of_cases hLB)
    (κB s) (isOpen_stripDom s) (isPreconnected_stripDom s) (-2 * rho s) (hUW h0U) ?_
    (continuous_κB s).continuousOn (injOn_κB s) hU h0U hU h0U hUW hUAW ?_ ?_ ?_ ?_ ?_ ?_
  · -- the reflected base point is in the strip domain
    refine ⟨?_, ?_⟩
    · rw [sC_mk, abs_zero]; norm_num
    · rw [hC_mk]
      rw [show rho s + -2 * rho s = -rho s by ring, abs_neg, abs_of_pos hρ]
      exact hw
  · -- trace of hole A
    intro y hy hy0
    rw [hreflA, hy0, sub_zero]
    have h1 : rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC y) (-rho s)) = ιE s false (capBd (halfPlus y (hsU y hy))) :=
      ribbon_eq_ιE s false (halfPlus y (hsU y hy))
    rw [h1, hbdA _ (norm_capBd _), capBd_eq_circlePath]
  · -- hole A, outside
    intro y hy hy0
    rw [hreflA]
    apply outside_far false _ _ hGA
    apply notmem_of_ιE false
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply hbeyF (halfPlus y (hsU y hy)) _
    · change |1 / 2 + sC y - 1 / 2| < ε₄
      rw [show 1 / 2 + sC y - 1 / 2 = sC y by ring]
      exact lt_of_lt_of_le hy.1 hε4
    · unfold edgeU
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show -rho s - hC y - -rho s = -hC y by ring, abs_neg]
      exact lt_of_lt_of_le hy.2 hε4
    · rw [show -rho s - hC y = -(rho s + hC y) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
  · -- hole A, inside
    intro y hy hy0
    rw [hreflA]
    have hq2 : |-rho s - hC y| ≤ rho s := by
      have := hy.2; rw [abs_lt] at this; rw [abs_le]; constructor <;> linarith
    obtain ⟨d, hd, hdeq⟩ := hcapF (halfPlus y (hsU y hy), ⟨-rho s - hC y, by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hq2⟩)
      (by change |1 / 2 + sC y - 1 / 2| < ε₂
          rw [show 1 / 2 + sC y - 1 / 2 = sC y by ring]; exact lt_of_lt_of_le hy.1 hε2)
      (by unfold edgeU; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show -rho s - hC y - -rho s = -hC y by ring, abs_neg]; exact lt_of_lt_of_le hy.2 hε2)
      (by unfold edgeU; simp only [Bool.false_eq_true, ↓reduceIte]; intro h; linarith)
    have hx : ‖(rep (d : ℂ))‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hd
    let x : closedBall (0 : E2) 1 := ⟨rep (d : ℂ), mem_closedBall_zero_iff.2 hx.le⟩
    have hκ : rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC y) (-rho s - hC y)) = ιE s false x := by
      unfold ιE
      have ht : toHandle x = d := by
        apply Subtype.ext; change rep.symm (rep (d : ℂ)) = _; rw [LinearIsometryEquiv.symm_apply_apply]
      rw [ht, hdeq]
      rfl
    rw [hκ]
    exact straight_interior (injective_ιE s false) (by norm_num) hLA hGA hbdA x hx
  · -- trace of hole B
    intro y hy hy0
    unfold κB
    rw [hy0, add_zero]
    have h1 : rep (BoundaryPeriodicOutside.gamma (1 / 2 + sC y) (rho s)) = ιE s true (capBd (halfPlus y (hsU y hy))) :=
      ribbon_eq_ιE s true (halfPlus y (hsU y hy))
    rw [h1, hbdB _ (norm_capBd _), capBd_eq_circlePath]
  · -- hole B, outside
    intro y hy hy0
    apply outside_far true _ _ hGB
    apply notmem_of_ιE true
    unfold κB
    rw [LinearIsometryEquiv.symm_apply_apply]
    apply hbeyT (halfPlus y (hsU y hy)) _
    · change |1 / 2 + sC y - 1 / 2| < ε₃
      rw [show 1 / 2 + sC y - 1 / 2 = sC y by ring]
      exact lt_of_lt_of_le hy.1 hε3
    · unfold edgeU
      simp only [↓reduceIte]
      rw [show rho s + hC y - rho s = hC y by ring]
      exact lt_of_lt_of_le hy.2 hε3
    · rw [abs_of_pos (by linarith)]
      linarith
  · -- hole B, inside
    intro y hy hy0
    have hq2 : |rho s + hC y| ≤ rho s := by
      have := hy.2; rw [abs_lt] at this; rw [abs_le]; constructor <;> linarith
    obtain ⟨d, hd, hdeq⟩ := hcapT (halfPlus y (hsU y hy), ⟨rho s + hC y, by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hq2⟩)
      (by change |1 / 2 + sC y - 1 / 2| < ε₁
          rw [show 1 / 2 + sC y - 1 / 2 = sC y by ring]; exact lt_of_lt_of_le hy.1 hε1)
      (by unfold edgeU; simp only [↓reduceIte]
          rw [show rho s + hC y - rho s = hC y by ring]; exact lt_of_lt_of_le hy.2 hε1)
      (by unfold edgeU; simp only [↓reduceIte]; intro h; linarith)
    have hx : ‖(rep (d : ℂ))‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hd
    let x : closedBall (0 : E2) 1 := ⟨rep (d : ℂ), mem_closedBall_zero_iff.2 hx.le⟩
    have hκ : κB s y = ιE s true x := by
      unfold κB ιE
      have ht : toHandle x = d := by
        apply Subtype.ext; change rep.symm (rep (d : ℂ)) = _; rw [LinearIsometryEquiv.symm_apply_apply]
      rw [ht, hdeq]
      rfl
    rw [hκ]
    exact straight_interior (injective_ιE s true) (by norm_num) hLB hGB hbdB x hx

/-! ### The gauge normal bit chosen by the straightening -/

/-- The gauge normal bit making `C ∘ conj^{rN}` equal to the hole-I reflection `LA`. -/
def chosenRN (LA : E2 ≃ₗᵢ[ℝ] E2) : Bool :=
  @ite _ (LA = LinearIsometryEquiv.refl ℝ _) (Classical.propDecidable _) (xor s true) (!(xor s true))

theorem chosenRN_of_refl {LA : E2 ≃ₗᵢ[ℝ] E2} (h : LA = LinearIsometryEquiv.refl ℝ _) :
    chosenRN s LA = xor s true := by
  unfold chosenRN; simp [h]

theorem chosenRN_of_not_refl {LA : E2 ≃ₗᵢ[ℝ] E2} (h : ¬ LA = LinearIsometryEquiv.refl ℝ _) :
    chosenRN s LA = !(xor s true) := by
  unfold chosenRN; simp [h]

/-- The composite `C ∘ conj^{rN}`. -/
def cg (rN : Bool) (w : ℂ) : ℂ := baseConj s (if rN then (starRingEnd ℂ) w else w)

theorem gaugeNormal_eq (rN : Bool) (z : closedBall (0 : ℂ) 2) :
    baseConj s (gaugeNormal rN z) = cg s rN (z : ℂ) := rfl

theorem cg_smul (rN : Bool) (r : ℝ) (w : ℂ) : cg s rN (r • w) = r • cg s rN w := by
  unfold cg
  rw [← baseConj_smul]
  congr 1
  split_ifs <;> simp [Complex.real_smul]

theorem conj_cg (rN : Bool) (w : ℂ) :
    baseConj s ((starRingEnd ℂ) (if rN then (starRingEnd ℂ) w else w)) = (starRingEnd ℂ) (cg s rN w) := by
  unfold cg baseConj
  split_ifs <;> simp

theorem rep_star (w : ℂ) : planarReflection (rep w) = rep (star w) := planarReflection_apply_repr w

/-- **Hole I**: with the chosen bit, `LA ∘ rep = rep ∘ (C ∘ conj^{rN})`. -/
theorem LA_rep {LA : E2 ≃ₗᵢ[ℝ] E2} (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection) (w : ℂ) :
    LA (rep w) = rep (cg s (chosenRN s LA) w) := by
  by_cases h : LA = LinearIsometryEquiv.refl ℝ _
  · rw [chosenRN_of_refl s h, h]
    unfold cg baseConj
    cases s <;> simp
  · rw [chosenRN_of_not_refl s h]
    have h' : LA = planarReflection := hLA.resolve_left h
    rw [h', rep_star]
    unfold cg baseConj
    cases s <;> simp

/-- **Hole III**: with the chosen bit, `LB ∘ rep = rep ∘ (C ∘ conj ∘ conj^{rN})`, because `LB ≠ LA`. -/
theorem LB_rep {LA LB : E2 ≃ₗᵢ[ℝ] E2} (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection)
    (hLB : LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection) (hne : LA ≠ LB) (w : ℂ) :
    LB (rep w) = rep ((starRingEnd ℂ) (cg s (chosenRN s LA) w)) := by
  by_cases h : LA = LinearIsometryEquiv.refl ℝ _
  · rw [chosenRN_of_refl s h]
    have hB : LB = planarReflection := by
      rcases hLB with hB | hB
      · exact absurd (h.trans hB.symm) hne
      · exact hB
    rw [hB, rep_star]
    unfold cg baseConj
    cases s <;> simp
  · rw [chosenRN_of_not_refl s h]
    have hA : LA = planarReflection := hLA.resolve_left h
    have hB : LB = LinearIsometryEquiv.refl ℝ _ := by
      rcases hLB with hB | hB
      · exact hB
      · exact absurd (hA.trans hB.symm) hne
    rw [hB]
    unfold cg baseConj
    cases s <;> simp

/-- The scaled reference hole-I point is the straightened cap boundary. -/
theorem tgt_holeI {LA : E2 ≃ₗᵢ[ℝ] E2} (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection)
    (z : closedBall (0 : ℂ) 2) :
    rep ((3 / 8 : ℝ) • refHoleI s (chosenRN s LA) z) =
      rep (tgtC false : ℂ) + tgtR • LA (rep ((1 / 2 : ℝ) • (z : ℂ))) := by
  rw [LA_rep s hLA, cg_smul, ← LinearIsometryEquiv.map_smul, ← map_add]
  congr 1
  unfold refHoleI tgtC
  rw [gaugeNormal_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.real_smul]
  norm_num [BingShrinking.Whitehead.wtr]
  ring

/-- The scaled reference hole-III point is the straightened cap boundary. -/
theorem tgt_holeIII {LA LB : E2 ≃ₗᵢ[ℝ] E2} (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection)
    (hLB : LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection) (hne : LA ≠ LB)
    (z : closedBall (0 : ℂ) 2) :
    rep ((3 / 8 : ℝ) • refHoleIII s (chosenRN s LA) z) =
      rep (tgtC true : ℂ) + tgtR • LB (rep ((1 / 2 : ℝ) • (z : ℂ))) := by
  rw [LB_rep s hLA hLB hne, cg_smul, ← LinearIsometryEquiv.map_smul, ← map_add]
  congr 1
  unfold refHoleIII tgtC
  have hc : baseConj s ((starRingEnd ℂ) (gaugeNormal (chosenRN s LA) z)) =
      (starRingEnd ℂ) (cg s (chosenRN s LA) (z : ℂ)) := conj_cg s _ _
  rw [hc]
  simp only [↓reduceIte, Complex.real_smul, map_mul, Complex.conj_ofReal]
  norm_num [BingShrinking.Whitehead.wtr]
  ring

/-! ### The kept surface inside the capped compression -/

abbrev Kept := KeptSurface s (rho_protected s)

abbrev keptAt : Bool × loopCircle → Kept s := keptAttach s (rho_protected s) (rho_pos s) (rho_le_ribbon s)

theorem injective_cmpCapAttach : Function.Injective GeneratorCompression.capAttach := by
  intro a b h
  have h1 : (GeneratorCompression.capAttach a).1 = (GeneratorCompression.capAttach b).1 := congrArg Prod.fst h
  have h2 : (AddCircle.homeomorphCircle one_ne_zero a.2 : Circle) = AddCircle.homeomorphCircle one_ne_zero b.2 :=
    Circle.ext (congrArg (fun p : CapSource => ((p.2 : GeneratorRadiusChange.HandleDisk) : ℂ)) h)
  exact Prod.ext h1 ((AddCircle.homeomorphCircle one_ne_zero).injective h2)

theorem continuous_cmpCapAttach : Continuous GeneratorCompression.capAttach := by
  apply Continuous.prodMk continuous_fst
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_snd)

theorem keptAt_val (a : Bool × loopCircle) :
    (((keptAt s a : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      GeneratorRadiusChange.restrictedTube s (rho_protected s) (a.2, GeneratorCompression.endNormal (rho_pos s) a.1) :=
  rfl

theorem injective_keptAt : Function.Injective (keptAt s) := by
  intro a b h
  have h1 := congrArg (fun k : Kept s => ((k : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) h
  simp only [keptAt_val] at h1
  have h2 := injective_restrictedTube_rho s h1
  have h3 : a.2 = b.2 := congrArg Prod.fst h2
  have h4 := congrArg (fun p : loopCircle × closedBall (0 : ℂ) (rho s) => ((p.2 : ℂ)).re) h2
  have hρ := rho_pos s
  have h5 : a.1 = b.1 := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases b1 <;> simp [GeneratorCompression.endNormal] at h4 ⊢ <;> linarith
  exact Prod.ext h5 h3

theorem continuous_keptAt : Continuous (keptAt s) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  let w : closedBall (0 : ℂ) (ExplicitProtectedTube.radius s) :=
    Set.inclusion (closedBall_subset_closedBall (rho_protected s).le) (GeneratorCompression.endNormal (rho_pos s) b)
  change Continuous (fun θ : loopCircle => (ExplicitProtectedTube.tube s (θ, w) : GlobalSelfPlumbing.Space s))
  exact continuous_subtype_val.comp ((ExplicitProtectedTube.tube s).continuous.comp
    (continuous_id.prodMk continuous_const))

/-- The kept surface inside the capped compression. -/
def keptLower : Kept s → Cmp s := adjunctionLower (i := GeneratorCompression.capAttach) (keptAt s)

theorem isClosedEmbedding_keptLower : Topology.IsClosedEmbedding (keptLower s) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower _ _ injective_cmpCapAttach (injective_keptAt s)
    continuous_cmpCapAttach (continuous_keptAt s)

/-- The kept surface is homeomorphic to its image in the capped compression. -/
def keptHomeo : Kept s ≃ₜ range (keptLower s) := (isClosedEmbedding_keptLower s).isEmbedding.toHomeomorph

theorem keptHomeo_symm_apply (k : Kept s) : (keptHomeo s).symm ⟨keptLower s k, mem_range_self k⟩ = k :=
  (keptHomeo s).symm_apply_apply k

/-- A cap boundary point IS a kept point. -/
theorem capPt_circle (b : Bool) (θ : loopCircle) :
    capPt s b ⟨(AddCircle.homeomorphCircle one_ne_zero θ : Circle), by simp⟩ = keptLower s (keptAt s (b, θ)) :=
  adjunction_coherence GeneratorCompression.capAttach (keptAt s) (b, θ)

/-! ### The pants map `Λ`: pull back by the straightening, read back as a kept page point -/

section Lambda

variable {s}
variable {G : E2 ≃ₜ E2} (hGfix : EqOn G id (ball (0 : E2) 3)ᶜ)

include hGfix in
theorem G_symm_fix {v : E2} (hv : 3 ≤ ‖v‖) : G.symm v = v := by
  have hG : G v = v := hGfix (fun h => by rw [mem_ball_zero_iff] at h; linarith)
  rw [← hG, Homeomorph.symm_apply_apply, hG]

include hGfix in
theorem norm_G_symm_le {v : E2} (hv : ‖v‖ ≤ 3) : ‖G.symm v‖ ≤ 3 := by
  by_contra h
  rw [not_le] at h
  have hG : G (G.symm v) = G.symm v := hGfix (fun hb => by rw [mem_ball_zero_iff] at hb; linarith)
  rw [Homeomorph.apply_symm_apply] at hG
  rw [← hG] at h
  linarith

/-- The pulled back point of the scaled reference point `(3/8)·q`. -/
def zPt (G : E2 ≃ₜ E2) (q : ℂ) : ℂ := rep.symm (G.symm (rep ((3 / 8 : ℝ) • q)))

include hGfix in
theorem norm_zPt_le {q : ℂ} (hq : ‖q‖ ≤ 8) : ‖zPt G q‖ ≤ 3 := by
  unfold zPt
  rw [LinearIsometryEquiv.norm_map]
  apply norm_G_symm_le hGfix
  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

include hGfix in
theorem zPt_mem {q : ℂ} (hq : ‖q‖ ≤ 8) : zPt G q ∈ closedBall (0 : ℂ) 4 :=
  mem_closedBall_zero_iff.2 ((norm_zPt_le hGfix hq).trans (by norm_num))

/-- The point of the capped compression over `q`. -/
def pPt (G : E2 ≃ₜ E2) (hGfix : EqOn G id (ball (0 : E2) 3)ᶜ) (q : ℂ) (hq : ‖q‖ ≤ 8) : Cmp s :=
  (Φ s).symm ⟨zPt G q, zPt_mem hGfix hq⟩

theorem Φ_pPt {q : ℂ} (hq : ‖q‖ ≤ 8) : (Φ s (pPt G hGfix q hq) : ℂ) = zPt G q := by
  unfold pPt; rw [Homeomorph.apply_symm_apply]

theorem norm_le_of_mem_refPants {q : ℂ} (hq : q ∈ refPants) : ‖q‖ ≤ 8 := mem_closedBall_zero_iff.1 hq.1

/-- A unit-norm point of the handle disk is a circle point. -/
theorem handle_circle (d : GeneratorRadiusChange.HandleDisk) (hd : ‖(d : ℂ)‖ = 1) :
    ∃ θ : loopCircle, d = ⟨(AddCircle.homeomorphCircle one_ne_zero θ : Circle), by simp⟩ := by
  refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (Complex.arg (d : ℂ))), ?_⟩
  apply Subtype.ext
  rw [Homeomorph.apply_symm_apply, Circle.coe_exp]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (d : ℂ), hd]
  simp

/-- **Over the reference pants, the compression point is a kept point.** -/
theorem pPt_mem_range {LA LB : E2 ≃ₗᵢ[ℝ] E2}
    (hGA : G '' range (ιE s false) = closedBall (rep (tgtC false : ℂ)) tgtR)
    (hGB : G '' range (ιE s true) = closedBall (rep (tgtC true : ℂ)) tgtR)
    (hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection)
    (hLB : LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection)
    (hbdA : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s false x) = rep (tgtC false : ℂ) + tgtR • LA x)
    (hbdB : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s true x) = rep (tgtC true : ℂ) + tgtR • LB x)
    {q : ℂ} (hq : q ∈ refPants) :
    pPt G hGfix q (norm_le_of_mem_refPants hq) ∈ range (keptLower s) := by
  have hΦ := Φ_pPt hGfix (s := s) (norm_le_of_mem_refPants hq)
  revert hΦ
  generalize pPt G hGfix q (norm_le_of_mem_refPants hq) = p
  induction p using Quot.ind with
  | mk p =>
    intro hΦ
    cases p with
    | inr k => exact ⟨k, rfl⟩
    | inl c =>
      rcases c with ⟨b, d⟩
      rcases (mem_closedBall_zero_iff.1 d.2).lt_or_eq with hd | hd
      · -- an interior cap point would put `(3/8) q` into an open target disk
        exfalso
        have hx : ‖(rep (d : ℂ))‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hd
        let x : closedBall (0 : E2) 1 := ⟨rep (d : ℂ), mem_closedBall_zero_iff.2 hx.le⟩
        have ht : toHandle x = d := by
          apply Subtype.ext; change rep.symm (rep (d : ℂ)) = _; rw [LinearIsometryEquiv.symm_apply_apply]
        have hΦ' : (Φ s (capPt s b d) : ℂ) = zPt G q := hΦ
        have hιx : ιE s b x = G.symm (rep ((3 / 8 : ℝ) • q)) := by
          unfold ιE; rw [ht, hΦ']
          unfold zPt
          rw [LinearIsometryEquiv.apply_symm_apply]
        have hin : ‖G (ιE s b x) - rep (tgtC b : ℂ)‖ < tgtR := by
          cases b
          · exact straight_interior (injective_ιE s false) (by norm_num) hLA hGA hbdA x hx
          · exact straight_interior (injective_ιE s true) (by norm_num) hLB hGB hbdB x hx
        rw [hιx, Homeomorph.apply_symm_apply, ← map_sub, LinearIsometryEquiv.norm_map] at hin
        apply hq.2
        cases b
        · left
          have h1 : (3 / 8 : ℝ) • q - ((tgtC false : ℝ) : ℂ) = (3 / 8 : ℝ) • (q - 1) := by
            simp only [tgtC, Bool.false_eq_true, ↓reduceIte]
            rw [smul_sub, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)] at hin
          rw [mem_ball, dist_eq_norm]
          norm_num [tgtR] at hin
          linarith
        · right
          have h1 : (3 / 8 : ℝ) • q - ((tgtC true : ℝ) : ℂ) = (3 / 8 : ℝ) • (q + 1) := by
            simp only [tgtC, ↓reduceIte]
            rw [smul_add, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)] at hin
          rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
          norm_num [tgtR] at hin
          linarith
      · -- a boundary cap point is a kept point
        obtain ⟨θ, rfl⟩ := handle_circle d hd
        exact ⟨keptAt s (b, θ), (capPt_circle s b θ).symm⟩

end Lambda

/-! ### The straightening data, bundled -/

/-- The straightening data of the two caps. -/
structure Straight (s : Bool) where
  G : E2 ≃ₜ E2
  fix : EqOn G id (ball (0 : E2) 3)ᶜ
  imgA : G '' range (ιE s false) = closedBall (rep (tgtC false : ℂ)) tgtR
  imgB : G '' range (ιE s true) = closedBall (rep (tgtC true : ℂ)) tgtR
  LA : E2 ≃ₗᵢ[ℝ] E2
  LB : E2 ≃ₗᵢ[ℝ] E2
  hLA : LA = LinearIsometryEquiv.refl ℝ _ ∨ LA = planarReflection
  hLB : LB = LinearIsometryEquiv.refl ℝ _ ∨ LB = planarReflection
  bdA : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s false x) = rep (tgtC false : ℂ) + tgtR • LA x
  bdB : ∀ x : closedBall (0 : E2) 1, ‖(x : E2)‖ = 1 → G (ιE s true x) = rep (tgtC true : ℂ) + tgtR • LB x

theorem nonempty_straight : Nonempty (Straight s) := by
  obtain ⟨G, hfix, hA, hB, LA, LB, hLA, hLB, hbdA, hbdB⟩ := exists_capStraighten s
  exact ⟨⟨G, hfix, hA, hB, LA, LB, hLA, hLB, hbdA, hbdB⟩⟩

variable {s}

theorem Straight.ne (S : Straight s) : S.LA ≠ S.LB :=
  capReflections_ne s S.fix S.imgA S.imgB S.hLA S.hLB S.bdA S.bdB

/-- The kept point over `q`. -/
def Straight.kept (S : Straight s) {q : ℂ} (hq : q ∈ refPants) : Kept s :=
  (keptHomeo s).symm ⟨pPt S.G S.fix q (norm_le_of_mem_refPants hq),
    pPt_mem_range S.fix S.imgA S.imgB S.hLA S.hLB S.bdA S.bdB hq⟩

theorem Straight.keptLower_kept (S : Straight s) {q : ℂ} (hq : q ∈ refPants) :
    keptLower s (S.kept hq) = pPt S.G S.fix q (norm_le_of_mem_refPants hq) := by
  have h := congrArg Subtype.val ((keptHomeo s).apply_symm_apply ⟨pPt S.G S.fix q (norm_le_of_mem_refPants hq),
    pPt_mem_range S.fix S.imgA S.imgB S.hLA S.hLB S.bdA S.bdB hq⟩)
  exact h

theorem outsideSurface_mem_surfaceSet (z : GlobalSelfPlumbing.outsideBase) :
    (GeneratorOutsideSurface.outsideSurface s z : GlobalSelfPlumbing.Space s) ∈
      GeneratorSeifertSurface.surfaceSet s := by
  rfl

/-- **The kept point over `q` is on the Seifert page** (not on the open outer annulus). -/
theorem Straight.kept_mem_surfaceSet (S : Straight s) {q : ℂ} (hq : q ∈ refPants) :
    (((S.kept hq : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
      GeneratorSeifertSurface.surfaceSet s := by
  rcases (S.kept hq).2.1 with h | ⟨p', hp'⟩
  · exact h
  · have hk : GeneratorCompressionSphere.outerKeptAnnulus s (rho_protected s) p' = S.kept hq :=
      Subtype.ext (Subtype.ext hp')
    have hlow : keptLower s (S.kept hq) =
        GeneratorCompressionOuterPieces.outerMap s (rho_pos s) (rho_protected s) (rho_le_ribbon s) p' := by
      rw [← hk]; rfl
    have hΦ : (Φ s (keptLower s (S.kept hq)) : ℂ) = GeneratorCompressionDiskRecognition.outerPlane p' := by
      rw [hlow, Φ_val]
      exact GeneratorWholeCompressionDisk.diskPlane_originalPieces s (rho_pos s) (rho_lt_pi s) (rho_protected s)
        (rho_le_ribbon s) (Sum.inr (Sum.inr p'))
    rw [S.keptLower_kept hq, Φ_pPt S.fix] at hΦ
    have hn := GeneratorCompressionDiskRecognition.norm_outerPlane p'
    rw [← hΦ] at hn
    have hle := norm_zPt_le S.fix (norm_le_of_mem_refPants hq)
    have ht : p'.2 = 1 := by
      apply Subtype.ext
      change (p'.2 : ℝ) = 1
      linarith [p'.2.2.2]
    have h1 : GeneratorSeifertSurface.outerAnnulus s p' =
        GeneratorOutsideSurface.outsideSurface s (GeneratorOutsideSurface.outerBase p'.1) := by
      rw [show p' = (p'.1, 1) from Prod.ext rfl ht]
      exact GeneratorSeifertSurface.outerAnnulus_one s p'.1
    rw [← hp']
    change ((GeneratorSeifertSurface.outerAnnulus s p' : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s) ∈ _
    rw [h1]
    exact outsideSurface_mem_surfaceSet _

/-- A fixed page point used off the reference pants. -/
def pageDefault (s : Bool) : Page s := pageChart s (0, rightEdge s)

/-- **The pants map** of the straightening. -/
def Straight.toFun (S : Straight s) (q : ℂ) : Page s := by
  classical
  exact if hq : q ∈ refPants then ⟨(S.kept hq : GlobalPlumbingBoundaryDefs.BoundarySpace s), S.kept_mem_surfaceSet hq⟩
    else pageDefault s

theorem Straight.toFun_of_mem (S : Straight s) {q : ℂ} (hq : q ∈ refPants) :
    S.toFun q = ⟨(S.kept hq : GlobalPlumbingBoundaryDefs.BoundarySpace s), S.kept_mem_surfaceSet hq⟩ := by
  unfold Straight.toFun
  simp only [hq, ↓reduceDIte]

theorem continuous_zPt (G : E2 ≃ₜ E2) : Continuous (zPt G) :=
  rep.symm.continuous.comp (G.symm.continuous.comp (rep.continuous.comp (continuous_id.const_smul (3 / 8 : ℝ))))

theorem Straight.continuousOn (S : Straight s) : ContinuousOn S.toFun refPants := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : refPants.domRestrict S.toFun = fun q : refPants =>
      (⟨(S.kept q.2 : GlobalPlumbingBoundaryDefs.BoundarySpace s), S.kept_mem_surfaceSet q.2⟩ : Page s) := by
    funext q; exact S.toFun_of_mem q.2
  rw [hfun]
  have h1 : Continuous (fun q : refPants => pPt S.G S.fix (q : ℂ) (norm_le_of_mem_refPants q.2)) :=
    (Φ s).symm.continuous.comp (((continuous_zPt S.G).comp continuous_subtype_val).subtype_mk _)
  have h2 : Continuous (fun q : refPants => S.kept q.2) :=
    (keptHomeo s).symm.continuous.comp (h1.subtype_mk _)
  exact (continuous_subtype_val.comp h2).subtype_mk _

theorem Straight.injOn (S : Straight s) : InjOn S.toFun refPants := by
  intro q hq q' hq' h
  rw [S.toFun_of_mem hq, S.toFun_of_mem hq'] at h
  have h0 : ((S.kept hq : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = (S.kept hq' : Kept s) :=
    congrArg (fun p : Page s => (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) h
  have h1 : S.kept hq = S.kept hq' := Subtype.ext h0
  have h2 := congrArg (keptLower s) h1
  rw [S.keptLower_kept, S.keptLower_kept] at h2
  have h3 := congrArg (fun p => (Φ s p : ℂ)) h2
  simp only [Φ_pPt S.fix] at h3
  unfold zPt at h3
  have h4 := S.G.symm.injective (rep.symm.injective h3)
  have h5 := rep.injective h4
  exact smul_right_injective ℂ (by norm_num : (3 / 8 : ℝ) ≠ 0) h5

theorem Straight.mem_kept (S : Straight s) : ∀ q ∈ refPants, S.toFun q ∈ keptPage s := by
  intro q hq y hy
  by_contra hlt
  rw [not_le] at hlt
  apply (S.kept hq).2.2
  refine ⟨(y.1, ⟨((y.2 : ℝ) : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hlt⟩), ?_⟩
  rw [S.toFun_of_mem hq] at hy
  have := congrArg Subtype.val hy
  change _ = (S.kept hq : GlobalPlumbingBoundaryDefs.BoundarySpace s)
  rw [← this]
  rfl

/-- The outer page point is not in the open tube. -/
theorem outerPage_not_mem_openTube {q : ℂ} (hq : ‖q‖ = 8) :
    GeneratorOutsideSurface.outsideSurface s (GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) ∉
      range (openTube s (rho_protected s)) := by
  rintro ⟨y, hy⟩
  have hw : (y.2 : ℂ) ∈ closedBall (0 : ℂ) (ExplicitProtectedTube.radius s) :=
    closedBall_subset_closedBall (rho_protected s).le (ball_subset_closedBall y.2.2)
  apply ExplicitProtectedTube.tube_avoids_collar s (y.1, ⟨(y.2 : ℂ), hw⟩)
  have he : ((ExplicitProtectedTube.tube s (y.1, ⟨(y.2 : ℂ), hw⟩) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s) = ((outerPage s hq : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
        GlobalSelfPlumbing.Space s) := by
    unfold outerPage
    rw [← hy]
    rfl
  rw [he]
  refine ⟨((⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩, ⟨GlobalSelfPlumbing.normalRadius •
    ((GeneratorOutsideSurface.surfacePhase s (GeneratorOutsideSurface.outerBase
      ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩) : Circle) : ℂ), rim_circle_mem _⟩), 0), ?_⟩
  rw [GlobalPlumbingCollar.collar_zero]
  rfl

theorem injective_keptLower : Function.Injective (keptLower s) := (isClosedEmbedding_keptLower s).injective

theorem mem_refPants_of_norm_eight {q : ℂ} (hq : ‖q‖ = 8) : q ∈ refPants := by
  refine ⟨mem_closedBall_zero_iff.2 hq.le, ?_⟩
  rintro (h | h)
  · rw [mem_ball, dist_eq_norm] at h
    have := norm_sub_norm_le q 1
    rw [norm_one, hq] at this
    linarith
  · rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
    have := norm_sub_norm_le q (-1)
    rw [norm_neg, norm_one, hq, sub_neg_eq_add] at this
    linarith

theorem Straight.outer (S : Straight s) (q : ℂ) (hq : ‖q‖ = 8) :
    ((S.toFun q : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hq := by
  have hmem := mem_refPants_of_norm_eight hq
  rw [S.toFun_of_mem hmem]
  have hz : zPt S.G q = (3 / 8 : ℝ) • q := by
    unfold zPt
    rw [G_symm_fix S.fix (by rw [LinearIsometryEquiv.norm_map, norm_smul, hq]; norm_num),
      LinearIsometryEquiv.symm_apply_apply]
  let o : outsideKeptSet s (rho_protected s) :=
    ⟨GeneratorOutsideSurface.outerBase ⟨(3 / 8 : ℝ) • q, outer_three_mem hq⟩, outerPage_not_mem_openTube (s := s) hq⟩
  have hpo : pPt S.G S.fix q (norm_le_of_mem_refPants hmem) =
      outsideMap s (rho_pos s) (rho_protected s) (rho_le_ribbon s) o := by
    apply (Φ s).injective
    apply Subtype.ext
    rw [Φ_pPt, Φ_outsideMap, hz]
    rfl
  have hk : S.kept hmem = outsideKeptInclusion s (rho_protected s) o := by
    apply injective_keptLower
    rw [S.keptLower_kept, hpo]
    rfl
  change ((S.kept hmem : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = _
  rw [hk]
  rfl

/-- The scaled coface edge point on the unit circle. -/
def edgePt (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) : closedBall (0 : E2) 1 :=
  ⟨rep ((1 / 2 : ℝ) • (z : ℂ)), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_smul, hz]; norm_num⟩

theorem norm_edgePt (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) : ‖(edgePt z hz : E2)‖ = 1 := by
  change ‖rep ((1 / 2 : ℝ) • (z : ℂ))‖ = 1
  rw [LinearIsometryEquiv.norm_map, norm_smul, hz]; norm_num

theorem toHandle_edgePt (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    toHandle (edgePt z hz) = ⟨(AddCircle.homeomorphCircle one_ne_zero (loopOf z hz) : Circle), by simp⟩ := by
  apply Subtype.ext
  change rep.symm (rep ((1 / 2 : ℝ) • (z : ℂ))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, homeomorphCircle_loopOf]

theorem norm_hole_term (rN : Bool) (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    ‖((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) * baseConj s (gaugeNormal rN z)‖ = 1 / 32 := by
  rw [norm_mul, Complex.norm_real, norm_baseConj, norm_gaugeNormal, hz, Real.norm_of_nonneg
    (by norm_num [BingShrinking.Whitehead.wtr])]
  norm_num [BingShrinking.Whitehead.wtr]

theorem refHoleI_mem (rN : Bool) (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    refHoleI s rN z ∈ refPants := by
  have hn := norm_hole_term (s := s) rN z hz
  unfold refHoleI
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have := norm_add_le (1 : ℂ) (((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) * baseConj s (gaugeNormal rN z))
    rw [norm_one, hn] at this
    linarith
  · rintro (h | h)
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn] at h; exact lt_irrefl _ h
    · rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
      have := norm_sub_norm_le ((1 : ℂ) + 1) (-(((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s (gaugeNormal rN z)))
      rw [norm_neg, hn, show (1 : ℂ) + 1 - -(((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s (gaugeNormal rN z)) = 1 + ((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s (gaugeNormal rN z) + 1 by ring] at this
      have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
      rw [h2] at this
      linarith

theorem refHoleIII_mem (rN : Bool) (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    refHoleIII s rN z ∈ refPants := by
  have hn : ‖((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) * baseConj s ((starRingEnd ℂ) (gaugeNormal rN z))‖ = 1 / 32 := by
    rw [norm_mul, Complex.norm_real, norm_baseConj, Complex.norm_conj, norm_gaugeNormal, hz,
      Real.norm_of_nonneg (by norm_num [BingShrinking.Whitehead.wtr])]
    norm_num [BingShrinking.Whitehead.wtr]
  unfold refHoleIII
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have := norm_add_le (-1 : ℂ) (((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
      baseConj s ((starRingEnd ℂ) (gaugeNormal rN z)))
    rw [norm_neg, norm_one, hn] at this
    linarith
  · rintro (h | h)
    · rw [mem_ball, dist_eq_norm] at h
      have := norm_sub_norm_le ((-1 : ℂ) - 1) (-(((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s ((starRingEnd ℂ) (gaugeNormal rN z))))
      rw [norm_neg, hn, show (-1 : ℂ) - 1 - -(((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s ((starRingEnd ℂ) (gaugeNormal rN z))) = -1 + ((4 * BingShrinking.Whitehead.wtr : ℝ) : ℂ) *
        baseConj s ((starRingEnd ℂ) (gaugeNormal rN z)) - 1 by ring] at this
      have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
      rw [h2] at this
      linarith
    · rw [mem_ball, dist_eq_norm, sub_neg_eq_add, neg_add_cancel_comm, hn] at h
      exact lt_irrefl _ h

theorem Straight.holeI (S : Straight s) (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    S.toFun (refHoleI s (chosenRN s S.LA) z) = pageChart s (loopOf z hz, leftEdge s) := by
  have hmem := refHoleI_mem (s := s) (chosenRN s S.LA) z hz
  rw [S.toFun_of_mem hmem]
  have hG : rep ((3 / 8 : ℝ) • refHoleI s (chosenRN s S.LA) z) = S.G (ιE s false (edgePt z hz)) := by
    rw [tgt_holeI s S.hLA z, S.bdA _ (norm_edgePt z hz)]
    rfl
  have hzP : zPt S.G (refHoleI s (chosenRN s S.LA) z) = (Φ s (capPt s false (toHandle (edgePt z hz))) : ℂ) := by
    unfold zPt
    rw [hG, Homeomorph.symm_apply_apply]
    unfold ιE
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hpP : pPt S.G S.fix _ (norm_le_of_mem_refPants hmem) = capPt s false (toHandle (edgePt z hz)) := by
    apply (Φ s).injective
    apply Subtype.ext
    rw [Φ_pPt, hzP]
  have hk : S.kept hmem = keptAt s (false, loopOf z hz) := by
    apply injective_keptLower
    rw [S.keptLower_kept, hpP, toHandle_edgePt, capPt_circle]
  apply Subtype.ext
  change ((S.kept hmem : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = _
  rw [hk]
  rfl

theorem Straight.holeIII (S : Straight s) (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) :
    S.toFun (refHoleIII s (chosenRN s S.LA) z) = pageChart s (loopOf z hz, rightEdge s) := by
  have hmem := refHoleIII_mem (s := s) (chosenRN s S.LA) z hz
  rw [S.toFun_of_mem hmem]
  have hG : rep ((3 / 8 : ℝ) • refHoleIII s (chosenRN s S.LA) z) = S.G (ιE s true (edgePt z hz)) := by
    rw [tgt_holeIII s S.hLA S.hLB S.ne z, S.bdB _ (norm_edgePt z hz)]
    rfl
  have hzP : zPt S.G (refHoleIII s (chosenRN s S.LA) z) = (Φ s (capPt s true (toHandle (edgePt z hz))) : ℂ) := by
    unfold zPt
    rw [hG, Homeomorph.symm_apply_apply]
    unfold ιE
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hpP : pPt S.G S.fix _ (norm_le_of_mem_refPants hmem) = capPt s true (toHandle (edgePt z hz)) := by
    apply (Φ s).injective
    apply Subtype.ext
    rw [Φ_pPt, hzP]
  have hk : S.kept hmem = keptAt s (true, loopOf z hz) := by
    apply injective_keptLower
    rw [S.keptLower_kept, hpP, toHandle_edgePt, capPt_circle]
  apply Subtype.ext
  change ((S.kept hmem : Kept s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = _
  rw [hk]
  rfl

/-- **The planar pants map of the straightening.** -/
def Straight.pantsMap (S : Straight s) : PantsMap s (chosenRN s S.LA) where
  toFun := S.toFun
  continuousOn := S.continuousOn
  injOn := S.injOn
  mem_kept := S.mem_kept
  outer := S.outer
  holeI := S.holeI
  holeIII := S.holeIII

variable (s) in
/-- **E1.3c: a planar pants map exists**, for the gauge normal bit chosen by the straightening. -/
theorem exists_pantsMap : ∃ rN : Bool, Nonempty (PantsMap s rN) := by
  obtain ⟨S⟩ := nonempty_straight s
  exact ⟨chosenRN s S.LA, ⟨S.pantsMap⟩⟩

end PantsBuild

end Poincare4D.ActualBoundaryPsi
