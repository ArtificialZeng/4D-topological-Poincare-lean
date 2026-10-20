import ActualBoundaryPsiCellMaps
import ActualBoundaryPsiChartH
import ActualBoundaryPsiPantsSurj

/-!
# E2.7j: the outside part of the source chart, as page points

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart `A'` (torus model to page). The two cell maps of receipt 72 carry the
torus outside region `Q \ ball c₀ (1/40)` onto the library outside kept region in base coordinates. Composing with the
library outside surface gives page points.

* `mem_keptPage_iff`: a page point is kept iff it avoids the library open `ρ`-tube.
* `outsidePage`: the library outside surface as page points.
  - `Dρ_kept`: points of the library kept region give kept page points.
  - `mem_basePage_image`: every kept outside page point arises this way.
* **`oChart`**, the outside chart: the receipt 72 cell maps, pasted along the two cuts.
  - `continuousOn_oChart`: it is continuous on `Q \ ball c₀ (1/40)`.
  - `injOn_oChart`: it is injective there.
  - `image_oChart`: its image is exactly the kept outside page points.

Not claimed: the boundary values against the Hopf piece and the markings (next part), the pasted chart `A`, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge

local notation "rp" => GeneratorOutsideCutQuad.repr

variable (s : Bool)

/-! ### Kept page points -/

theorem pageChart_mem_openTube (y : loopCircle × Strip s) (hy : |(y.2 : ℝ)| < rho s) :
    ((pageChart s y : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∈
      range (GeneratorCompression.openTube s (rho_protected s)) :=
  ⟨(y.1, ⟨((y.2 : ℝ) : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hy⟩), rfl⟩

/-- **A page point is kept iff it avoids the library open `ρ`-tube.** -/
theorem mem_keptPage_iff (p : Page s) :
    p ∈ keptPage s ↔ (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∉
      range (GeneratorCompression.openTube s (rho_protected s)) := by
  refine ⟨page_not_mem_openTube, fun hp y hy => ?_⟩
  by_contra h
  apply hp
  rw [← hy]
  exact pageChart_mem_openTube s y (not_le.mp h)

/-! ### The outside surface as page points -/

theorem outsideSurface_mem_page (z : GlobalSelfPlumbing.outsideBase) :
    ((GeneratorOutsideSurface.outsideSurface s z : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s :=
  (GeneratorSeifertSurface.outsideInclusion_mem_surfaceSet s _).mpr rfl

/-- The library outside surface over a base point, as a page point. -/
def outsidePage (z : GlobalSelfPlumbing.outsideBase) : Page s :=
  ⟨GeneratorOutsideSurface.outsideSurface s z, outsideSurface_mem_page s z⟩

theorem continuous_outsidePage : Continuous (outsidePage s) :=
  (GeneratorOutsideSurface.outsideSurface s).continuous.subtype_mk _

theorem outsidePage_injective : Function.Injective (outsidePage s) := fun _ _ h =>
  (GeneratorOutsideSurface.isClosedEmbedding_outsideSurface s).injective (congrArg Subtype.val h)

/-- The library outside kept region, in base coordinates. -/
def Dρ : Set ℂ := closedBall (0 : ℂ) 3 \ interior (GeneratorOutsideFilledBand.filledBand (rho_le_ribbon s))

theorem Dρ_base {z : ℂ} (hz : z ∈ Dρ s) : z ∈ GlobalSelfPlumbing.outsideBase :=
  GeneratorOutsideKeptHomeomorph.outsideBase_of_not_interior (rho_le_ribbon s) hz.1 hz.2

theorem range_keptPlane_ρ :
    range (GeneratorOutsideKeptHomeomorph.keptPlane s (rho_protected s)) = Dρ s :=
  GeneratorOutsideKeptHomeomorph.range_keptPlane s (rho_pos s) (rho_lt_pi_chart s) (rho_protected s) (rho_le_ribbon s)

/-- **A point of the library kept region gives a kept page point.** -/
theorem Dρ_kept {z : ℂ} (hz : z ∈ Dρ s) : outsidePage s ⟨z, Dρ_base s hz⟩ ∈ keptPage s := by
  rw [mem_keptPage_iff]
  obtain ⟨p, hp⟩ : z ∈ range (GeneratorOutsideKeptHomeomorph.keptPlane s (rho_protected s)) := by
    rw [range_keptPlane_ρ]; exact hz
  have he : (p.val : GlobalSelfPlumbing.outsideBase) = ⟨z, Dρ_base s hz⟩ := Subtype.ext hp
  have h := p.property
  rw [he] at h
  exact h

/-- A fixed page point, used off the kept region. -/
def basePt : Page s := pageChart s (0, ⟨0, by have := rho_pos s; constructor <;> (unfold rhoTwo; linarith)⟩)

open Classical in
/-- The outside page point over a base point of the kept region (a fixed point elsewhere). -/
def basePage (z : ℂ) : Page s := if h : z ∈ Dρ s then outsidePage s ⟨z, Dρ_base s h⟩ else basePt s

theorem basePage_of_mem {z : ℂ} (h : z ∈ Dρ s) : basePage s z = outsidePage s ⟨z, Dρ_base s h⟩ := by
  unfold basePage; rw [dite_eq_left h]

theorem continuousOn_basePage : ContinuousOn (basePage s) (Dρ s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (Dρ s).domRestrict (basePage s) = fun z : Dρ s => outsidePage s ⟨z, Dρ_base s z.2⟩ := by
    funext z; exact basePage_of_mem s z.2
  rw [this]
  exact (continuous_outsidePage s).comp (continuous_subtype_val.subtype_mk _)

theorem injOn_basePage : InjOn (basePage s) (Dρ s) := by
  intro a ha b hb h
  rw [basePage_of_mem s ha, basePage_of_mem s hb] at h
  exact congrArg Subtype.val (outsidePage_injective s h)

theorem basePage_kept {z : ℂ} (h : z ∈ Dρ s) : basePage s z ∈ keptPage s := by
  rw [basePage_of_mem s h]; exact Dρ_kept s h

/-- **Every kept outside page point is a base page point.** -/
theorem mem_basePage_image {p : Page s} (hp : p ∈ keptPage s) {q : GlobalSelfPlumbing.Outside}
    (hq : ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      GlobalSelfPlumbing.outsideInclusion s q) : p ∈ basePage s '' Dρ s := by
  have hcond : GeneratorSeifertSurface.outsideCondition s q := by
    have := p.2; rw [hq] at this; exact (GeneratorSeifertSurface.outsideInclusion_mem_surfaceSet s q).mp this
  have hp' : p = outsidePage s q.1 := by
    apply Subtype.ext; apply Subtype.ext
    rw [hq]
    show GlobalSelfPlumbing.outsideInclusion s q = GlobalSelfPlumbing.outsideInclusion s (q.1, _)
    congr 1
    exact Prod.ext rfl (Subtype.ext hcond)
  have hkept : q.1 ∈ GeneratorOutsideCutSource.outsideKeptSet s (rho_protected s) := by
    intro hin
    rw [mem_keptPage_iff] at hp
    exact hp (by rw [hp']; exact hin)
  have hz : (q.1 : ℂ) ∈ Dρ s := by
    rw [← range_keptPlane_ρ]
    exact ⟨⟨q.1, hkept⟩, rfl⟩
  refine ⟨q.1, hz, ?_⟩
  rw [basePage_of_mem s hz, hp']


/-! ### The outside chart -/

section ochart

open OutsideCells

abbrev Lupρ : Set Schoenflies.Plane := OutsideCells.Lup (rho_pos s) (rho_le_ribbon s)
abbrev Ldnρ : Set Schoenflies.Plane := OutsideCells.Ldn (rho_pos s) (rho_le_ribbon s)

/-- The receipt 72 cell map of the lower-right torus cell, at the actual radius. -/
def Fup : Schoenflies.Plane ≃ₜ Schoenflies.Plane :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose
/-- The receipt 72 cell map of the upper-left torus cell, at the actual radius. -/
def Fdn : Schoenflies.Plane ≃ₜ Schoenflies.Plane :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose

theorem Fup_img : Fup s '' closure (Schoenflies.inside Target.Lu) = closure (Schoenflies.inside (Lupρ s)) :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.1
theorem Fup_Iu : ∀ t ∈ unitInterval, Fup s (lift Target.gIu t) = lift semiU t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.1
theorem Fup_K2 : ∀ t ∈ unitInterval, Fup s (Target.tK2 t) = lift kapL t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.1
theorem Fup_BR : ∀ t ∈ unitInterval, Fup s (lift Target.gBR t) = lift (aUL (rho s)) t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.1
theorem Fup_RS : ∀ t ∈ unitInterval,
    Fup s (lift Target.gRS t) = lift (GeneratorOutsideCutQuad.edge (rho_pos s) (rho_le_ribbon s) false) t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.1
theorem Fup_TR : ∀ t ∈ unitInterval, Fup s (lift Target.gTR t) = lift (aUR (rho s)) t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.2.1
theorem Fup_K1 : ∀ t ∈ unitInterval, Fup s (lift Target.gK1 t) = lift kapR t :=
  (OutsideCells.cell_up (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.2.2

theorem Fdn_img : Fdn s '' closure (Schoenflies.inside Target.Ld) = closure (Schoenflies.inside (Ldnρ s)) :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.1
theorem Fdn_K1 : ∀ t ∈ unitInterval, Fdn s (lift Target.gK1 t) = lift kapR t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.1
theorem Fdn_TL : ∀ t ∈ unitInterval, Fdn s (lift Target.gTL t) = lift (aDR (rho s)) t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.1
theorem Fdn_LS : ∀ t ∈ unitInterval,
    Fdn s (lift Target.gLS t) = lift (GeneratorOutsideCutQuad.edge (rho_pos s) (rho_le_ribbon s) true) t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.1
theorem Fdn_BL : ∀ t ∈ unitInterval, Fdn s (lift Target.gBL t) = lift (aDL (rho s)) t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.1
theorem Fdn_K2 : ∀ t ∈ unitInterval, Fdn s (Target.tK2 t) = lift kapL t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.2.1
theorem Fdn_Id : ∀ t ∈ unitInterval, Fdn s (lift Target.gId t) = lift semiD t :=
  (OutsideCells.cell_dn (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)).choose_spec.2.2.2.2.2.2

/-- The torus outside region (unsheared coordinates). -/
def Oreg : Set ℂ := Target.closedRect \ ball Target.c0 (1 / 40)

theorem mem_Oreg_iff {w : ℂ} :
    w ∈ Oreg ↔ rp w ∈ closure (Schoenflies.inside Target.Lu) ∨ rp w ∈ closure (Schoenflies.inside Target.Ld) := by
  have h := Target.target_cells.1
  constructor
  · intro hw
    have : rp w ∈ rp '' Oreg := ⟨w, hw, rfl⟩
    rw [Oreg, h] at this; exact this
  · intro hw
    have : rp w ∈ rp '' Oreg := by rw [Oreg, h]; exact hw
    obtain ⟨w', hw', he⟩ := this
    rwa [OutsideCells.repr_inj he] at hw'

theorem mem_eK1_lift {v : Schoenflies.Plane} (hv : v ∈ Target.eK1) : ∃ t ∈ unitInterval, lift Target.gK1 t = v := by
  have hv' : v ∈ lift Target.gK1 '' unitInterval := by rw [Target.img Target.gK1 Target.range_gK1]; exact hv
  obtain ⟨t, ht, h⟩ := hv'; exact ⟨t, ht, h⟩

theorem mem_eK2_lift {v : Schoenflies.Plane} (hv : v ∈ Target.eK2) : ∃ t ∈ unitInterval, Target.tK2 t = v := by
  have hv' : v ∈ Target.tK2 '' unitInterval := by rw [Target.image_tK2]; exact hv
  obtain ⟨t, ht, h⟩ := hv'; exact ⟨t, ht, h⟩

/-- **On the two cuts the two cell maps agree.** -/
theorem Fup_eq_Fdn {v : Schoenflies.Plane} (hv : v ∈ Target.eK1 ∪ Target.eK2) : Fup s v = Fdn s v := by
  rcases hv with hv | hv
  · obtain ⟨t, ht, rfl⟩ := mem_eK1_lift hv; rw [Fup_K1 s t ht, Fdn_K1 s t ht]
  · obtain ⟨t, ht, rfl⟩ := mem_eK2_lift hv; rw [Fup_K2 s t ht, Fdn_K2 s t ht]

/-- A point carried onto a page cut lies on a torus cut. -/
theorem Fup_cut {x : Schoenflies.Plane} (h : Fup s x ∈ eKR ∪ eKL) : x ∈ Target.eK1 ∪ Target.eK2 := by
  rcases h with h | h
  · rw [eKR, ← image_lift] at h
    obtain ⟨t, ht, he⟩ := h
    have : x = lift Target.gK1 t := (Fup s).injective (by rw [Fup_K1 s t ht, he])
    rw [this]; left
    have hm : lift Target.gK1 t ∈ lift Target.gK1 '' unitInterval := ⟨t, ht, rfl⟩
    rw [Target.img Target.gK1 Target.range_gK1] at hm; exact hm
  · rw [eKL, ← image_lift] at h
    obtain ⟨t, ht, he⟩ := h
    have : x = Target.tK2 t := (Fup s).injective (by rw [Fup_K2 s t ht, he])
    rw [this]; right
    have hm : Target.tK2 t ∈ Target.tK2 '' unitInterval := ⟨t, ht, rfl⟩
    rw [Target.image_tK2] at hm; exact hm

theorem src_sub {v : Schoenflies.Plane}
    (hv : v ∈ closure (Schoenflies.inside (Lupρ s)) ∨ v ∈ closure (Schoenflies.inside (Ldnρ s))) :
    GeneratorOutsideCutQuad.repr.symm v ∈ Dρ s := by
  have h := OutsideCells.outside_region_eq (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)
  have hv' : v ∈ rp '' Dρ s := by rw [Dρ, h]; exact hv
  obtain ⟨z, hz, rfl⟩ := hv'
  rw [GeneratorOutsideCutQuad.repr.symm_apply_apply]; exact hz

theorem up_src {w : ℂ} (h : rp w ∈ closure (Schoenflies.inside Target.Lu)) :
    Fup s (rp w) ∈ closure (Schoenflies.inside (Lupρ s)) := by
  rw [← Fup_img s]; exact ⟨_, h, rfl⟩

theorem dn_src {w : ℂ} (h : rp w ∈ closure (Schoenflies.inside Target.Ld)) :
    Fdn s (rp w) ∈ closure (Schoenflies.inside (Ldnρ s)) := by
  rw [← Fdn_img s]; exact ⟨_, h, rfl⟩

open Classical in
/-- **The outside chart**: the two cell maps, pasted along the cuts, then the library outside surface. -/
def oChart (w : ℂ) : Page s :=
  if rp w ∈ closure (Schoenflies.inside Target.Lu) then basePage s (GeneratorOutsideCutQuad.repr.symm (Fup s (rp w)))
  else basePage s (GeneratorOutsideCutQuad.repr.symm (Fdn s (rp w)))

theorem oChart_up {w : ℂ} (h : rp w ∈ closure (Schoenflies.inside Target.Lu)) :
    oChart s w = basePage s (GeneratorOutsideCutQuad.repr.symm (Fup s (rp w))) := by
  unfold oChart; rw [ite_eq_left h]

theorem oChart_dn {w : ℂ} (h : rp w ∈ closure (Schoenflies.inside Target.Ld)) :
    oChart s w = basePage s (GeneratorOutsideCutQuad.repr.symm (Fdn s (rp w))) := by
  unfold oChart
  by_cases hu : rp w ∈ closure (Schoenflies.inside Target.Lu)
  · have hc : rp w ∈ Target.eK1 ∪ Target.eK2 := by rw [← Target.target_cells.2]; exact ⟨hu, h⟩
    rw [ite_eq_left hu, Fup_eq_Fdn s hc]
  · rw [ite_eq_right hu]

theorem isClosed_up : IsClosed {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Lu)} :=
  isClosed_closure.preimage GeneratorOutsideCutQuad.repr.continuous
theorem isClosed_dn : IsClosed {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Ld)} :=
  isClosed_closure.preimage GeneratorOutsideCutQuad.repr.continuous

theorem Oreg_eq : Oreg = {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Lu)} ∪
    {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Ld)} := by
  ext w; exact mem_Oreg_iff

/-- **The outside chart is continuous on the torus outside region.** -/
theorem continuousOn_oChart : ContinuousOn (oChart s) Oreg := by
  rw [Oreg_eq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_up isClosed_dn
  · have hc : ContinuousOn (fun w => basePage s (GeneratorOutsideCutQuad.repr.symm (Fup s (rp w))))
        {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Lu)} :=
      (continuousOn_basePage s).comp (GeneratorOutsideCutQuad.repr.symm.continuous.comp
        ((Fup s).continuous.comp GeneratorOutsideCutQuad.repr.continuous)).continuousOn
        (fun w hw => src_sub s (Or.inl (up_src s hw)))
    exact hc.congr (fun w hw => oChart_up s hw)
  · have hc : ContinuousOn (fun w => basePage s (GeneratorOutsideCutQuad.repr.symm (Fdn s (rp w))))
        {w : ℂ | rp w ∈ closure (Schoenflies.inside Target.Ld)} :=
      (continuousOn_basePage s).comp (GeneratorOutsideCutQuad.repr.symm.continuous.comp
        ((Fdn s).continuous.comp GeneratorOutsideCutQuad.repr.continuous)).continuousOn
        (fun w hw => src_sub s (Or.inr (dn_src s hw)))
    exact hc.congr (fun w hw => oChart_dn s hw)

theorem base_inj {a b : Schoenflies.Plane}
    (ha : a ∈ closure (Schoenflies.inside (Lupρ s)) ∨ a ∈ closure (Schoenflies.inside (Ldnρ s)))
    (hb : b ∈ closure (Schoenflies.inside (Lupρ s)) ∨ b ∈ closure (Schoenflies.inside (Ldnρ s)))
    (h : basePage s (GeneratorOutsideCutQuad.repr.symm a) = basePage s (GeneratorOutsideCutQuad.repr.symm b)) :
    a = b := by
  have := injOn_basePage s (src_sub s ha) (src_sub s hb) h
  simpa using congrArg GeneratorOutsideCutQuad.repr this

theorem cross {w w' : ℂ} (hu : rp w ∈ closure (Schoenflies.inside Target.Lu))
    (hd : rp w' ∈ closure (Schoenflies.inside Target.Ld)) (he : Fup s (rp w) = Fdn s (rp w')) : w = w' := by
  have hcut : Fup s (rp w) ∈ eKR ∪ eKL := by
    rw [← OutsideCells.cells_inter (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)]
    exact ⟨up_src s hu, he ▸ dn_src s hd⟩
  have h1 := Fup_eq_Fdn s (Fup_cut s hcut)
  rw [h1] at he
  exact OutsideCells.repr_inj ((Fdn s).injective he)

/-- **The outside chart is injective on the torus outside region.** -/
theorem injOn_oChart : InjOn (oChart s) Oreg := by
  intro w hw w' hw' h
  rcases mem_Oreg_iff.mp hw with hu | hd <;> rcases mem_Oreg_iff.mp hw' with hu' | hd'
  · rw [oChart_up s hu, oChart_up s hu'] at h
    exact OutsideCells.repr_inj ((Fup s).injective
      (base_inj s (Or.inl (up_src s hu)) (Or.inl (up_src s hu')) h))
  · rw [oChart_up s hu, oChart_dn s hd'] at h
    exact cross s hu hd' (base_inj s (Or.inl (up_src s hu)) (Or.inr (dn_src s hd')) h)
  · rw [oChart_dn s hd, oChart_up s hu'] at h
    exact (cross s hu' hd (base_inj s (Or.inl (up_src s hu')) (Or.inr (dn_src s hd)) h.symm)).symm
  · rw [oChart_dn s hd, oChart_dn s hd'] at h
    exact OutsideCells.repr_inj ((Fdn s).injective
      (base_inj s (Or.inr (dn_src s hd)) (Or.inr (dn_src s hd')) h))

/-- **The image of the outside chart is exactly the library outside kept region, as page points.** -/
theorem image_oChart : oChart s '' Oreg = basePage s '' Dρ s := by
  ext p; constructor
  · rintro ⟨w, hw, rfl⟩
    rcases mem_Oreg_iff.mp hw with hu | hd
    · rw [oChart_up s hu]; exact ⟨_, src_sub s (Or.inl (up_src s hu)), rfl⟩
    · rw [oChart_dn s hd]; exact ⟨_, src_sub s (Or.inr (dn_src s hd)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : rp z ∈ closure (Schoenflies.inside (Lupρ s)) ∪ closure (Schoenflies.inside (Ldnρ s)) := by
      rw [← OutsideCells.outside_region_eq (rho_pos s) (rho_lt_pi_chart s) (rho_le_ribbon s)]; exact ⟨z, hz, rfl⟩
    rcases hz' with hu | hd
    · rw [← Fup_img s] at hu
      obtain ⟨v, hv, hFv⟩ := hu
      have hv' : rp (GeneratorOutsideCutQuad.repr.symm v) ∈ closure (Schoenflies.inside Target.Lu) := by
        rw [GeneratorOutsideCutQuad.repr.apply_symm_apply]; exact hv
      refine ⟨GeneratorOutsideCutQuad.repr.symm v, mem_Oreg_iff.mpr (Or.inl hv'), ?_⟩
      rw [oChart_up s hv', GeneratorOutsideCutQuad.repr.apply_symm_apply, hFv,
        GeneratorOutsideCutQuad.repr.symm_apply_apply]
    · rw [← Fdn_img s] at hd
      obtain ⟨v, hv, hFv⟩ := hd
      have hv' : rp (GeneratorOutsideCutQuad.repr.symm v) ∈ closure (Schoenflies.inside Target.Ld) := by
        rw [GeneratorOutsideCutQuad.repr.apply_symm_apply]; exact hv
      refine ⟨GeneratorOutsideCutQuad.repr.symm v, mem_Oreg_iff.mpr (Or.inr hv'), ?_⟩
      rw [oChart_dn s hv', GeneratorOutsideCutQuad.repr.apply_symm_apply, hFv,
        GeneratorOutsideCutQuad.repr.symm_apply_apply]

end ochart


/-! ### The boundary values of the outside chart -/

section values

open OutsideCells

theorem outsidePage_congr {z w : GlobalSelfPlumbing.outsideBase} (h : (z : ℂ) = w) : outsidePage s z = outsidePage s w := by
  rw [Subtype.ext h]

/-- The library port gluing, as page points. -/
theorem annulusPage_port (b : Bool) (c : Circle) :
    annulusPage s (GeneratorAnnulusCut.portSigma b, c) = outsidePage s (GeneratorLocalPortOutside.basePoint s b c) :=
  Subtype.ext (GeneratorLocalPortOutside.annulus_port_outsideSurface s b c)

theorem kHinv_lo {X : ℝ} (h : X ≤ 1 / 8) :
    kHinv s X = (Real.pi / 2 + rho s / 2) + (X + 1 / 4) / (3 / 8) * (3 * Real.pi / 2 - rho s / 2) := by
  unfold kHinv; rw [ite_eq_left h]

theorem kHinv_hi {X : ℝ} (h : 1 / 8 ≤ X) :
    kHinv s X = 2 * Real.pi + (X - 1 / 8) / (1 / 8) * (Real.pi / 2 - rho s / 2) := by
  unfold kHinv
  by_cases h' : X ≤ 1 / 8
  · rw [ite_eq_left h']
    have : X = 1 / 8 := le_antisymm h' h
    subst this; ring
  · rw [ite_eq_right h']

theorem Lu_sub : Target.Lu ⊆ closure (Schoenflies.inside Target.Lu) :=
  OutsideCells.subset_closure_inside Target.jc_Lu

theorem jc_Ld : Schoenflies.IsJordanCurve Target.Ld := by
  rw [← Target.image_gDn]; exact ⟨_, Target.loop_gDn, rfl⟩

theorem Ld_sub : Target.Ld ⊆ closure (Schoenflies.inside Target.Ld) :=
  OutsideCells.subset_closure_inside jc_Ld

/-- The value of the outside chart on a piece of the lower-right cell boundary. -/
theorem oChart_of_up {g c : C(unitInterval, ℂ)} {u : ℝ} (hu : u ∈ unitInterval)
    (hmem : rp (g ⟨u, hu⟩) ∈ closure (Schoenflies.inside Target.Lu)) (hF : Fup s (lift g u) = lift c u) :
    ∃ h : c ⟨u, hu⟩ ∈ Dρ s, oChart s (g ⟨u, hu⟩) = outsidePage s ⟨c ⟨u, hu⟩, Dρ_base s h⟩ := by
  have hsrc := src_sub s (Or.inl (up_src s hmem))
  rw [← lift_apply g hu, hF, lift_apply c hu, GeneratorOutsideCutQuad.repr.symm_apply_apply] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [oChart_up s hmem, ← lift_apply g hu, hF, lift_apply c hu, GeneratorOutsideCutQuad.repr.symm_apply_apply,
    basePage_of_mem s hsrc]

/-- The value of the outside chart on a piece of the upper-left cell boundary. -/
theorem oChart_of_dn {g c : C(unitInterval, ℂ)} {u : ℝ} (hu : u ∈ unitInterval)
    (hmem : rp (g ⟨u, hu⟩) ∈ closure (Schoenflies.inside Target.Ld)) (hF : Fdn s (lift g u) = lift c u) :
    ∃ h : c ⟨u, hu⟩ ∈ Dρ s, oChart s (g ⟨u, hu⟩) = outsidePage s ⟨c ⟨u, hu⟩, Dρ_base s h⟩ := by
  have hsrc := src_sub s (Or.inr (dn_src s hmem))
  rw [← lift_apply g hu, hF, lift_apply c hu, GeneratorOutsideCutQuad.repr.symm_apply_apply] at hsrc
  refine ⟨hsrc, ?_⟩
  rw [oChart_dn s hmem, ← lift_apply g hu, hF, lift_apply c hu, GeneratorOutsideCutQuad.repr.symm_apply_apply,
    basePage_of_mem s hsrc]

theorem mem_piece {g : C(unitInterval, ℂ)} {S : Set ℂ} (h : range g = S) (u : unitInterval) : rp (g u) ∈ rp '' S :=
  ⟨g u, h ▸ ⟨u, rfl⟩, rfl⟩

theorem exp_eq_of_eq {a b : ℝ} (h : a = b) : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
  rw [h]

theorem exp_eq_of_sub {a b : ℝ} (h : a = b + 2 * Real.pi) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) :=
  (exp_I_eq_iff a b).mpr ⟨1, by rw [h]; push_cast; ring⟩

/-- **Top edge: the outside chart is the library port `+1`** at the angle `kHinv X`, as is the Hopf chart at `Y = 0`. -/
theorem oChart_top {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) :
    oChart s ⟨X, 1⟩ = annulusPage s (GeneratorAnnulusCut.portSigma false, Circle.exp (kHinv s X)) := by
  rw [annulusPage_port]
  rcases le_total (1 / 8) X with hX | hX
  · have hu : 8 * (X - 1 / 8) ∈ unitInterval := ⟨by linarith, by linarith⟩
    have hw : (⟨X, 1⟩ : ℂ) = Target.gTR ⟨_, hu⟩ := Complex.ext (by simp [Target.gTR, Target.pT, Target.cTR]; ring)
      (by simp [Target.gTR, Target.pT, Target.cTR])
    have hmem : rp (Target.gTR ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Lu) :=
      Lu_sub (Or.inl (Or.inl (Or.inl (mem_piece Target.range_gTR _))))
    obtain ⟨hD, hv⟩ := oChart_of_up s hu hmem (Fup_TR s _ hu)
    rw [hw, hv]
    apply outsidePage_congr
    rw [GeneratorLocalPortOutside.basePoint_value]
    simp only [aUR, circSeg, ContinuousMap.coe_mk, GeneratorLocalPortOutside.longPhase, Bool.false_eq_true,
      ↓reduceIte, GlobalSelfPlumbing.center, Circle.coe_exp, Complex.real_smul]
    rw [kHinv_hi s hX]
    push_cast
    congr 2
    ring_nf
  · have hu : (1 / 8 - X) * (8 / 3) ∈ unitInterval := ⟨by nlinarith, by nlinarith⟩
    have hw : (⟨X, 1⟩ : ℂ) = Target.gTL ⟨_, hu⟩ := Complex.ext (by simp [Target.gTL, Target.pT, Target.cTL]; ring)
      (by simp [Target.gTL, Target.pT, Target.cTL])
    have hmem : rp (Target.gTL ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Ld) :=
      Ld_sub (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (mem_piece Target.range_gTL _))))))
    obtain ⟨hD, hv⟩ := oChart_of_dn s hu hmem (Fdn_TL s _ hu)
    rw [hw, hv]
    apply outsidePage_congr
    rw [GeneratorLocalPortOutside.basePoint_value]
    simp only [aDR, circSeg, ContinuousMap.coe_mk, GeneratorLocalPortOutside.longPhase, Bool.false_eq_true,
      ↓reduceIte, GlobalSelfPlumbing.center, Circle.coe_exp, Complex.real_smul]
    rw [kHinv_lo s hX]
    push_cast
    congr 2
    ring_nf


/-- The angle shift of the bottom edge: the negative sign reads port `-1` half a turn further. -/
def botShift : ℝ := if s then Real.pi else 0

theorem longPhase_bot (θ : ℝ) :
    GeneratorLocalPortOutside.longPhase s true (Circle.exp (θ + botShift s)) = Circle.exp (Real.pi - θ) := by
  unfold GeneratorLocalPortOutside.longPhase botShift
  simp only [↓reduceIte]
  rw [← Circle.exp_neg, ← Circle.exp_add]
  apply Circle.exp_eq_exp.mpr
  cases s
  · exact ⟨0, by simp [BoundaryPeriodicLocal.phaseConstant]; ring⟩
  · exact ⟨-1, by simp [BoundaryPeriodicLocal.phaseConstant]; ring⟩

/-- **Bottom edge: the outside chart is the library port `-1`** at the angle `kHinv X` (shifted by `π` for the
negative sign). -/
theorem oChart_bot {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) :
    oChart s ⟨X, 1 / 2⟩ = annulusPage s (GeneratorAnnulusCut.portSigma true, Circle.exp (kHinv s X + botShift s)) := by
  rw [annulusPage_port]
  rcases le_total (1 / 8) X with hX | hX
  · have hu : 2 - 8 * X ∈ unitInterval := ⟨by linarith, by linarith⟩
    have hw : (⟨X, 1 / 2⟩ : ℂ) = Target.gBR ⟨_, hu⟩ := Complex.ext (by simp [Target.gBR, Target.cBR, Target.pB]; ring)
      (by simp [Target.gBR, Target.cBR, Target.pB])
    have hmem : rp (Target.gBR ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Lu) :=
      Lu_sub (Or.inl (Or.inr (mem_piece Target.range_gBR _)))
    obtain ⟨hD, hv⟩ := oChart_of_up s hu hmem (Fup_BR s _ hu)
    rw [hw, hv]
    apply outsidePage_congr
    rw [GeneratorLocalPortOutside.basePoint_value, longPhase_bot]
    simp only [aUL, circSeg, ContinuousMap.coe_mk, GlobalSelfPlumbing.center, ↓reduceIte, Circle.coe_exp,
      Complex.real_smul]
    rw [kHinv_hi s hX]
    congr 2
    exact exp_eq_of_sub (by ring)
  · have hu : (X + 1 / 4) * (8 / 3) ∈ unitInterval := ⟨by nlinarith, by nlinarith⟩
    have hw : (⟨X, 1 / 2⟩ : ℂ) = Target.gBL ⟨_, hu⟩ := Complex.ext (by simp [Target.gBL, Target.cBL, Target.pB]; ring)
      (by simp [Target.gBL, Target.cBL, Target.pB])
    have hmem : rp (Target.gBL ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Ld) :=
      Ld_sub (Or.inl (Or.inl (Or.inr (Or.inr (mem_piece Target.range_gBL _)))))
    obtain ⟨hD, hv⟩ := oChart_of_dn s hu hmem (Fdn_BL s _ hu)
    rw [hw, hv]
    apply outsidePage_congr
    rw [GeneratorLocalPortOutside.basePoint_value, longPhase_bot]
    simp only [aDL, circSeg, ContinuousMap.coe_mk, GlobalSelfPlumbing.center, ↓reduceIte, Circle.coe_exp,
      Complex.real_smul]
    rw [kHinv_lo s hX]
    congr 2
    exact exp_eq_of_sub (by ring)

/-- **Outside loop times**: the page strip at loop parameter `Y ∈ [1/2, 1]` is the library outside surface over the
ribbon at outside time `2 - 2Y`. -/
theorem pageChart_outside {Y : ℝ} (h1 : 1 / 2 ≤ Y) (h2 : Y ≤ 1) (x : Strip s)
    (hx : (x : ℝ) ∈ closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    pageChart s (((Y : ℝ) : loopCircle), x) =
      outsidePage s (GeneratorOutsideSurface.ribbonBase (⟨2 - 2 * Y, by constructor <;> linarith⟩, ⟨x, hx⟩)) := by
  apply Subtype.ext
  rw [pageChart_val]
  show ExplicitPeriodicTube.tube s _ = GeneratorOutsideSurface.outsideSurface s _
  rw [ExplicitPeriodicTube.tube_apply, GeneratorOutsideSurface.outsideSurface_ribbon]
  have key : ∀ q : BoundaryPeriodicFamily.Transverse, (q.1 : ℝ) = x → q.2 = 0 →
      BoundaryPeriodicFamily.periodicFamily s (((Y : ℝ) : loopCircle), q) =
        BoundaryPeriodicFamily.outsideFamily s (⟨2 - 2 * Y, by constructor <;> linarith⟩,
          GeneratorOutsideSurface.ribbonParameter ⟨x, hx⟩) := by
    intro q hq1 hq2
    have hq : q = GeneratorOutsideSurface.ribbonParameter ⟨x, hx⟩ := Prod.ext (Subtype.ext hq1) hq2
    subst hq
    rcases eq_or_lt_of_le h1 with hY | hY
    · subst hY
      have h := BoundaryPeriodicInteriorInjectivity.periodicFamily_first s ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
        (GeneratorOutsideSurface.ribbonParameter ⟨x, hx⟩) le_rfl
      rw [h]
      convert BoundaryPeriodicFamily.faces_one s (GeneratorOutsideSurface.ribbonParameter ⟨x, hx⟩) using 3 <;>
        exact Subtype.ext (by norm_num)
    · exact BoundaryPeriodicInteriorInjectivity.periodicFamily_second s ⟨Y, by linarith, h2⟩ _ hY
  refine key _ ?_ ?_
  · exact Complex.ofReal_re (x : ℝ)
  · exact Complex.ofReal_im (x : ℝ)

theorem rho_mem_ribbon : rho s ∈ closedBall (0 : ℝ) GeneratorOutsideRibbon.radius := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (rho_pos s)]; exact rho_le_ribbon s

theorem neg_rho_mem_ribbon : -rho s ∈ closedBall (0 : ℝ) GeneratorOutsideRibbon.radius := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (rho_pos s)]; exact rho_le_ribbon s

/-- **Right side: the outside chart is the kept left strip edge** `pageChart (Y, -ρ)`, for `Y ∈ [1/2, 1]`. -/
theorem oChart_right {Y : ℝ} (h1 : 1 / 2 ≤ Y) (h2 : Y ≤ 1) :
    oChart s ⟨1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), leftEdge s) := by
  have hu : 2 - 2 * Y ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hw : (⟨1 / 4, Y⟩ : ℂ) = Target.gRS ⟨_, hu⟩ := Complex.ext (by simp [Target.gRS, Target.cTR, Target.cBR])
    (by simp [Target.gRS, Target.cTR, Target.cBR]; ring)
  have hmem : rp (Target.gRS ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Lu) :=
    Lu_sub (Or.inl (Or.inl (Or.inr (mem_piece Target.range_gRS _))))
  obtain ⟨hD, hv⟩ := oChart_of_up s hu hmem (Fup_RS s _ hu)
  rw [hw, hv, pageChart_outside s h1 h2 (leftEdge s) (neg_rho_mem_ribbon s)]
  apply outsidePage_congr
  rfl

/-- **Left side: the outside chart is the kept right strip edge** `pageChart (Y, ρ)`, for `Y ∈ [1/2, 1]`. -/
theorem oChart_left {Y : ℝ} (h1 : 1 / 2 ≤ Y) (h2 : Y ≤ 1) :
    oChart s ⟨-1 / 4, Y⟩ = pageChart s (((Y : ℝ) : loopCircle), rightEdge s) := by
  have hu : 2 - 2 * Y ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hw : (⟨-1 / 4, Y⟩ : ℂ) = Target.gLS ⟨_, hu⟩ := Complex.ext (by simp [Target.gLS, Target.cTL, Target.cBL])
    (by simp [Target.gLS, Target.cTL, Target.cBL]; ring)
  have hmem : rp (Target.gLS ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Ld) :=
    Ld_sub (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (mem_piece Target.range_gLS _))))))
  obtain ⟨hD, hv⟩ := oChart_of_dn s hu hmem (Fdn_LS s _ hu)
  rw [hw, hv, pageChart_outside s h1 h2 (rightEdge s) (rho_mem_ribbon s)]
  apply outsidePage_congr
  rfl


/-- **Corner circle: the outside chart is the library outer marking.** The corner point `c₀ + (5q)⁻¹` goes to the
outside surface over `(3/8) q`, for `‖q‖ = 8`. -/
theorem oChart_corner {q : ℂ} (hq : ‖q‖ = 8) :
    ((oChart s (Target.c0 + (5 * q)⁻¹) : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) = outerPage s hq := by
  obtain ⟨β, hgt, hle, hqe⟩ : ∃ β : ℝ, -Real.pi < β ∧ β ≤ Real.pi ∧
      q = ((8 : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
    refine ⟨Complex.arg q, Complex.neg_pi_lt_arg q, Complex.arg_le_pi q, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I q
    rw [hq] at this; push_cast at this ⊢; exact this.symm
  have hinv : (5 * q)⁻¹ = ((1 / 40 : ℝ) : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) := by
    rw [hqe, show (((-β : ℝ) : ℂ) * Complex.I) = -((β : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg]
    have hne : Complex.exp ((β : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    push_cast; ring
  have hthree : (3 / 8 : ℝ) • q = ((3 : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
    rw [hqe, Complex.real_smul]; push_cast; ring
  have hpi := Real.pi_pos
  unfold outerPage
  rcases le_total 0 β with hb | hb
  · have hu : β / Real.pi ∈ unitInterval := ⟨div_nonneg hb hpi.le, (div_le_one hpi).mpr hle⟩
    have ha1 : (0 : ℝ) + (β / Real.pi) * (-Real.pi - 0) = -β := by field_simp; ring
    have ha2 : (0 : ℝ) + (β / Real.pi) * (Real.pi - 0) = β := by field_simp; ring
    have hw : Target.c0 + (5 * q)⁻¹ = Target.gIu ⟨_, hu⟩ := by
      rw [hinv]
      show _ = Target.c0 + ((1 / 40 : ℝ) : ℂ) *
        Complex.exp ((((0 : ℝ) + (β / Real.pi) * (-Real.pi - 0) : ℝ) : ℂ) * Complex.I)
      rw [ha1]
    have hmem : rp (Target.gIu ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Lu) :=
      Lu_sub (Or.inr (Or.inl (Or.inr (mem_piece Target.range_gIu _))))
    obtain ⟨hD, hv⟩ := oChart_of_up s hu hmem (Fup_Iu s _ hu)
    rw [hw, hv]
    show GeneratorOutsideSurface.outsideSurface s _ = GeneratorOutsideSurface.outsideSurface s _
    congr 1
    apply Subtype.ext
    show semiU ⟨_, hu⟩ = (3 / 8 : ℝ) • q
    rw [hthree]
    show (0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp ((((0 : ℝ) + (β / Real.pi) * (Real.pi - 0) : ℝ) : ℂ) *
      Complex.I) = _
    rw [zero_add, ha2]
  · have hu : -β / Real.pi ∈ unitInterval := ⟨div_nonneg (by linarith) hpi.le, (div_le_one hpi).mpr (by linarith)⟩
    have ha1 : (0 : ℝ) + (-β / Real.pi) * (Real.pi - 0) = -β := by field_simp; ring
    have ha2 : (0 : ℝ) + (-β / Real.pi) * (-Real.pi - 0) = β := by field_simp; ring
    have hw : Target.c0 + (5 * q)⁻¹ = Target.gId ⟨_, hu⟩ := by
      rw [hinv]
      show _ = Target.c0 + ((1 / 40 : ℝ) : ℂ) *
        Complex.exp ((((0 : ℝ) + (-β / Real.pi) * (Real.pi - 0) : ℝ) : ℂ) * Complex.I)
      rw [ha1]
    have hmem : rp (Target.gId ⟨_, hu⟩) ∈ closure (Schoenflies.inside Target.Ld) :=
      Ld_sub (Or.inr (mem_piece Target.range_gId _))
    obtain ⟨hD, hv⟩ := oChart_of_dn s hu hmem (Fdn_Id s _ hu)
    rw [hw, hv]
    show GeneratorOutsideSurface.outsideSurface s _ = GeneratorOutsideSurface.outsideSurface s _
    congr 1
    apply Subtype.ext
    show semiD ⟨_, hu⟩ = (3 / 8 : ℝ) • q
    rw [hthree]
    show (0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp ((((0 : ℝ) + (-β / Real.pi) * (-Real.pi - 0) : ℝ) : ℂ) *
      Complex.I) = _
    rw [zero_add, ha2]

end values

end Poincare4D.ActualBoundaryPsi
