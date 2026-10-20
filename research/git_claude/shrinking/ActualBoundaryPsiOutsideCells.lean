import ActualBoundaryPsiOutsideArcs

/-!
# E2.7d: the outside kept region is two Jordan cells

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md` step 4, from the arcs of `ActualBoundaryPsiOutsideArcs`
in the library plane `E2`. The pieces are:
* `P1 = KR ∪ Aup ∪ KL`, the crosscut of the circle `D3` of radius `3`;
* `Aup`, `Adn`, the upper and lower halves of the library contour;
* `A1 = KR ∪ SD ∪ KL`;
* the Jordan curves `Lup = SU ∪ P1` and `Ldn = A1 ∪ Adn`.

Two applications of the general DG crosscut theorem (`PlanarJordan.closed_crosscut_regions`) give:

* **`outside_cells`**: `D3 ∪ inside D3 \ inside Cn = closure (inside Lup) ∪ closure (inside Ldn)`, where `Cn = Aup ∪ Adn`
  is the contour;
* **`cells_inter`**: the two closed cells meet exactly in the two cuts `KR ∪ KL`.

Not claimed: the identification with the library region (next), any map, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells

open Set Metric Topology
open Poincare4D.CoreFramedTubeBridge GeneratorOutsideCutQuad

/-! ### Transfer to `E2` -/

theorem repr_inj {z w : ℂ} (h : GeneratorOutsideCutQuad.repr z = GeneratorOutsideCutQuad.repr w) : z = w :=
  GeneratorOutsideCutQuad.repr.injective h

theorem meet_E {g h : C(unitInterval, ℂ)} {w : ℂ} (H : ∀ t u, g t = h u → g t = w) :
    range (toE g) ∩ range (toE h) ⊆ {GeneratorOutsideCutQuad.repr w} := by
  rintro z ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩
  have := repr_inj hu
  show GeneratorOutsideCutQuad.repr (g t) = _
  rw [H t u this.symm]

theorem disj_E {g h : C(unitInterval, ℂ)} (H : ∀ t u, g t ≠ h u) : range (toE g) ∩ range (toE h) = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨t, rfl⟩ ⟨u, hu⟩
  exact H t u (repr_inj hu).symm

/-! ### The pieces in `E2` -/

section pieces
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)

/-- The curve sets. -/
def eSU : Set E2 := range (toE semiU)
def eSD : Set E2 := range (toE semiD)
def eKR : Set E2 := range (toE kapR)
def eKL : Set E2 := range (toE kapL)
def eAUR (r : ℝ) : Set E2 := range (toE (aUR r))
def eAUL (r : ℝ) : Set E2 := range (toE (aUL r))
def eADR (r : ℝ) : Set E2 := range (toE (aDR r))
def eADL (r : ℝ) : Set E2 := range (toE (aDL r))
def eEF : Set E2 := range (toE (edge hr0 hstrip false))
def eET : Set E2 := range (toE (edge hr0 hstrip true))

/-- The two halves of the contour, the crosscut and the auxiliary arc. -/
def Aup : Set E2 := eAUR r ∪ eEF hr0 hstrip ∪ eAUL r
def Adn : Set E2 := eADR r ∪ eET hr0 hstrip ∪ eADL r
def P1 : Set E2 := eKR ∪ Aup hr0 hstrip ∪ eKL
def A1 : Set E2 := eKR ∪ eSD ∪ eKL

/-- The Jordan curves. -/
def D3 : Set E2 := eSU ∪ eSD
def L2 : Set E2 := eSD ∪ P1 hr0 hstrip
def Lup : Set E2 := eSU ∪ P1 hr0 hstrip
def Ldn : Set E2 := A1 ∪ Adn hr0 hstrip
def Cn : Set E2 := Aup hr0 hstrip ∪ Adn hr0 hstrip

/-- The named points. -/
def p3 : E2 := GeneratorOutsideCutQuad.repr 3
def pm3 : E2 := GeneratorOutsideCutQuad.repr (-3)
def pR : E2 := GeneratorOutsideCutQuad.repr (5 / 4)
def pL : E2 := GeneratorOutsideCutQuad.repr (-5 / 4)

/-! #### Arcs -/

include hr0 hstrip in
theorem arc_EF : Schoenflies.IsArcBetween (eEF hr0 hstrip) (GeneratorOutsideCutQuad.repr (edge hr0 hstrip false 0))
    (GeneratorOutsideCutQuad.repr (edge hr0 hstrip false 1)) :=
  isArc_toE (injective_edge hr0 hstrip false)

include hr0 hstrip in
theorem arc_ET : Schoenflies.IsArcBetween (eET hr0 hstrip) (GeneratorOutsideCutQuad.repr (edge hr0 hstrip true 0))
    (GeneratorOutsideCutQuad.repr (edge hr0 hstrip true 1)) :=
  isArc_toE (injective_edge hr0 hstrip true)

theorem arc_SU : Schoenflies.IsArcBetween eSU p3 pm3 := by
  have h := isArc_toE semiU_injective
  rwa [semiU_zero, semiU_one] at h

theorem arc_SD : Schoenflies.IsArcBetween eSD p3 pm3 := by
  have h := isArc_toE semiD_injective
  rwa [semiD_zero, semiD_one] at h

theorem arc_KR : Schoenflies.IsArcBetween eKR p3 pR := by
  have h := isArc_toE kapR_injective
  rwa [kapR_zero, kapR_one] at h

theorem arc_KL : Schoenflies.IsArcBetween eKL pL pm3 := by
  have h := isArc_toE kapL_injective
  rwa [kapL_zero, kapL_one] at h

include hr0 hrpi in
theorem arc_AUR : Schoenflies.IsArcBetween (eAUR r) pR (GeneratorOutsideCutQuad.repr (aUR r 1)) := by
  have h := isArc_toE (aUR_injective hr0 hrpi)
  rwa [aUR_zero] at h

include hr0 hrpi in
theorem arc_ADR : Schoenflies.IsArcBetween (eADR r) pR (GeneratorOutsideCutQuad.repr (aDR r 1)) := by
  have h := isArc_toE (aDR_injective hr0 hrpi)
  rwa [aDR_zero] at h

include hr0 hrpi in
theorem arc_AUL : Schoenflies.IsArcBetween (eAUL r) (GeneratorOutsideCutQuad.repr (aUL r 0)) pL := by
  have h := isArc_toE (aUL_injective hr0 hrpi)
  rwa [aUL_one] at h

include hr0 hrpi in
theorem arc_ADL : Schoenflies.IsArcBetween (eADL r) (GeneratorOutsideCutQuad.repr (aDL r 0)) pL := by
  have h := isArc_toE (aDL_injective hr0 hrpi)
  rwa [aDL_one] at h

end pieces

/-! ### Meets in `E2` -/

section meets
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)

theorem mem_toE {g : C(unitInterval, ℂ)} {z : E2} (hz : z ∈ range (toE g)) :
    ∃ t, z = GeneratorOutsideCutQuad.repr (g t) := by
  obtain ⟨t, rfl⟩ := hz; exact ⟨t, rfl⟩

/-- A meet in `ℂ` gives a meet in `E2`. -/
theorem meetE {g h : C(unitInterval, ℂ)} {w : ℂ} (H : ∀ t u, g t = h u → g t = w) {z : E2}
    (hz : z ∈ range (toE g)) (hz' : z ∈ range (toE h)) : z = GeneratorOutsideCutQuad.repr w :=
  meet_E H ⟨hz, hz'⟩

theorem disjE {g h : C(unitInterval, ℂ)} (H : ∀ t u, g t ≠ h u) {z : E2}
    (hz : z ∈ range (toE g)) (hz' : z ∈ range (toE h)) : False := by
  have := disj_E H
  exact (Set.eq_empty_iff_forall_notMem.mp this) z ⟨hz, hz'⟩

/-! #### Semicircles -/

theorem m_SU_SD {z : E2} (h1 : z ∈ eSU) (h2 : z ∈ eSD) : z = p3 ∨ z = pm3 := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  rcases meet_semiU_semiD (repr_inj hu) with h | h
  · left; show GeneratorOutsideCutQuad.repr (semiU t) = _; rw [h]; rfl
  · right; show GeneratorOutsideCutQuad.repr (semiU t) = _; rw [h]; rfl

theorem m_SU_KR {z : E2} (h1 : z ∈ eSU) (h2 : z ∈ eKR) : z = p3 :=
  meetE (fun t _ h => meet_semi_kapR (norm_semiU t) h) h1 h2
theorem m_SD_KR {z : E2} (h1 : z ∈ eSD) (h2 : z ∈ eKR) : z = p3 :=
  meetE (fun t _ h => meet_semi_kapR (norm_semiD t) h) h1 h2
theorem m_SU_KL {z : E2} (h1 : z ∈ eSU) (h2 : z ∈ eKL) : z = pm3 :=
  meetE (fun t _ h => meet_semi_kapL (norm_semiU t) h) h1 h2
theorem m_SD_KL {z : E2} (h1 : z ∈ eSD) (h2 : z ∈ eKL) : z = pm3 :=
  meetE (fun t _ h => meet_semi_kapL (norm_semiD t) h) h1 h2

theorem semi_ne_portR {z : ℂ} (hz : ‖z‖ = 3) (hd : ‖z - 1‖ = 1 / 4) : False := not_semi_port hz norm_one_c hd
theorem semi_ne_portL {z : ℂ} (hz : ‖z‖ = 3) (hd : ‖z - (-1)‖ = 1 / 4) : False := not_semi_port hz norm_neg_one_c hd

include hr0 hstrip in
theorem semi_ne_edge {z : ℂ} (hz : ‖z‖ = 3) (s : Bool) (t : unitInterval) : z ≠ edge hr0 hstrip s t := by
  intro h; have := norm_edge hr0 hstrip s t; rw [← h, hz] at this; linarith

/-- The semicircles avoid the contour. -/
theorem semiU_not_Cn {z : E2} (h1 : z ∈ eSU) (h2 : z ∈ Cn hr0 hstrip) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  have hn := norm_semiU t
  rcases h2 with ((h | h) | h) | ((h | h) | h)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portR hn (dist_aUR u)
  · obtain ⟨u, hu⟩ := mem_toE h; exact semi_ne_edge hr0 hstrip hn false u (repr_inj hu)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portL hn (dist_aUL u)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portR hn (dist_aDR u)
  · obtain ⟨u, hu⟩ := mem_toE h; exact semi_ne_edge hr0 hstrip hn true u (repr_inj hu)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portL hn (dist_aDL u)

theorem semiD_not_Cn {z : E2} (h1 : z ∈ eSD) (h2 : z ∈ Cn hr0 hstrip) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  have hn := norm_semiD t
  rcases h2 with ((h | h) | h) | ((h | h) | h)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portR hn (dist_aUR u)
  · obtain ⟨u, hu⟩ := mem_toE h; exact semi_ne_edge hr0 hstrip hn false u (repr_inj hu)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portL hn (dist_aUL u)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portR hn (dist_aDR u)
  · obtain ⟨u, hu⟩ := mem_toE h; exact semi_ne_edge hr0 hstrip hn true u (repr_inj hu)
  · obtain ⟨u, hu⟩ := mem_toE h; rw [repr_inj hu] at hn; exact semi_ne_portL hn (dist_aDL u)

/-! #### The cuts against the contour -/

theorem kapR_ne_kapL' {z : E2} (h1 : z ∈ eKR) (h2 : z ∈ eKL) : False := disjE kapR_ne_kapL h1 h2

theorem kap_ne_edge {x : ℝ} {z : ℂ} (h : z = x) (s : Bool) (t : unitInterval) : z ≠ edge hr0 hstrip s t := by
  intro he; exact not_kap_upper (edge_upper hr0 hstrip s t) (he ▸ h)

theorem kapR_ne_edge' (s : Bool) {z : E2} (h1 : z ∈ eKR) (h2 : z ∈ range (toE (edge hr0 hstrip s))) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  obtain ⟨x, -, -, hx⟩ := kapR_real t
  exact kap_ne_edge hr0 hstrip hx s u (repr_inj hu)

theorem kapL_ne_edge' (s : Bool) {z : E2} (h1 : z ∈ eKL) (h2 : z ∈ range (toE (edge hr0 hstrip s))) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  obtain ⟨x, -, -, hx⟩ := kapL_real t
  exact kap_ne_edge hr0 hstrip hx s u (repr_inj hu)

theorem m_KR_portR {g : C(unitInterval, ℂ)} (hg : ∀ u, ‖g u - 1‖ = 1 / 4) {z : E2} (h1 : z ∈ eKR)
    (h2 : z ∈ range (toE g)) : z = pR := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  have h := repr_inj hu
  show GeneratorOutsideCutQuad.repr (kapR t) = _
  rw [meet_kapR_portR rfl (h ▸ hg u)]; rfl

theorem n_KR_portL {g : C(unitInterval, ℂ)} (hg : ∀ u, ‖g u - (-1)‖ = 1 / 4) {z : E2} (h1 : z ∈ eKR)
    (h2 : z ∈ range (toE g)) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  exact not_kapR_portL rfl ((repr_inj hu) ▸ hg u)

theorem m_KL_portL {g : C(unitInterval, ℂ)} (hg : ∀ u, ‖g u - (-1)‖ = 1 / 4) {z : E2} (h1 : z ∈ eKL)
    (h2 : z ∈ range (toE g)) : z = pL := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  have h := repr_inj hu
  show GeneratorOutsideCutQuad.repr (kapL t) = _
  rw [meet_kapL_portL rfl (h ▸ hg u)]; rfl

theorem n_KL_portR {g : C(unitInterval, ℂ)} (hg : ∀ u, ‖g u - 1‖ = 1 / 4) {z : E2} (h1 : z ∈ eKL)
    (h2 : z ∈ range (toE g)) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  exact not_kapL_portR rfl ((repr_inj hu) ▸ hg u)

theorem n_ports {g h : C(unitInterval, ℂ)} (hg : ∀ u, ‖g u - 1‖ = 1 / 4) (hh : ∀ u, ‖h u - (-1)‖ = 1 / 4) {z : E2}
    (h1 : z ∈ range (toE g)) (h2 : z ∈ range (toE h)) : False := by
  obtain ⟨t, rfl⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  exact not_ports (hg t) ((repr_inj hu) ▸ hh u)

end meets

/-! ### Edge and port meets in `E2`, the arcs and the Jordan curves -/

section arcs
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

theorem m_AUR_EF {z : E2} (h1 : z ∈ eAUR r) (h2 : z ∈ eEF hr0 hstrip) :
    z = GeneratorOutsideCutQuad.repr (aUR r 1) := by
  obtain ⟨u, hu⟩ := mem_toE h1
  obtain ⟨t, ht⟩ := mem_toE h2
  rw [ht, meet_edgeF_aUR hr0 hstrip (repr_inj (ht.symm.trans hu)), edge_false_zero hr0 hrpi hstrip]

theorem m_EF_AUL {z : E2} (h1 : z ∈ eEF hr0 hstrip) (h2 : z ∈ eAUL r) :
    z = GeneratorOutsideCutQuad.repr (aUL r 0) := by
  obtain ⟨t, ht⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  rw [ht, meet_edgeF_aUL hr0 hstrip (repr_inj (ht.symm.trans hu)), edge_false_one hr0 hrpi hstrip]

theorem m_ADR_ET {z : E2} (h1 : z ∈ eADR r) (h2 : z ∈ eET hr0 hstrip) :
    z = GeneratorOutsideCutQuad.repr (aDR r 1) := by
  obtain ⟨u, hu⟩ := mem_toE h1
  obtain ⟨t, ht⟩ := mem_toE h2
  rw [ht, meet_edgeT_aDR hr0 hstrip (repr_inj (ht.symm.trans hu)), edge_true_zero hr0 hrpi hstrip]

theorem m_ET_ADL {z : E2} (h1 : z ∈ eET hr0 hstrip) (h2 : z ∈ eADL r) :
    z = GeneratorOutsideCutQuad.repr (aDL r 0) := by
  obtain ⟨t, ht⟩ := mem_toE h1
  obtain ⟨u, hu⟩ := mem_toE h2
  rw [ht, meet_edgeT_aDL hr0 hstrip (repr_inj (ht.symm.trans hu)), edge_true_one hr0 hrpi hstrip]

theorem n_EF_ADR {z : E2} (h1 : z ∈ eEF hr0 hstrip) (h2 : z ∈ eADR r) : False := by
  obtain ⟨t, ht⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  exact not_edgeF_aDR hr0 hrpi hstrip t u (repr_inj (ht.symm.trans hu))
theorem n_EF_ADL {z : E2} (h1 : z ∈ eEF hr0 hstrip) (h2 : z ∈ eADL r) : False := by
  obtain ⟨t, ht⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  exact not_edgeF_aDL hr0 hrpi hstrip t u (repr_inj (ht.symm.trans hu))
theorem n_ET_AUR {z : E2} (h1 : z ∈ eET hr0 hstrip) (h2 : z ∈ eAUR r) : False := by
  obtain ⟨t, ht⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  exact not_edgeT_aUR hr0 hrpi hstrip t u (repr_inj (ht.symm.trans hu))
theorem n_ET_AUL {z : E2} (h1 : z ∈ eET hr0 hstrip) (h2 : z ∈ eAUL r) : False := by
  obtain ⟨t, ht⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  exact not_edgeT_aUL hr0 hrpi hstrip t u (repr_inj (ht.symm.trans hu))
omit hrpi in
theorem n_EF_ET {z : E2} (h1 : z ∈ eEF hr0 hstrip) (h2 : z ∈ eET hr0 hstrip) : False := by
  obtain ⟨t, ht⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  exact edges_ne hr0 hstrip t u (repr_inj (ht.symm.trans hu))

omit hstrip in
theorem m_AUR_ADR {z : E2} (h1 : z ∈ eAUR r) (h2 : z ∈ eADR r) : z = pR := by
  obtain ⟨t, rfl⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  show GeneratorOutsideCutQuad.repr (aUR r t) = _
  rw [meet_aUR_aDR hr0 hrpi (repr_inj hu)]; rfl

omit hstrip in
theorem m_AUL_ADL {z : E2} (h1 : z ∈ eAUL r) (h2 : z ∈ eADL r) : z = pL := by
  obtain ⟨t, rfl⟩ := mem_toE h1; obtain ⟨u, hu⟩ := mem_toE h2
  show GeneratorOutsideCutQuad.repr (aUL r t) = _
  rw [meet_aUL_aDL hr0 hrpi (repr_inj hu)]; rfl

/-! #### The arcs -/

theorem arc_Aup : Schoenflies.IsArcBetween (Aup hr0 hstrip) pR pL := by
  have h2 : Schoenflies.IsArcBetween (eEF hr0 hstrip) (GeneratorOutsideCutQuad.repr (aUR r 1))
      (GeneratorOutsideCutQuad.repr (aUL r 0)) := by
    rw [← edge_false_zero hr0 hrpi hstrip, ← edge_false_one hr0 hrpi hstrip]; exact arc_EF hr0 hstrip
  have h12 := (arc_AUR hr0 hrpi).concatenate h2 (fun _ hz hz' => m_AUR_EF hr0 hrpi hstrip hz hz')
  refine h12.concatenate (arc_AUL hr0 hrpi) ?_
  rintro z (hz | hz) hz'
  · exact (n_ports dist_aUR dist_aUL hz hz').elim
  · exact m_EF_AUL hr0 hrpi hstrip hz hz'

theorem arc_Adn : Schoenflies.IsArcBetween (Adn hr0 hstrip) pR pL := by
  have h2 : Schoenflies.IsArcBetween (eET hr0 hstrip) (GeneratorOutsideCutQuad.repr (aDR r 1))
      (GeneratorOutsideCutQuad.repr (aDL r 0)) := by
    rw [← edge_true_zero hr0 hrpi hstrip, ← edge_true_one hr0 hrpi hstrip]; exact arc_ET hr0 hstrip
  have h12 := (arc_ADR hr0 hrpi).concatenate h2 (fun _ hz hz' => m_ADR_ET hr0 hrpi hstrip hz hz')
  refine h12.concatenate (arc_ADL hr0 hrpi) ?_
  rintro z (hz | hz) hz'
  · exact (n_ports dist_aDR dist_aDL hz hz').elim
  · exact m_ET_ADL hr0 hrpi hstrip hz hz'

omit hrpi in
theorem Aup_sub_Cn : Aup hr0 hstrip ⊆ Cn hr0 hstrip := subset_union_left
omit hrpi in
theorem Adn_sub_Cn : Adn hr0 hstrip ⊆ Cn hr0 hstrip := subset_union_right

theorem arc_P1 : Schoenflies.IsArcBetween (P1 hr0 hstrip) p3 pm3 := by
  have h1 := arc_KR.concatenate (arc_Aup hr0 hrpi hstrip) (by
    rintro z hz ((hz' | hz') | hz')
    · exact m_KR_portR dist_aUR hz hz'
    · exact (kapR_ne_edge' hr0 hstrip false hz hz').elim
    · exact (n_KR_portL dist_aUL hz hz').elim)
  refine h1.concatenate arc_KL ?_
  rintro z (hz | ((hz | hz) | hz)) hz'
  · exact (kapR_ne_kapL' hz hz').elim
  · exact (n_KL_portR dist_aUR hz' hz).elim
  · exact (kapL_ne_edge' hr0 hstrip false hz' hz).elim
  · exact m_KL_portL dist_aUL hz' hz

omit hr0 hrpi hstrip in
theorem arc_A1 : Schoenflies.IsArcBetween A1 pR pL := by
  have h1 := arc_KR.reverse.concatenate arc_SD (by
    intro _ hz hz'; exact m_SD_KR hz' hz)
  refine h1.concatenate arc_KL.reverse ?_
  rintro z (hz | hz) hz'
  · exact (kapR_ne_kapL' hz hz').elim
  · exact m_SD_KL hz hz'

/-! #### The Jordan curves -/

omit hr0 hrpi hstrip in
theorem jc_D3 : Schoenflies.IsJordanCurve D3 :=
  Schoenflies.isJordanCurve_union arc_SU arc_SD (fun _ hz hz' => m_SU_SD hz hz')

omit hrpi in
theorem semi_P1 {z : E2} (hs : z ∈ eSU ∨ z ∈ eSD) (hz : z ∈ P1 hr0 hstrip) : z = p3 ∨ z = pm3 := by
  rcases hz with (hz | hz) | hz
  · rcases hs with hs | hs
    · exact Or.inl (m_SU_KR hs hz)
    · exact Or.inl (m_SD_KR hs hz)
  · rcases hs with hs | hs
    · exact (semiU_not_Cn hr0 hstrip hs (Aup_sub_Cn hr0 hstrip hz)).elim
    · exact (semiD_not_Cn hr0 hstrip hs (Aup_sub_Cn hr0 hstrip hz)).elim
  · rcases hs with hs | hs
    · exact Or.inr (m_SU_KL hs hz)
    · exact Or.inr (m_SD_KL hs hz)

theorem jc_L2 : Schoenflies.IsJordanCurve (L2 hr0 hstrip) :=
  Schoenflies.isJordanCurve_union arc_SD (arc_P1 hr0 hrpi hstrip) (fun _ hz hz' => semi_P1 hr0 hstrip (Or.inr hz) hz')

theorem jc_Lup : Schoenflies.IsJordanCurve (Lup hr0 hstrip) :=
  Schoenflies.isJordanCurve_union arc_SU (arc_P1 hr0 hrpi hstrip) (fun _ hz hz' => semi_P1 hr0 hstrip (Or.inl hz) hz')

omit hrpi in
theorem A1_Adn {z : E2} (hz : z ∈ A1) (hz' : z ∈ Adn hr0 hstrip) : z = pR ∨ z = pL := by
  rcases hz with (hz | hz) | hz
  · rcases hz' with (h | h) | h
    · exact Or.inl (m_KR_portR dist_aDR hz h)
    · exact (kapR_ne_edge' hr0 hstrip true hz h).elim
    · exact (n_KR_portL dist_aDL hz h).elim
  · exact (semiD_not_Cn hr0 hstrip hz (Adn_sub_Cn hr0 hstrip hz')).elim
  · rcases hz' with (h | h) | h
    · exact (n_KL_portR dist_aDR hz h).elim
    · exact (kapL_ne_edge' hr0 hstrip true hz h).elim
    · exact Or.inr (m_KL_portL dist_aDL hz h)

theorem jc_Ldn : Schoenflies.IsJordanCurve (Ldn hr0 hstrip) :=
  Schoenflies.isJordanCurve_union arc_A1 (arc_Adn hr0 hrpi hstrip)
    (fun _ hz hz' => A1_Adn hr0 hstrip hz hz')

theorem Aup_Adn {z : E2} (hz : z ∈ Aup hr0 hstrip) (hz' : z ∈ Adn hr0 hstrip) : z = pR ∨ z = pL := by
  rcases hz with (hz | hz) | hz <;> rcases hz' with (h | h) | h
  · exact Or.inl (m_AUR_ADR hr0 hrpi hz h)
  · exact (n_ET_AUR hr0 hrpi hstrip h hz).elim
  · exact (n_ports dist_aUR dist_aDL hz h).elim
  · exact (n_EF_ADR hr0 hrpi hstrip hz h).elim
  · exact (n_EF_ET hr0 hstrip hz h).elim
  · exact (n_EF_ADL hr0 hrpi hstrip hz h).elim
  · exact (n_ports dist_aDR dist_aUL h hz).elim
  · exact (n_ET_AUL hr0 hrpi hstrip h hz).elim
  · exact Or.inr (m_AUL_ADL hr0 hrpi hz h)

theorem jc_Cn : Schoenflies.IsJordanCurve (Cn hr0 hstrip) :=
  Schoenflies.isJordanCurve_union (arc_Aup hr0 hrpi hstrip) (arc_Adn hr0 hrpi hstrip)
    (fun _ hz hz' => Aup_Adn hr0 hrpi hstrip hz hz')

end arcs

/-! ### Region facts -/

section regions

/-- A connected unbounded set off a Jordan curve lies in its outside. -/
theorem subset_outside_of_unbounded {J S : Set E2} (hJ : Schoenflies.IsJordanCurve J) (hS : IsPreconnected S)
    (hSJ : S ⊆ Jᶜ) (hu : ¬ Bornology.IsBounded S) : S ⊆ Schoenflies.outside J := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hcov : S ⊆ Schoenflies.inside J ∪ Schoenflies.outside J := by
    rw [Schoenflies.inside_union_outside]; exact hSJ
  rcases hS.subset_or_subset hsep.isOpen_inside hsep.isOpen_outside
      (Schoenflies.disjoint_inside_outside) hcov with h | h
  · exact absurd (hsep.isBounded_inside.subset h) hu
  · exact h

/-- A connected set off a Jordan curve that meets its outside lies in it. -/
theorem subset_outside_of_meets {J S : Set E2} (hJ : Schoenflies.IsJordanCurve J) (hS : IsPreconnected S)
    (hSJ : S ⊆ Jᶜ) (hm : (S ∩ Schoenflies.outside J).Nonempty) : S ⊆ Schoenflies.outside J := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  have hcov : S ⊆ Schoenflies.inside J ∪ Schoenflies.outside J := by
    rw [Schoenflies.inside_union_outside]; exact hSJ
  rcases hS.subset_or_subset hsep.isOpen_inside hsep.isOpen_outside
      (Schoenflies.disjoint_inside_outside) hcov with h | h
  · obtain ⟨x, hxS, hxo⟩ := hm
    exact absurd hxo (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside (h hxS))
  · exact h

theorem closure_inside_eq {J : Set E2} (hJ : Schoenflies.IsJordanCurve J) :
    closure (Schoenflies.inside J) = Schoenflies.inside J ∪ J :=
  (Schoenflies.IsRegionOf.inside J).closure_eq (Schoenflies.jordan_curve_theorem hJ)

theorem subset_closure_inside {J : Set E2} (hJ : Schoenflies.IsJordanCurve J) : J ⊆ closure (Schoenflies.inside J) :=
  (Schoenflies.IsRegionOf.inside J).subset_closure (Schoenflies.jordan_curve_theorem hJ)

theorem disjoint_inside_curve (J : Set E2) : Disjoint (Schoenflies.inside J) J :=
  Set.disjoint_left.mpr fun _ hx hxJ => hx.1 hxJ

/-- The image of a connected set of `ℂ` is connected. -/
theorem isPreconnected_reprImage {S : Set ℂ} (hS : IsPreconnected S) :
    IsPreconnected (GeneratorOutsideCutQuad.repr '' S) :=
  hS.image _ GeneratorOutsideCutQuad.repr.continuous.continuousOn

theorem norm_repr (z : ℂ) : ‖GeneratorOutsideCutQuad.repr z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

theorem not_bounded_reprImage {S : Set ℂ} (hS : ¬ Bornology.IsBounded S) :
    ¬ Bornology.IsBounded (GeneratorOutsideCutQuad.repr '' S) := by
  intro hb
  apply hS
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
  intro z hz
  have := hR ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff, norm_repr] at this
  rwa [mem_closedBall_zero_iff]

end regions

/-! ### The circle of radius `3` -/

section disk

theorem semiU_apply (t : unitInterval) :
    semiU t = (3 : ℂ) * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
  show (0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp _ = _
  rw [zero_add]; push_cast; ring_nf

theorem semiD_apply (t : unitInterval) :
    semiD t = (3 : ℂ) * Complex.exp (((-(Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  show (0 : ℂ) + ((3 : ℝ) : ℂ) * Complex.exp _ = _
  rw [zero_add]; push_cast; ring_nf

theorem D3_eq : D3 = GeneratorOutsideCutQuad.repr '' sphere (0 : ℂ) 3 := by
  ext z
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨semiU t, by rw [mem_sphere_zero_iff_norm]; exact norm_semiU t, rfl⟩
    · exact ⟨semiD t, by rw [mem_sphere_zero_iff_norm]; exact norm_semiD t, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have hpol : w = (3 : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [hw]; push_cast; ring
    have hp := Real.pi_pos
    have ha1 := Complex.neg_pi_lt_arg w
    have ha2 := Complex.arg_le_pi w
    rcases le_or_gt 0 (Complex.arg w) with h0 | h0
    · left
      refine ⟨⟨Complex.arg w / Real.pi, div_nonneg h0 hp.le, (div_le_one hp).mpr ha2⟩, ?_⟩
      show GeneratorOutsideCutQuad.repr (semiU _) = _
      rw [semiU_apply]
      conv_rhs => rw [hpol]
      congr 3
      push_cast; field_simp
    · right
      refine ⟨⟨-Complex.arg w / Real.pi, div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
      show GeneratorOutsideCutQuad.repr (semiD _) = _
      rw [semiD_apply]
      conv_rhs => rw [hpol]
      congr 3
      push_cast; field_simp

theorem inside_D3 : Schoenflies.inside D3 = GeneratorOutsideCutQuad.repr '' ball (0 : ℂ) 3 := by
  symm
  apply DifferentialGeometry.Topology.PlanarJordan.eq_inside_of_isOpen_isBounded_frontier_subset jc_D3
  · exact GeneratorOutsideCutQuad.repr.isOpenMap _ isOpen_ball
  · obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ GeneratorOutsideCutQuad.repr '' ball (0 : ℂ) 3, ‖w‖ ≤ C := ⟨3, by
      rintro w ⟨v, hv, rfl⟩; rw [norm_repr]; exact (mem_ball_zero_iff.mp hv).le⟩
    exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := C)).subset
      (fun w hw => by rw [mem_closedBall_zero_iff]; exact hC w hw)
  · exact ⟨_, 0, mem_ball_self (by norm_num), rfl⟩
  · rw [← GeneratorOutsideCutQuad.repr.image_frontier, frontier_ball (0 : ℂ) (by norm_num), ← D3_eq]
  · rw [D3_eq, Set.disjoint_image_iff GeneratorOutsideCutQuad.repr.injective]
    exact Set.disjoint_left.mpr fun x hx hx' =>
      absurd (mem_sphere_zero_iff_norm.mp hx') (ne_of_lt (mem_ball_zero_iff.mp hx))

theorem D3_union_inside : D3 ∪ Schoenflies.inside D3 = GeneratorOutsideCutQuad.repr '' closedBall (0 : ℂ) 3 := by
  rw [inside_D3, D3_eq, ← image_union, ← sphere_union_ball]

theorem mem_inside_D3 {w : ℂ} (hw : ‖w‖ < 3) : GeneratorOutsideCutQuad.repr w ∈ Schoenflies.inside D3 := by
  rw [inside_D3]; exact ⟨w, mem_ball_zero_iff.mpr hw, rfl⟩

end disk

/-! ### The two crosscut steps -/

section cells
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hr0 hrpi hstrip in
theorem pR_mem_KR : pR ∈ eKR := ⟨1, by show GeneratorOutsideCutQuad.repr (kapR 1) = _; rw [kapR_one]; rfl⟩
omit hr0 hrpi hstrip in
theorem pL_mem_KL : pL ∈ eKL := ⟨0, by show GeneratorOutsideCutQuad.repr (kapL 0) = _; rw [kapL_zero]; rfl⟩
omit hr0 hrpi hstrip in
theorem p3_mem_KR : p3 ∈ eKR := ⟨0, by show GeneratorOutsideCutQuad.repr (kapR 0) = _; rw [kapR_zero]; rfl⟩
omit hr0 hrpi hstrip in
theorem pm3_mem_KL : pm3 ∈ eKL := ⟨1, by show GeneratorOutsideCutQuad.repr (kapL 1) = _; rw [kapL_one]; rfl⟩
omit hrpi in
theorem pR_mem_Aup : pR ∈ Aup hr0 hstrip :=
  Or.inl (Or.inl ⟨0, by show GeneratorOutsideCutQuad.repr (aUR r 0) = _; rw [aUR_zero]; rfl⟩)
omit hrpi in
theorem pL_mem_Aup : pL ∈ Aup hr0 hstrip := Or.inr ⟨1, by show GeneratorOutsideCutQuad.repr (aUL r 1) = _; rw [aUL_one]; rfl⟩
omit hrpi in
theorem pR_mem_Adn : pR ∈ Adn hr0 hstrip :=
  Or.inl (Or.inl ⟨0, by show GeneratorOutsideCutQuad.repr (aDR r 0) = _; rw [aDR_zero]; rfl⟩)
omit hrpi in
theorem pL_mem_Adn : pL ∈ Adn hr0 hstrip := Or.inr ⟨1, by show GeneratorOutsideCutQuad.repr (aDL r 1) = _; rw [aDL_one]; rfl⟩

omit hr0 hrpi hstrip in
theorem cp1 : Schoenflies.IsCutPair D3 p3 pm3 eSU eSD where
  fst := arc_SU
  snd := arc_SD
  union_eq := rfl
  inter_eq := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases m_SU_SD h.1 h.2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rcases h with rfl | rfl
      · exact ⟨⟨0, by show GeneratorOutsideCutQuad.repr (semiU 0) = _; rw [semiU_zero]; rfl⟩,
          ⟨0, by show GeneratorOutsideCutQuad.repr (semiD 0) = _; rw [semiD_zero]; rfl⟩⟩
      · exact ⟨⟨1, by show GeneratorOutsideCutQuad.repr (semiU 1) = _; rw [semiU_one]; rfl⟩,
          ⟨1, by show GeneratorOutsideCutQuad.repr (semiD 1) = _; rw [semiD_one]; rfl⟩⟩

omit hrpi in
theorem KR_Aup {z : E2} (hz : z ∈ eKR) (hz' : z ∈ Aup hr0 hstrip) : z = pR := by
  rcases hz' with (h | h) | h
  · exact m_KR_portR dist_aUR hz h
  · exact (kapR_ne_edge' hr0 hstrip false hz h).elim
  · exact (n_KR_portL dist_aUL hz h).elim

omit hrpi in
theorem KL_Aup {z : E2} (hz : z ∈ eKL) (hz' : z ∈ Aup hr0 hstrip) : z = pL := by
  rcases hz' with (h | h) | h
  · exact (n_KL_portR dist_aUR hz h).elim
  · exact (kapL_ne_edge' hr0 hstrip false hz h).elim
  · exact m_KL_portL dist_aUL hz h

omit hrpi in
theorem KR_Adn {z : E2} (hz : z ∈ eKR) (hz' : z ∈ Adn hr0 hstrip) : z = pR := by
  rcases hz' with (h | h) | h
  · exact m_KR_portR dist_aDR hz h
  · exact (kapR_ne_edge' hr0 hstrip true hz h).elim
  · exact (n_KR_portL dist_aDL hz h).elim

omit hrpi in
theorem KL_Adn {z : E2} (hz : z ∈ eKL) (hz' : z ∈ Adn hr0 hstrip) : z = pL := by
  rcases hz' with (h | h) | h
  · exact (n_KL_portR dist_aDR hz h).elim
  · exact (kapL_ne_edge' hr0 hstrip true hz h).elim
  · exact m_KL_portL dist_aDL hz h

theorem cp2 : Schoenflies.IsCutPair (L2 hr0 hstrip) pR pL A1 (Aup hr0 hstrip) where
  fst := arc_A1
  snd := arc_Aup hr0 hrpi hstrip
  union_eq := by
    ext z; simp only [A1, L2, P1, mem_union]; tauto
  inter_eq := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨(hz | hz) | hz, hz'⟩ := h
      · exact Or.inl (KR_Aup hr0 hstrip hz hz')
      · exact (semiD_not_Cn hr0 hstrip hz (Aup_sub_Cn hr0 hstrip hz')).elim
      · exact Or.inr (KL_Aup hr0 hstrip hz hz')
    · rcases h with rfl | rfl
      · exact ⟨Or.inl (Or.inl pR_mem_KR), pR_mem_Aup hr0 hstrip⟩
      · exact ⟨Or.inr pL_mem_KL, pL_mem_Aup hr0 hstrip⟩

omit hrpi in
/-- Contour points have norm `< 3`. -/
theorem norm_Cn {z : E2} (hz : z ∈ Cn hr0 hstrip) : ∃ w : ℂ, z = GeneratorOutsideCutQuad.repr w ∧ ‖w‖ < 3 := by
  rcases hz with ((h | h) | h) | ((h | h) | h) <;> obtain ⟨u, rfl⟩ := mem_toE h <;> refine ⟨_, rfl, ?_⟩
  · exact (norm_le_of_port norm_one_c (dist_aUR u)).trans_lt (by norm_num)
  · exact norm_edge hr0 hstrip false u
  · exact (norm_le_of_port norm_neg_one_c (dist_aUL u)).trans_lt (by norm_num)
  · exact (norm_le_of_port norm_one_c (dist_aDR u)).trans_lt (by norm_num)
  · exact norm_edge hr0 hstrip true u
  · exact (norm_le_of_port norm_neg_one_c (dist_aDL u)).trans_lt (by norm_num)

omit hrpi in
theorem Cn_sub_inside_D3 : Cn hr0 hstrip ⊆ Schoenflies.inside D3 := by
  intro z hz
  obtain ⟨w, rfl, hw⟩ := norm_Cn hr0 hstrip hz
  exact mem_inside_D3 hw

omit hrpi in
/-- The first crosscut lies inside the disk. -/
theorem hPC1 : P1 hr0 hstrip \ {p3, pm3} ⊆ Schoenflies.inside D3 := by
  rintro z ⟨(hz | hz) | hz, hne⟩
  · obtain ⟨t, rfl⟩ := mem_toE hz
    obtain ⟨x, hx1, hx2, hx⟩ := kapR_real t
    rw [hx]
    apply mem_inside_D3
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine lt_of_le_of_ne hx2 ?_
    rintro rfl
    exact hne (Or.inl (by rw [hx]; rfl))
  · exact Cn_sub_inside_D3 hr0 hstrip (Aup_sub_Cn hr0 hstrip hz)
  · obtain ⟨t, rfl⟩ := mem_toE hz
    obtain ⟨x, hx1, hx2, hx⟩ := kapL_real t
    rw [hx]
    apply mem_inside_D3
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    refine lt_of_le_of_ne (by linarith) ?_
    intro h
    have : x = -3 := by linarith
    subst this
    exact hne (Or.inr (by rw [hx]; push_cast; rfl))

theorem step1 :
    Schoenflies.inside D3 \ P1 hr0 hstrip = Schoenflies.inside (Lup hr0 hstrip) ∪ Schoenflies.inside (L2 hr0 hstrip) ∧
      closure (Schoenflies.inside (Lup hr0 hstrip)) ∪ closure (Schoenflies.inside (L2 hr0 hstrip)) =
        D3 ∪ Schoenflies.inside D3 ∧
      closure (Schoenflies.inside (Lup hr0 hstrip)) ∩ closure (Schoenflies.inside (L2 hr0 hstrip)) = P1 hr0 hstrip :=
  ⟨(DifferentialGeometry.Topology.PlanarJordan.crosscut_regions jc_D3 (arc_P1 hr0 hrpi hstrip) cp1
      (hPC1 hr0 hstrip)).1,
    (DifferentialGeometry.Topology.PlanarJordan.closed_crosscut_regions jc_D3 (arc_P1 hr0 hrpi hstrip) cp1
      (hPC1 hr0 hstrip)).1,
    (DifferentialGeometry.Topology.PlanarJordan.closed_crosscut_regions jc_D3 (arc_P1 hr0 hrpi hstrip) cp1
      (hPC1 hr0 hstrip)).2⟩

end cells

/-- The witness `1 - i/4` on the lower arc of port `+1`. -/
def u0 {r : ℝ} (hrpi : r < Real.pi) : unitInterval :=
  ⟨(Real.pi / 2) / (3 * Real.pi / 2 - r / 2), div_nonneg (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    (div_le_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos])⟩

/-! ### The second step and the cells -/

section cells2
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hr0 hrpi hstrip in
theorem im_circ (c : ℂ) (R θ : ℝ) :
    (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = c.im + R * Real.sin θ := by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The points of `Lup` lie in the closed upper half plane. -/
theorem Lup_im {z : E2} (hz : z ∈ Lup hr0 hstrip) {w : ℂ} (hw : z = GeneratorOutsideCutQuad.repr w) : 0 ≤ w.im := by
  have hp := Real.pi_pos
  rcases hz with hz | ((hz | ((hz | hz) | hz)) | hz)
  · obtain ⟨t, ht⟩ := mem_toE hz
    rw [repr_inj (hw.symm.trans ht), semiU_apply]
    have := im_circ 0 3 (Real.pi * (t : ℝ))
    rw [show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num, zero_add] at this
    rw [this, Complex.zero_im, zero_add]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le t.2.1)
      (by nlinarith [t.2.2]))
  · obtain ⟨t, ht⟩ := mem_toE hz
    obtain ⟨x, -, -, hx⟩ := kapR_real t
    rw [repr_inj (hw.symm.trans ht), hx, Complex.ofReal_im]
  · obtain ⟨t, ht⟩ := mem_toE hz
    rw [repr_inj (hw.symm.trans ht)]
    show 0 ≤ (1 + ((1 / 4 : ℝ) : ℂ) * Complex.exp _).im
    rw [im_circ, Complex.one_im, zero_add]
    have ht0 := t.2.1; have ht1 := t.2.2
    rw [show 2 * Real.pi + (t : ℝ) * (5 * Real.pi / 2 - r / 2 - 2 * Real.pi) =
      (t : ℝ) * (Real.pi / 2 - r / 2) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg ht0 (by linarith)) (by nlinarith))
  · obtain ⟨t, ht⟩ := mem_toE hz
    rw [repr_inj (hw.symm.trans ht)]
    exact (edge_upper hr0 hstrip false t).le
  · obtain ⟨t, ht⟩ := mem_toE hz
    rw [repr_inj (hw.symm.trans ht)]
    show 0 ≤ (-1 + ((1 / 4 : ℝ) : ℂ) * Complex.exp _).im
    rw [im_circ, Complex.neg_im, Complex.one_im, neg_zero, zero_add]
    have ht0 := t.2.1; have ht1 := t.2.2
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  · obtain ⟨t, ht⟩ := mem_toE hz
    obtain ⟨x, -, -, hx⟩ := kapL_real t
    rw [repr_inj (hw.symm.trans ht), hx, Complex.ofReal_im]

/-- The open lower half plane lies outside `Lup`. -/
theorem lower_outside_Lup :
    GeneratorOutsideCutQuad.repr '' {w : ℂ | w.im < 0} ⊆ Schoenflies.outside (Lup hr0 hstrip) := by
  apply subset_outside_of_unbounded (jc_Lup hr0 hrpi hstrip)
  · exact isPreconnected_reprImage
      (convex_halfSpace_lt (f := Complex.im) Complex.imLm.isLinear 0).isPreconnected
  · rintro z ⟨w, hw, rfl⟩ hz
    exact absurd (Lup_im hr0 hrpi hstrip hz rfl) (not_le.mpr hw)
  · apply not_bounded_reprImage
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have h := hR (show (-(R + 1) * Complex.I : ℂ) ∈ {w : ℂ | w.im < 0} by
      simp only [mem_ofPred_eq, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one,
        mul_zero, add_zero]
      have hR0 : 0 ≤ R := by
        have := hR (show (-Complex.I : ℂ) ∈ {w : ℂ | w.im < 0} by simp)
        rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_I] at this; linarith
      norm_num; linarith)
    rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_I, mul_one] at h
    have : ‖((R + 1 : ℝ) : ℂ)‖ = R + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      have := hR (show (-Complex.I : ℂ) ∈ {w : ℂ | w.im < 0} by simp)
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_I] at this; linarith
    push_cast at this; rw [this] at h; linarith

omit hr0 hstrip in
theorem aDR_u0 : aDR r (u0 hrpi) = 1 - Complex.I / 4 := by
  have hne : 3 * Real.pi / 2 - r / 2 ≠ 0 := by linarith [Real.pi_pos]
  show 1 + ((1 / 4 : ℝ) : ℂ) * Complex.exp ((((2 * Real.pi + ((Real.pi / 2) / (3 * Real.pi / 2 - r / 2)) *
    (Real.pi / 2 + r / 2 - 2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = _
  rw [show 2 * Real.pi + ((Real.pi / 2) / (3 * Real.pi / 2 - r / 2)) * (Real.pi / 2 + r / 2 - 2 * Real.pi) =
      Real.pi + Real.pi / 2 by
    rw [show Real.pi / 2 + r / 2 - 2 * Real.pi = -(3 * Real.pi / 2 - r / 2) by ring, mul_neg,
      div_mul_cancel₀ _ hne]; ring]
  rw [show ((Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  push_cast; ring

/-- **The second crosscut lies inside `L2`.** -/
theorem hPC2 : Adn hr0 hstrip \ {pR, pL} ⊆ Schoenflies.inside (L2 hr0 hstrip) := by
  obtain ⟨f, hfc, hfi, hfim, hf0, hf1⟩ := arc_Adn hr0 hrpi hstrip
  -- the open arc
  have hS : Adn hr0 hstrip \ {pR, pL} = f '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨hz, hne⟩
      rw [← hfim] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl; exact hne (Or.inl hf0)
      · rintro rfl; exact hne (Or.inr hf1)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hfim ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
      rintro (h | h)
      · exact absurd (hfi (Ioo_subset_Icc_self ht) unitInterval.zero_mem (h.trans hf0.symm)) (ne_of_gt ht.1)
      · exact absurd (hfi (Ioo_subset_Icc_self ht) unitInterval.one_mem (h.trans hf1.symm)) (ne_of_lt ht.2)
  have hconn : IsPreconnected (Adn hr0 hstrip \ {pR, pL}) := by
    rw [hS]; exact isPreconnected_Ioo.image f (hfc.mono Ioo_subset_Icc_self)
  have hP1 : ∀ z ∈ Adn hr0 hstrip, z ∈ P1 hr0 hstrip → z = pR ∨ z = pL := by
    rintro z hz ((h | h) | h)
    · exact Or.inl (KR_Adn hr0 hstrip h hz)
    · exact Aup_Adn hr0 hrpi hstrip h hz
    · exact Or.inr (KL_Adn hr0 hstrip h hz)
  have hoff : Adn hr0 hstrip \ {pR, pL} ⊆ (Lup hr0 hstrip)ᶜ := by
    rintro z ⟨hz, hne⟩ (h | h)
    · exact semiU_not_Cn hr0 hstrip h (Adn_sub_Cn hr0 hstrip hz)
    · exact hne (hP1 z hz h)
  have hw0 : GeneratorOutsideCutQuad.repr (aDR r (u0 hrpi)) ∈ Adn hr0 hstrip \ {pR, pL} := by
    refine ⟨Or.inl (Or.inl ⟨u0 hrpi, rfl⟩), ?_⟩
    rintro (h | h) <;> have h' := repr_inj h <;> rw [aDR_u0 hrpi] at h'
    · have := congrArg Complex.im h'; simp at this
    · have := congrArg Complex.im h'; simp at this
  have hout := subset_outside_of_meets (jc_Lup hr0 hrpi hstrip) hconn hoff
    ⟨_, hw0, lower_outside_Lup hr0 hrpi hstrip ⟨_, by rw [mem_ofPred_eq, aDR_u0 hrpi]; simp, rfl⟩⟩
  intro z hz
  have hin : z ∈ Schoenflies.inside D3 \ P1 hr0 hstrip :=
    ⟨Cn_sub_inside_D3 hr0 hstrip (Adn_sub_Cn hr0 hstrip hz.1), fun h => hz.2 (hP1 z hz.1 h)⟩
  rw [(step1 hr0 hrpi hstrip).1] at hin
  rcases hin with h | h
  · exact absurd (hout hz) (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside h)
  · exact h

theorem step2 :
    closure (Schoenflies.inside (Ldn hr0 hstrip)) ∪ closure (Schoenflies.inside (Cn hr0 hstrip)) =
        L2 hr0 hstrip ∪ Schoenflies.inside (L2 hr0 hstrip) ∧
      closure (Schoenflies.inside (Ldn hr0 hstrip)) ∩ closure (Schoenflies.inside (Cn hr0 hstrip)) = Adn hr0 hstrip :=
  DifferentialGeometry.Topology.PlanarJordan.closed_crosscut_regions (jc_L2 hr0 hrpi hstrip) (arc_Adn hr0 hrpi hstrip)
    (cp2 hr0 hrpi hstrip) (hPC2 hr0 hrpi hstrip)

end cells2

/-! ### The two cells -/

section final
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hrpi in
/-- A real point beyond `5/4` (or below `-5/4`) is not on the contour. -/
theorem real_not_Cn {x : ℝ} (hx : 5 / 4 < |x|) : GeneratorOutsideCutQuad.repr (x : ℂ) ∉ Cn hr0 hstrip := by
  intro hz
  have key : ∀ c : ℝ, |c| = 1 → ‖(x : ℂ) - c‖ = 1 / 4 → False := by
    intro c hc h
    rw [show (x : ℂ) - c = ((x - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
    have := abs_sub_abs_le_abs_sub x c
    linarith
  rcases hz with ((h | h) | h) | ((h | h) | h) <;> obtain ⟨u, hu⟩ := mem_toE h <;> have hw := repr_inj hu
  · exact key 1 abs_one (by have := dist_aUR (r := r) u; rw [← hw] at this; push_cast; exact this)
  · exact not_kap_upper (edge_upper hr0 hstrip false u) hw.symm
  · exact key (-1) (by norm_num) (by have := dist_aUL (r := r) u; rw [← hw] at this; push_cast; exact this)
  · exact key 1 abs_one (by have := dist_aDR (r := r) u; rw [← hw] at this; push_cast; exact this)
  · exact not_kap_upper (edge_upper hr0 hstrip true u) hw.symm
  · exact key (-1) (by norm_num) (by have := dist_aDL (r := r) u; rw [← hw] at this; push_cast; exact this)

theorem ray_outside {S : Set ℝ} (hS : IsPreconnected S) (hu : ¬ Bornology.IsBounded S)
    (hx : ∀ x ∈ S, 5 / 4 < |x|) :
    GeneratorOutsideCutQuad.repr '' ((fun x : ℝ => (x : ℂ)) '' S) ⊆ Schoenflies.outside (Cn hr0 hstrip) := by
  apply subset_outside_of_unbounded (jc_Cn hr0 hrpi hstrip)
  · exact isPreconnected_reprImage (hS.image _ Complex.continuous_ofReal.continuousOn)
  · rintro z ⟨w, ⟨x, hxS, rfl⟩, rfl⟩
    exact real_not_Cn hr0 hstrip (hx x hxS)
  · apply not_bounded_reprImage
    intro hb
    apply hu
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset ?_
    intro x hxS
    have := hR ⟨x, hxS, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real] at this
    rwa [mem_closedBall_zero_iff]

theorem KR_not_inside_Cn {z : E2} (hz : z ∈ eKR) : z ∉ Schoenflies.inside (Cn hr0 hstrip) := by
  intro hin
  obtain ⟨t, rfl⟩ := mem_toE hz
  obtain ⟨x, hx1, _, hx⟩ := kapR_real t
  rcases eq_or_lt_of_le hx1 with h | h
  · -- the junction point is on the contour
    have hpR : GeneratorOutsideCutQuad.repr (kapR t) = pR := by
      rw [hx, ← h]; show GeneratorOutsideCutQuad.repr _ = GeneratorOutsideCutQuad.repr _; congr 1; push_cast; ring
    rw [hpR] at hin
    exact hin.1 (Aup_sub_Cn hr0 hstrip (pR_mem_Aup hr0 hstrip))
  · have hout := ray_outside hr0 hrpi hstrip (S := Ioi (5 / 4)) isPreconnected_Ioi
      (fun hb => by
        obtain ⟨R, hR⟩ := hb.subset_closedBall 0
        have := hR (show max (R + 1) 2 ∈ Ioi (5 / 4 : ℝ) by simp only [mem_Ioi]; exact lt_max_of_lt_right (by norm_num))
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_right (by norm_num))] at this
        linarith [le_max_left (R + 1) 2])
      (fun y hy => by rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]; exact hy)
    have hmem : GeneratorOutsideCutQuad.repr (kapR t) ∈ GeneratorOutsideCutQuad.repr '' ((fun x : ℝ => (x : ℂ)) '' Ioi (5 / 4)) :=
      ⟨x, ⟨x, h, rfl⟩, by rw [hx]⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hin (hout hmem)

theorem KL_not_inside_Cn {z : E2} (hz : z ∈ eKL) : z ∉ Schoenflies.inside (Cn hr0 hstrip) := by
  intro hin
  obtain ⟨t, rfl⟩ := mem_toE hz
  obtain ⟨x, _, hx2, hx⟩ := kapL_real t
  rcases eq_or_lt_of_le hx2 with h | h
  · have hpL : GeneratorOutsideCutQuad.repr (kapL t) = pL := by
      rw [hx, h]; show GeneratorOutsideCutQuad.repr _ = GeneratorOutsideCutQuad.repr _; congr 1; push_cast; ring
    rw [hpL] at hin
    exact hin.1 (Aup_sub_Cn hr0 hstrip (pL_mem_Aup hr0 hstrip))
  · have hout := ray_outside hr0 hrpi hstrip (S := Iio (-5 / 4)) isPreconnected_Iio
      (fun hb => by
        obtain ⟨R, hR⟩ := hb.subset_closedBall 0
        have := hR (show -(max (R + 1) 2) ∈ Iio (-5 / 4 : ℝ) by
          simp only [mem_Iio]; linarith [le_max_right (R + 1) 2])
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg,
          abs_of_pos (lt_max_of_lt_right (by norm_num))] at this
        linarith [le_max_left (R + 1) 2])
      (fun y hy => by rw [abs_of_neg (by linarith [mem_Iio.mp hy])]; linarith [mem_Iio.mp hy])
    have hmem : GeneratorOutsideCutQuad.repr (kapL t) ∈ GeneratorOutsideCutQuad.repr '' ((fun x : ℝ => (x : ℂ)) '' Iio (-5 / 4)) :=
      ⟨x, ⟨x, h, rfl⟩, by rw [hx]⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hin (hout hmem)

/-- **The outside kept region is the union of the two closed cells.** -/
theorem outside_cells :
    (D3 ∪ Schoenflies.inside D3) \ Schoenflies.inside (Cn hr0 hstrip) =
      closure (Schoenflies.inside (Lup hr0 hstrip)) ∪ closure (Schoenflies.inside (Ldn hr0 hstrip)) := by
  obtain ⟨-, hu1, hi1⟩ := step1 hr0 hrpi hstrip
  obtain ⟨hu2, hi2⟩ := step2 hr0 hrpi hstrip
  have hL2 : closure (Schoenflies.inside (L2 hr0 hstrip)) = L2 hr0 hstrip ∪ Schoenflies.inside (L2 hr0 hstrip) := by
    rw [closure_inside_eq (jc_L2 hr0 hrpi hstrip), union_comm]
  have hCn : closure (Schoenflies.inside (Cn hr0 hstrip)) = Schoenflies.inside (Cn hr0 hstrip) ∪ Cn hr0 hstrip :=
    closure_inside_eq (jc_Cn hr0 hrpi hstrip)
  have hP1Lup : P1 hr0 hstrip ⊆ closure (Schoenflies.inside (Lup hr0 hstrip)) :=
    subset_union_right.trans (subset_closure_inside (jc_Lup hr0 hrpi hstrip))
  have hAdnLdn : Adn hr0 hstrip ⊆ closure (Schoenflies.inside (Ldn hr0 hstrip)) :=
    subset_union_right.trans (subset_closure_inside (jc_Ldn hr0 hrpi hstrip))
  ext z
  constructor
  · rintro ⟨hz, hnot⟩
    rw [← hu1] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rw [hL2, ← hu2] at hz
      rcases hz with hz | hz
      · exact Or.inr hz
      · rw [hCn] at hz
        rcases hz with hz | ((hz | hz))
        · exact absurd hz hnot
        · exact Or.inl (hP1Lup (Or.inl (Or.inr hz)))
        · exact Or.inr (hAdnLdn hz)
  · rintro (hz | hz)
    · refine ⟨hu1 ▸ Or.inl hz, fun hin => ?_⟩
      have h2 : z ∈ closure (Schoenflies.inside (L2 hr0 hstrip)) := by
        rw [hL2, ← hu2]; exact Or.inr (subset_closure hin)
      have h3 : z ∈ P1 hr0 hstrip := hi1 ▸ ⟨hz, h2⟩
      rcases h3 with (h | h) | h
      · exact KR_not_inside_Cn hr0 hrpi hstrip h hin
      · exact hin.1 (Aup_sub_Cn hr0 hstrip h)
      · exact KL_not_inside_Cn hr0 hrpi hstrip h hin
    · have h2 : z ∈ closure (Schoenflies.inside (L2 hr0 hstrip)) := by rw [hL2, ← hu2]; exact Or.inl hz
      refine ⟨hu1 ▸ Or.inr h2, fun hin => ?_⟩
      have h3 : z ∈ Adn hr0 hstrip := hi2 ▸ ⟨hz, subset_closure hin⟩
      exact hin.1 (Adn_sub_Cn hr0 hstrip h3)

/-- **The two closed cells meet exactly in the two cuts.** -/
theorem cells_inter :
    closure (Schoenflies.inside (Lup hr0 hstrip)) ∩ closure (Schoenflies.inside (Ldn hr0 hstrip)) = eKR ∪ eKL := by
  obtain ⟨-, -, hi1⟩ := step1 hr0 hrpi hstrip
  obtain ⟨hu2, hi2⟩ := step2 hr0 hrpi hstrip
  have hL2 : closure (Schoenflies.inside (L2 hr0 hstrip)) = L2 hr0 hstrip ∪ Schoenflies.inside (L2 hr0 hstrip) := by
    rw [closure_inside_eq (jc_L2 hr0 hrpi hstrip), union_comm]
  have hLup := subset_closure_inside (jc_Lup hr0 hrpi hstrip)
  have hLdn := subset_closure_inside (jc_Ldn hr0 hrpi hstrip)
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : z ∈ closure (Schoenflies.inside (L2 hr0 hstrip)) := by rw [hL2, ← hu2]; exact Or.inl h2
    have h3 : z ∈ P1 hr0 hstrip := hi1 ▸ ⟨h1, h2'⟩
    rcases h3 with (h | h) | h
    · exact Or.inl h
    · have h4 : z ∈ Adn hr0 hstrip :=
        hi2 ▸ ⟨h2, subset_closure_inside (jc_Cn hr0 hrpi hstrip) (Aup_sub_Cn hr0 hstrip h)⟩
      rcases Aup_Adn hr0 hrpi hstrip h h4 with rfl | rfl
      · exact Or.inl pR_mem_KR
      · exact Or.inr pL_mem_KL
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨hLup (Or.inr (Or.inl (Or.inl h))), hLdn (Or.inl (Or.inl (Or.inl h)))⟩
    · exact ⟨hLup (Or.inr (Or.inr h)), hLdn (Or.inl (Or.inr h))⟩

end final

/-! ### The library contour and region -/

section library
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi

omit hr0 hrpi in
/-- A circle point at an angle between the end angles is on the circle arc. -/
theorem mem_range_circSeg {c : ℂ} {R θ₁ θ₂ α : ℝ} (hne : θ₁ ≠ θ₂) (h1 : min θ₁ θ₂ ≤ α) (h2 : α ≤ max θ₁ θ₂) :
    c + (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ range (circSeg c R θ₁ θ₂) := by
  have hd : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have ht : 0 ≤ (α - θ₁) / (θ₂ - θ₁) ∧ (α - θ₁) / (θ₂ - θ₁) ≤ 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  refine ⟨⟨(α - θ₁) / (θ₂ - θ₁), ht.1, ht.2⟩, ?_⟩
  show c + (R : ℂ) * Complex.exp ((((θ₁ + ((α - θ₁) / (θ₂ - θ₁)) * (θ₂ - θ₁)) : ℝ) : ℂ) * Complex.I) = _
  rw [div_mul_cancel₀ _ hd, add_sub_cancel]

omit hr0 in
/-- A port circle point at a long-arc angle is on the library long arc. -/
theorem mem_range_longArc (b : Bool) {α : ℝ} (h1 : Real.pi / 2 + r / 2 ≤ α) (h2 : α ≤ 5 * Real.pi / 2 - r / 2) :
    GeneratorOutsideCutQuad.repr (GlobalSelfPlumbing.center b + ((1 / 4 : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ∈
      range (portCurve (r := r) b) := by
  have hd : 0 < 2 * Real.pi - r := by linarith [Real.pi_pos]
  refine ⟨⟨(α - (Real.pi / 2 + r / 2)) / (2 * Real.pi - r), div_nonneg (by linarith) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  show GeneratorOutsideCutQuad.repr (longArc (r := r) b _) = _
  rw [longArc_eq]
  congr 4
  push_cast
  rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (2 * (Real.pi : ℂ) - r) ≠ 0)]
  ring

/-- The long arc of port `+1` is the union of its two halves. -/
theorem range_longArc_false : range (portCurve (r := r) false) = eAUR r ∪ eADR r := by
  have hp := Real.pi_pos
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    have hu0 := u.2.1; have hu1 := u.2.2
    show GeneratorOutsideCutQuad.repr (longArc (r := r) false u) ∈ _
    rw [longArc_eq]
    simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte]
    rcases le_or_gt (2 * Real.pi) (Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) with h | h
    · left
      obtain ⟨t, ht⟩ := mem_range_circSeg (α := Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) (c := 1) (R := 1 / 4) (θ₁ := 2 * Real.pi) (θ₂ := 5 * Real.pi / 2 - r / 2)
        (by linarith) (by rw [min_eq_left (by linarith)]; exact h)
        (by rw [max_eq_right (by linarith)]; nlinarith)
      exact ⟨t, by show GeneratorOutsideCutQuad.repr (aUR r t) = _; rw [aUR, ht]⟩
    · right
      obtain ⟨t, ht⟩ := mem_range_circSeg (α := Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) (c := 1) (R := 1 / 4) (θ₁ := 2 * Real.pi) (θ₂ := Real.pi / 2 + r / 2)
        (by linarith) (by rw [min_eq_right (by linarith)]; nlinarith)
        (by rw [max_eq_left (by linarith)]; exact h.le)
      exact ⟨t, by show GeneratorOutsideCutQuad.repr (aDR r t) = _; rw [aDR, ht]⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · obtain ⟨θ, h1, h2, hθ⟩ := circSeg_angle (c := 1) (R := 1 / 4) (θ₁ := 2 * Real.pi)
        (θ₂ := 5 * Real.pi / 2 - r / 2) t
      rw [min_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2
      show GeneratorOutsideCutQuad.repr (aUR r t) ∈ _
      rw [aUR, hθ]
      exact mem_range_longArc hrpi false (by linarith) h2
    · obtain ⟨θ, h1, h2, hθ⟩ := circSeg_angle (c := 1) (R := 1 / 4) (θ₁ := 2 * Real.pi) (θ₂ := Real.pi / 2 + r / 2) t
      rw [min_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2
      show GeneratorOutsideCutQuad.repr (aDR r t) ∈ _
      rw [aDR, hθ]
      exact mem_range_longArc hrpi false h1 (by linarith)

/-- The long arc of port `-1` is the union of its two halves. -/
theorem range_longArc_true : range (portCurve (r := r) true) = eAUL r ∪ eADL r := by
  have hp := Real.pi_pos
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    have hu0 := u.2.1; have hu1 := u.2.2
    show GeneratorOutsideCutQuad.repr (longArc (r := r) true u) ∈ _
    rw [longArc_eq]
    simp only [GlobalSelfPlumbing.center, ↓reduceIte]
    rcases le_or_gt (Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) Real.pi with h | h
    · left
      obtain ⟨t, ht⟩ := mem_range_circSeg (α := Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) (c := -1) (R := 1 / 4) (θ₁ := Real.pi / 2 + r / 2) (θ₂ := Real.pi)
        (by linarith) (by rw [min_eq_left (by linarith)]; nlinarith)
        (by rw [max_eq_right (by linarith)]; exact h)
      exact ⟨t, by show GeneratorOutsideCutQuad.repr (aUL r t) = _; rw [aUL, ht]⟩
    · right
      obtain ⟨t, ht⟩ := mem_range_circSeg (α := Real.pi / 2 + r / 2 + (2 * Real.pi - r) * (u : ℝ)) (c := -1) (R := 1 / 4) (θ₁ := 5 * Real.pi / 2 - r / 2) (θ₂ := Real.pi)
        (by linarith) (by rw [min_eq_right (by linarith)]; exact h.le)
        (by rw [max_eq_left (by linarith)]; nlinarith)
      exact ⟨t, by show GeneratorOutsideCutQuad.repr (aDL r t) = _; rw [aDL, ht]⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · obtain ⟨θ, h1, h2, hθ⟩ := circSeg_angle (c := -1) (R := 1 / 4) (θ₁ := Real.pi / 2 + r / 2) (θ₂ := Real.pi) t
      rw [min_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2
      show GeneratorOutsideCutQuad.repr (aUL r t) ∈ _
      rw [aUL, hθ]
      exact mem_range_longArc hrpi true h1 (by linarith)
    · obtain ⟨θ, h1, h2, hθ⟩ := circSeg_angle (c := -1) (R := 1 / 4) (θ₁ := 5 * Real.pi / 2 - r / 2)
        (θ₂ := Real.pi) t
      rw [min_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2
      show GeneratorOutsideCutQuad.repr (aDL r t) ∈ _
      rw [aDL, hθ]
      exact mem_range_longArc hrpi true (by linarith) h2

include hstrip in
/-- **Our contour is the library contour.** -/
theorem Cn_eq_contour : Cn hr0 hstrip = contour hr0 hrpi hstrip := by
  rw [contour_eq, range_longArc_true hr0 hrpi, range_longArc_false hr0 hrpi]
  show (eAUR r ∪ eEF hr0 hstrip ∪ eAUL r) ∪ (eADR r ∪ eET hr0 hstrip ∪ eADL r) =
    (eEF hr0 hstrip ∪ (eAUL r ∪ eADL r)) ∪ (eET hr0 hstrip ∪ (eAUR r ∪ eADR r))
  ext z; simp only [mem_union]; tauto

end library

/-! ### The library region -/

section region
variable {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) (hstrip : r ≤ GeneratorOutsideRibbon.radius)
include hr0 hrpi hstrip

omit hr0 hrpi hstrip in
theorem interior_closure_inside {J : Set E2} (hJ : Schoenflies.IsJordanCurve J) :
    interior (closure (Schoenflies.inside J)) = Schoenflies.inside J := by
  have hsep := Schoenflies.jordan_curve_theorem hJ
  apply Subset.antisymm
  · intro x hx
    rw [closure_inside_eq hJ] at hx
    have hx' := interior_subset hx
    rcases hx' with h | h
    · exact h
    · exfalso
      have hfr : x ∈ closure (Schoenflies.outside J) := by
        rw [← hsep.frontier_outside] at h; exact h.1
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hfr _ isOpen_interior hx
      rcases interior_subset hy1 with h' | h'
      · exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside h' hy2
      · exact hy2.1 h'
  · exact interior_maximal subset_closure hsep.isOpen_inside

/-- **The library outside kept region is the union of the two closed Jordan cells.** -/
theorem outside_region_eq :
    GeneratorOutsideCutQuad.repr '' (closedBall (0 : ℂ) 3 \ interior (GeneratorOutsideFilledBand.filledBand hstrip)) =
      closure (Schoenflies.inside (Lup hr0 hstrip)) ∪ closure (Schoenflies.inside (Ldn hr0 hstrip)) := by
  rw [← outside_cells hr0 hrpi hstrip, image_sdiff GeneratorOutsideCutQuad.repr.injective, D3_union_inside,
    GeneratorOutsideCutQuad.repr.image_interior,
    GeneratorFilledBandBoundary.filledBand_eq_closedRegion hr0 hrpi hstrip, interior_closure_inside
      (GeneratorOutsideCutQuad.isJordanCurve_contour hr0 hrpi hstrip), Cn_eq_contour hr0 hrpi hstrip]

end region

end Poincare4D.ActualBoundaryPsi.OutsideCells
