import ActualMarkedQuadrantFlattening

/-!
# DS163: actual ambient frontier of the original literal target cell

The literal cell `cell s false false` is the original target-window coordinate
set intersected with the original positive spatial quadrant.  It is not defined
as the range of any desired product or frontier map.

The two compiled actual groove pushes give one genuine global ambient
homeomorphism `g = aPushHomeomorph.trans bPushHomeomorph`.  Combining
`cell_iff_afterA_push` with `afterA_iff_bPush_quarterCylinder` identifies the
literal cell globally with the honest `g`-preimage of the un-grooved closed
quarter cylinder.  Its ambient frontier is therefore transported exactly by
`g`, and the already compiled full-floor/full-ceiling/old-cut label laws
translate the cylinder boundary back to the original face labels.  In
particular a point on the flattened ribbon is read as an original floor or
ceiling point, never as an old coordinate cut.

No frontier homeomorphism, disk certificate, extra geometric hypothesis or
replacement cell is introduced here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualLiteralCellFrontier

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

/-- The global ambient homeomorphism obtained by pushing the actual A groove
and then the actual B groove.  Both factors are compiled global
homeomorphisms, so no ambient extension is assumed. -/
def g : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
  aPushHomeomorph.trans bPushHomeomorph

@[simp] theorem g_apply (z : ℝ × ℂ) : g z = bPush (aPush z) := rfl

/-- The literal two-groove cell is exactly the ambient `g`-preimage of the
un-grooved closed quarter cylinder, for every ambient point. -/
theorem cell_eq_preimage_quarterCylinder (s : Bool) :
    cell s false false = g ⁻¹' quarterCylinder := by
  ext z
  exact (cell_iff_afterA_push s z).trans (afterA_iff_bPush_quarterCylinder (aPush z))

/-- The auxiliary closed quarter disk of radius eight in the flattened
imaginary coordinate.  It is the actual literal transverse fibre. -/
def quarterDisk : Set ℂ :=
  {w | ‖w‖ ≤ 8 ∧ 0 ≤ w.re ∧ 0 ≤ w.im}

theorem quarterCylinder_eq_prod :
    quarterCylinder = windowInterval ×ˢ quarterDisk := rfl

theorem isClosed_quarterDisk : IsClosed quarterDisk := by
  have h2 : IsClosed {w : ℂ | ‖w‖ ≤ 8} :=
    isClosed_le continuous_norm continuous_const
  have h3 : IsClosed {w : ℂ | 0 ≤ w.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have h4 : IsClosed {w : ℂ | 0 ≤ w.im} :=
    isClosed_le continuous_const Complex.continuous_im
  have h : quarterDisk = {w : ℂ | ‖w‖ ≤ 8} ∩ {w : ℂ | 0 ≤ w.re} ∩
      {w : ℂ | 0 ≤ w.im} := by
    ext w
    simp only [quarterDisk, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [h]
  exact (h2.inter h3).inter h4

theorem isClosed_quarterCylinder : IsClosed quarterCylinder := by
  have h1 : IsClosed {z : ℝ × ℂ | z.1 ∈ windowInterval} := by
    rw [windowInterval]
    exact isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {z : ℝ × ℂ | ‖z.2‖ ≤ 8} :=
    isClosed_le (continuous_norm.comp continuous_snd) continuous_const
  have h3 : IsClosed {z : ℝ × ℂ | 0 ≤ z.2.re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
  have h4 : IsClosed {z : ℝ × ℂ | 0 ≤ z.2.im} :=
    isClosed_le continuous_const (Complex.continuous_im.comp continuous_snd)
  have h : quarterCylinder = {z : ℝ × ℂ | z.1 ∈ windowInterval} ∩
      {z : ℝ × ℂ | ‖z.2‖ ≤ 8} ∩ {z : ℝ × ℂ | 0 ≤ z.2.re} ∩
      {z : ℝ × ℂ | 0 ≤ z.2.im} := by
    ext z
    simp only [quarterCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [h]
  exact ((h1.inter h2).inter h3).inter h4

/-- The strict interior of the literal closed quarter disk: radius and both
spatial coordinates are simultaneously strict. -/
theorem interior_quarterDisk :
    interior quarterDisk = {w : ℂ | ‖w‖ < 8 ∧ 0 < w.re ∧ 0 < w.im} := by
  ext w
  constructor
  · intro hw
    have hb : w ∈ interior (closedBall (0 : ℂ) 8) :=
      interior_mono (fun z hz => by
        rw [mem_closedBall_zero_iff]
        exact hz.1) hw
    rw [interior_closedBall' (0 : ℂ) 8] at hb
    have hr : w ∈ interior {z : ℂ | 0 ≤ z.re} :=
      interior_mono (fun z hz => hz.2.1) hw
    have hi : w ∈ interior {z : ℂ | 0 ≤ z.im} :=
      interior_mono (fun z hz => hz.2.2) hw
    have hrOpen : IsOpenMap Complex.re := by
      change IsOpenMap (Prod.fst ∘ Complex.equivRealProdCLM.toHomeomorph)
      exact isOpenMap_fst.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    have hiOpen : IsOpenMap Complex.im := by
      change IsOpenMap (Prod.snd ∘ Complex.equivRealProdCLM.toHomeomorph)
      exact isOpenMap_snd.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    rw [show {z : ℂ | 0 ≤ z.re} = Complex.re ⁻¹' Set.Ici (0 : ℝ) from rfl] at hr
    rw [← hrOpen.preimage_interior_eq_interior_preimage Complex.continuous_re
      (Set.Ici (0 : ℝ)), interior_Ici] at hr
    rw [show {z : ℂ | 0 ≤ z.im} = Complex.im ⁻¹' Set.Ici (0 : ℝ) from rfl] at hi
    rw [← hiOpen.preimage_interior_eq_interior_preimage Complex.continuous_im
      (Set.Ici (0 : ℝ)), interior_Ici] at hi
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mem_ball_zero_iff] using hb
    · simpa only [Set.mem_preimage, Set.mem_Ioi] using hr
    · simpa only [Set.mem_preimage, Set.mem_Ioi] using hi
  · rintro ⟨hn, hr, hi⟩
    refine interior_maximal
      (t := {z : ℂ | ‖z‖ < 8 ∧ 0 < z.re ∧ 0 < z.im}) ?_ ?_ ⟨hn, hr, hi⟩
    · intro z hz
      exact ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩
    · exact (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_const Complex.continuous_im))

/-- The strict interior of the un-grooved literal quarter cylinder: all five
closed constraints are simultaneously strict. -/
theorem interior_quarterCylinder :
    interior quarterCylinder =
      {q : ℝ × ℂ | thF' < q.1 ∧ q.1 < 2 * Real.pi + 1 / 4 ∧
        ‖q.2‖ < 8 ∧ 0 < q.2.re ∧ 0 < q.2.im} := by
  have hI : interior windowInterval = Set.Ioo thF' (2 * Real.pi + 1 / 4) := by
    rw [windowInterval, interior_Icc]
  rw [show quarterCylinder = windowInterval ×ˢ quarterDisk from rfl,
    interior_prod_eq, hI, interior_quarterDisk]
  ext q
  simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq]
  tauto

/-- Boundary of the un-grooved literal quarter cylinder: membership plus one
of the two height endpoints, the outer radius, or one of the two coordinate
cuts.  The statement keeps the membership conjunct, so it is an actual
frontier description rather than a range replacement. -/
theorem frontier_quarterCylinder (q : ℝ × ℂ) :
    q ∈ frontier quarterCylinder ↔
      q ∈ quarterCylinder ∧
        (q.1 = thF' ∨ q.1 = 2 * Real.pi + 1 / 4 ∨ ‖q.2‖ = 8 ∨
          q.2.re = 0 ∨ q.2.im = 0) := by
  have hclosed : IsClosed quarterCylinder := isClosed_quarterCylinder
  rw [frontier, hclosed.closure_eq, interior_quarterCylinder, Set.mem_sdiff]
  constructor
  · rintro ⟨hQ, hnot⟩
    refine ⟨hQ, ?_⟩
    by_contra h
    push Not at h
    have hI := hQ.1
    change thF' ≤ q.1 ∧ q.1 ≤ 2 * Real.pi + 1 / 4 at hI
    exact hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm h.1),
      lt_of_le_of_ne hI.2 h.2.1,
      lt_of_le_of_ne hQ.2.1 h.2.2.1,
      lt_of_le_of_ne hQ.2.2.1 (Ne.symm h.2.2.2.1),
      lt_of_le_of_ne hQ.2.2.2 (Ne.symm h.2.2.2.2)⟩
  · rintro ⟨hQ, h | h | h | h | h⟩
    · refine ⟨hQ, ?_⟩
      rintro ⟨h1, -, -, -, -⟩
      linarith
    · refine ⟨hQ, ?_⟩
      rintro ⟨-, h2, -, -, -⟩
      linarith
    · refine ⟨hQ, ?_⟩
      rintro ⟨-, -, h3, -, -⟩
      linarith
    · refine ⟨hQ, ?_⟩
      rintro ⟨-, -, -, h4, -⟩
      linarith
    · refine ⟨hQ, ?_⟩
      rintro ⟨-, -, -, -, h5⟩
      linarith

/-- Complementary halves of the flattened `im = 0` plane: the preserved old
imaginary cut and the new A ribbon.  This is only a partition of that plane;
it is not asserted to be the whole flattened plane. -/
theorem oldACutLabel_or_aRibbon {w : ℝ × ℂ} (h : w.2.im = 0) :
    oldACutLabel w ∨ aRibbon w := by
  rcases le_total (grooveRadius ^ 2) ((archARadius w - 1) ^ 2) with hle | hge
  · exact Or.inl ⟨h, hle⟩
  · exact Or.inr ⟨h, hge⟩

/-- Complementary halves of the flattened `re = 0` plane: the preserved old
real cut and the new B ribbon. -/
theorem oldBCutLabel_or_bRibbon {w : ℝ × ℂ} (h : w.2.re = 0) :
    oldBCutLabel w ∨ bRibbon w := by
  rcases le_total (grooveRadius ^ 2) ((archBRadius w - 1) ^ 2) with hle | hge
  · exact Or.inl ⟨h, hle⟩
  · exact Or.inr ⟨h, hge⟩

/-- The outer radius is transported exactly by `g` on the literal cell, using
the pointwise fixed outer laws and injectivity of the genuine homeomorphism.
No global norm preservation is asserted. -/
theorem norm_g_iff (s : Bool) {x : ℝ × ℂ} (hx : x ∈ cell s false false) :
    ‖(g x).2‖ = 8 ↔ ‖x.2‖ = 8 := by
  constructor
  · intro hn
    have hy : g x ∈ quarterCylinder := by
      simpa only [cell_eq_preimage_quarterCylinder s, Set.mem_preimage] using hx
    have hyre : 0 ≤ (g x).2.re := hy.2.2.1
    have hyim : 0 ≤ (g x).2.im := hy.2.2.2
    have hfa : aPush (g x) = g x := aPush_fixed_outer hyre hyim hn
    have hfb : bPush (g x) = g x := bPush_fixed_outer hyre hyim hn
    have hgg : g (g x) = g x := by
      rw [g_apply (g x), hfa, hfb]
    have hxg : x = g x := g.injective hgg.symm
    rw [hxg]
    exact hn
  · intro hn
    have houter : (flattenBoth s ⟨x, hx⟩ : ℝ × ℂ) = x :=
      flattenBoth_outer s ⟨x, hx⟩ hn
    have hgx : g x = x := by
      change bPush (aPush x) = x
      rw [← flattenBoth_formula s ⟨x, hx⟩]
      exact houter
    rw [hgx]
    exact hn

/-- Transport of the five flattened boundary conditions back to the literal
original face labels.  Floor and ceiling become the actual original floor and
ceiling surfaces (including their bands and ribbons); the old coordinate cuts
are recovered from the complementary preserved label; the outer radius is
recovered by `norm_g_iff`. -/
theorem frontier_condition_iff (s : Bool) {x : ℝ × ℂ}
    (hx : x ∈ cell s false false) :
    ((g x).1 = thF' ∨ (g x).1 = 2 * Real.pi + 1 / 4 ∨ ‖(g x).2‖ = 8 ∨
      (g x).2.re = 0 ∨ (g x).2.im = 0) ↔
    (x ∈ floorSurf (xor s true) ∨ x ∈ windowR s '' floorSurf (xor s true) ∨
      ‖x.2‖ = 8 ∨ x.2.re = 0 ∨ x.2.im = 0) := by
  have hfloor : x ∈ floorSurf (xor s true) ↔
      ((g x).1 = thF' ∨ aRibbon (g x)) := by
    simpa only [fullFloorLabel, flattenBoth_formula, g_apply] using
      (flattenBoth_full_floor_iff s ⟨x, hx⟩)
  have hceil : x ∈ windowR s '' floorSurf (xor s true) ↔
      ((g x).1 = 2 * Real.pi + 1 / 4 ∨ bRibbon (g x)) := by
    simpa only [fullCeilingLabel, flattenBoth_formula, g_apply] using
      (flattenBoth_full_ceiling_iff s ⟨x, hx⟩)
  have hcutI : x.2.im = 0 ↔ oldACutLabel (g x) := by
    simpa only [flattenBoth_formula, g_apply] using
      (flattenBoth_old_imag_cut_iff s ⟨x, hx⟩)
  have hcutR : x.2.re = 0 ↔ oldBCutLabel (g x) := by
    simpa only [flattenBoth_formula, g_apply] using
      (flattenBoth_old_real_cut_iff s ⟨x, hx⟩)
  have hN : ‖x.2‖ = 8 ↔ ‖(g x).2‖ = 8 := (norm_g_iff s hx).symm
  have hA : aRibbon (g x) → (g x).2.im = 0 := fun h => h.1
  have hB : bRibbon (g x) → (g x).2.re = 0 := fun h => h.1
  have hO : oldACutLabel (g x) → (g x).2.im = 0 := fun h => h.1
  have hP : oldBCutLabel (g x) → (g x).2.re = 0 := fun h => h.1
  have hsplitI : (g x).2.im = 0 → oldACutLabel (g x) ∨ aRibbon (g x) :=
    fun h => oldACutLabel_or_aRibbon h
  have hsplitR : (g x).2.re = 0 → oldBCutLabel (g x) ∨ bRibbon (g x) :=
    fun h => oldBCutLabel_or_bRibbon h
  tauto

/-- **DS163 terminal.**  The ambient frontier in `ℝ × ℂ` of the original
literal cell is exactly its membership together with the actual original
floor, the actual original ceiling image, the outer cylinder radius, and the
two original coordinate cuts.  The cell itself is the literal target-window
coordinate set intersected with the original positive quadrant; it is not a
range-defined replacement, and the full original floor includes its band. -/
theorem frontier_cell (s : Bool) (x : ℝ × ℂ) :
    x ∈ frontier (cell s false false) ↔
      x ∈ cell s false false ∧
        (x ∈ floorSurf (xor s true) ∨
         x ∈ windowR s '' floorSurf (xor s true) ∨
         ‖x.2‖ = 8 ∨ x.2.re = 0 ∨ x.2.im = 0) := by
  have hpre : x ∈ frontier (cell s false false) ↔
      g x ∈ frontier quarterCylinder := by
    rw [cell_eq_preimage_quarterCylinder s, ← Homeomorph.preimage_frontier g]
    exact Iff.rfl
  rw [hpre, frontier_quarterCylinder]
  constructor
  · rintro ⟨hy, hcond⟩
    have hx : x ∈ cell s false false := by
      simpa only [cell_eq_preimage_quarterCylinder s, Set.mem_preimage] using hy
    exact ⟨hx, (frontier_condition_iff s hx).mp hcond⟩
  · rintro ⟨hx, hcond⟩
    have hy : g x ∈ quarterCylinder := by
      simpa only [cell_eq_preimage_quarterCylinder s, Set.mem_preimage] using hx
    exact ⟨hy, (frontier_condition_iff s hx).mpr hcond⟩

/-- The literal cell is closed in the ambient plane, transported from the
closed quarter cylinder by the genuine global homeomorphism `g`. -/
theorem isClosed_cell (s : Bool) : IsClosed (cell s false false) := by
  rw [cell_eq_preimage_quarterCylinder s]
  exact isClosed_quarterCylinder.preimage g.continuous

end Poincare4D.ActualLiteralCellFrontier
