import JunctionOpen

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the closed port disk point and port polar coordinates

**The closed port disk point** (`cdisk`). The ORIGINAL CP3 port disk chart (`diskChart`) covers only
`‖w‖ < normalRadius`. The seam points have `‖w‖ = normalRadius`, so they are NOT in `diskSource`. On
`cReg a = {normalRadius < |b − c| < 1/2, ‖w‖ ≤ normalRadius}`:
- `cdisk` is the outside point for `portRadius ≤ |b − c|` and the patch point otherwise. It agrees with `diskChart`
  on `diskSource` (`cdisk_eq_diskChart`).
- At the port circle the two descriptions agree by the original port coherence (`cdisk_le`).
- `cdisk` is continuous and injective.
- It maps relatively open sets to open sets of the original adjunction (`isOpen_cdisk_image`), by the same
  quotient argument as the CP3 disk chart. Away from the core, `|b − c| > normalRadius` forces the patch points of
  the region onto the `‖w‖ ≤ normalRadius` branch of the cross set.
- Interior points are exactly `‖w‖ < normalRadius` (`cdisk_interior_iff`). Points with `w ≠ 0` are off the
  original core (`cdisk_not_core`).

**Port polar coordinates.** `jDiskInv` inverts `jDisk` on admissible polar points, with both phases read in the
window around `π/2` (`jDiskInv_jDisk`, `jDisk_jDiskInv`). It is smooth on the phase-window domain (`cda_jDiskInv`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

variable {n : ℕ}

/-! ### The closed port disk point -/

/-- The closed port disk region away from the core: `normalRadius < |b − c| < 1/2`, `‖w‖ ≤ normalRadius`. -/
def cReg (a : Label n) : Set Ambient :=
  {p | normalRadius < dist p.1 (center a) ∧ dist p.1 (center a) < 1 / 2 ∧ ‖p.2‖ ≤ normalRadius}

/-- **The closed port disk point**: the outside point where `portRadius ≤ |b − c|`, the patch point otherwise. -/
def cdisk (sign : Fin n → Bool) (a : Label n) (p : cReg a) : FiniteKinkPlumbing.Space sign :=
  if h : portRadius ≤ dist (p : Ambient).1 (center a) then
    FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p : Ambient).1, outside_mem h p.2.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.2⟩)
  else
    FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.2 (not_le.mp h).le⟩)

theorem cdisk_out (sign : Fin n → Bool) (a : Label n) (p : cReg a) (h : portRadius ≤ dist (p : Ambient).1 (center a)) :
    cdisk sign a p = FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p : Ambient).1, outside_mem h p.2.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.2⟩) :=
  dite_eq_left h

theorem cdisk_le (sign : Fin n → Bool) (a : Label n) (p : cReg a) (h : dist (p : Ambient).1 (center a) ≤ portRadius) :
    cdisk sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.2 h⟩) := by
  rcases h.lt_or_eq with h | h
  · exact dite_eq_right (not_le.mpr h)
  rw [cdisk_out sign a p h.ge]
  let t : GlobalSelfPlumbing.Torus :=
    (⟨(p : Ambient).1 - center a, mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact h)⟩,
      ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.2⟩)
  have ho : ((⟨(p : Ambient).1, outside_mem h.ge p.2.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.2⟩) :
      FiniteKinkPorts.Outside n) = FiniteKinkPorts.outsidePort ⟨a, t⟩ := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (p : Ambient).1 = center a + ((p : Ambient).1 - center a)
    rw [add_sub_cancel]
  rw [ho, ← FiniteKinkPlumbing.port_coherence sign ⟨a, t⟩]
  congr 1
  apply (homeo sign a.1).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change KinkyPlumbing.closedRealization (sign a.1) _ (GlobalSelfPlumbing.localPorts (sign a.1) (a.2, t)) = _
  rw [realization_localPorts]
  show _ = patchCoord sign a p
  unfold patchCoord portMap
  split_ifs <;> rfl

theorem diskSource_sub_cReg {a : Label n} {p : Ambient} (hp : p ∈ diskSource a) (hn : normalRadius < dist p.1 (center a)) :
    p ∈ cReg a := ⟨hn, hp.1, hp.2.le⟩

/-- On the open part the closed disk point is the ORIGINAL CP3 disk chart. -/
theorem cdisk_eq_diskChart (sign : Fin n → Bool) (a : Label n) (p : cReg a) (hp : (p : Ambient) ∈ diskSource a) :
    cdisk sign a p = diskChart sign a ⟨p, hp⟩ := by
  by_cases h : portRadius ≤ dist (p : Ambient).1 (center a)
  · rw [cdisk_out sign a p h, diskChart_out sign a ⟨p, hp⟩ h]
  · rw [cdisk_le sign a p (not_le.mp h).le, diskChart_le sign a ⟨p, hp⟩ (not_le.mp h).le]

theorem patchCoord_norms_le (sign : Fin n → Bool) (a : Label n) {p : Ambient} (hw : ‖p.2‖ ≤ normalRadius)
    (hb : dist p.1 (center a) < portRadius) :
    ‖(patchCoord sign a p).1‖ < portRadius ∧ ‖(patchCoord sign a p).2‖ < portRadius := by
  have hnp : normalRadius < portRadius := by norm_num
  rw [dist_eq_norm] at hb
  unfold patchCoord portMap
  split_ifs
  · change ‖KinkyPlumbing.planeTwist _ p.2‖ < _ ∧ ‖KinkyPlumbing.planeTwist _ (p.1 - center a)‖ < _
    rw [norm_planeTwist, norm_planeTwist]
    exact ⟨hw.trans_lt hnp, hb⟩
  · exact ⟨hb, hw.trans_lt hnp⟩

theorem cdisk_in_ne_lower (sign : Fin n → Bool) (a : Label n) (p : cReg a)
    (h : dist (p : Ambient).1 (center a) < portRadius) (o : FiniteKinkPorts.Outside n) :
    cdisk sign a p ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [cdisk_le sign a p h.le]
  have hn := patchCoord_norms_le sign a p.2.2.2 h
  apply cell_ne_lower
  · rw [realization_symm]; exact hn.1
  · rw [realization_symm]; exact hn.2

theorem cdisk_injective (sign : Fin n → Bool) (a : Label n) : Injective (cdisk sign a) := by
  intro p q hpq
  by_cases hp : portRadius ≤ dist (p : Ambient).1 (center a) <;>
    by_cases hq : portRadius ≤ dist (q : Ambient).1 (center a)
  · rw [cdisk_out sign a p hp, cdisk_out sign a q hq] at hpq
    exact Subtype.ext (outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hpq))
  · rw [cdisk_out sign a p hp] at hpq
    exact absurd hpq.symm (cdisk_in_ne_lower sign a q (not_le.mp hq) _)
  · rw [cdisk_out sign a q hq] at hpq
    exact absurd hpq (cdisk_in_ne_lower sign a p (not_le.mp hp) _)
  · rw [cdisk_le sign a p (not_le.mp hp).le, cdisk_le sign a q (not_le.mp hq).le] at hpq
    have h1 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective hpq
    have h2 := congrArg (fun y : KinkyPlumbing.closedCrossSet normalRadius portRadius => portMap sign a (y : Ambient))
      ((homeo sign a.1).symm.injective h1)
    simp only [patchCoord, portMap_portMap] at h2
    apply Subtype.ext
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h2
    exact Prod.ext (sub_left_inj.mp e1) e2

theorem continuous_cdisk (sign : Fin n → Bool) (a : Label n) : Continuous (cdisk sign a) := by
  let s₁ : Set (cReg a) := {p | portRadius ≤ dist (p : Ambient).1 (center a)}
  let s₂ : Set (cReg a) := {p | dist (p : Ambient).1 (center a) ≤ portRadius}
  have hd : Continuous fun p : cReg a => dist (p : Ambient).1 (center a) :=
    (continuous_fst.comp continuous_subtype_val).dist continuous_const
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const hd
  have hs₂ : IsClosed s₂ := isClosed_le hd continuous_const
  have h₁ : ContinuousOn (cdisk sign a) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (cdisk sign a) = fun p : s₁ => FiniteKinkPlumbing.outsideInclusion sign
        (⟨(p.1 : Ambient).1, outside_mem p.2 p.1.2.2.1⟩,
          ⟨(p.1 : Ambient).2, mem_closedBall_zero_iff.mpr p.1.2.2.2⟩) := by
      funext p
      exact cdisk_out sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have h₂ : ContinuousOn (cdisk sign a) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (cdisk sign a) = fun p : s₂ => FiniteKinkPlumbing.localInclusion sign a.1
        ((homeo sign a.1).symm ⟨patchCoord sign a (p.1 : Ambient), patchCoord_mem_le sign a p.1.2.2.2 p.2⟩) := by
      funext p
      exact cdisk_le sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
      ((homeo sign a.1).symm.continuous.comp
        (((continuous_patchCoord sign a).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hu : s₁ ∪ s₂ = univ :=
    eq_univ_of_forall fun p => (le_total portRadius (dist (p : Ambient).1 (center a)) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂


/-- Away from the core, the patch points of the closed disk region have `‖w‖ ≤ normalRadius`. -/
theorem diskPoint_w_le (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1))
    (h : normalRadius < dist (diskPoint sign a q).1 (center a)) : ‖(diskPoint sign a q).2‖ ≤ normalRadius := by
  have hz := (homeo sign a.1 q).2
  rw [dist_eq_norm] at h
  unfold diskPoint portMap at h ⊢
  split_ifs at h ⊢ with ha
  · change normalRadius < ‖KinkyPlumbing.planeTwist _ (homeo sign a.1 q : Ambient).2 + center a - center a‖ at h
    change ‖KinkyPlumbing.planeTwist _ (homeo sign a.1 q : Ambient).1 + 0‖ ≤ normalRadius
    rw [add_sub_cancel_right, norm_planeTwist] at h
    rw [add_zero, norm_planeTwist]
    rcases hz with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (not_le.mpr h)
    · exact h1
  · change normalRadius < ‖(homeo sign a.1 q : Ambient).1 + center a - center a‖ at h
    change ‖(homeo sign a.1 q : Ambient).2 + 0‖ ≤ normalRadius
    rw [add_sub_cancel_right] at h
    rw [add_zero]
    rcases hz with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1 (not_le.mpr h)

/-- The open part of the closed disk region, without the normal condition. -/
def cRegO (a : Label n) : Set Ambient := {p | normalRadius < dist p.1 (center a) ∧ dist p.1 (center a) < 1 / 2}

theorem isOpen_cRegO (a : Label n) : IsOpen (cRegO a) :=
  (isOpen_lt continuous_const (continuous_fst.dist continuous_const)).inter
    (isOpen_lt (continuous_fst.dist continuous_const) continuous_const)

/-- **Open images.** The closed disk point maps relatively open subsets of its region to open sets of the
ORIGINAL block. -/
theorem isOpen_cdisk_image (sign : Fin n → Bool) (a : Label n) {S' : Set Ambient} (hS' : IsOpen S') :
    IsOpen (cdisk sign a '' {p : cReg a | (p : Ambient) ∈ S'}) := by
  have hO : IsOpen (S' ∩ cRegO a) := hS'.inter (isOpen_cRegO a)
  apply (isQuotientMap_adjunctionMk (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort).isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · rw [isOpen_sigma_iff]
    intro k
    by_cases hk : k = a.1
    · subst hk
      have he : (fun q : GlobalSelfPlumbing.LocalPatch (sign a.1) => (⟨a.1, q⟩ : FiniteKinkPlumbing.LocalPatches sign)) ⁻¹'
          (Sum.inl ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
            (cdisk sign a '' {p : cReg a | (p : Ambient) ∈ S'}))) = diskPoint sign a ⁻¹' (S' ∩ cRegO a) := by
        ext q
        simp only [mem_preimage, mem_image]
        constructor
        · rintro ⟨p, hp, he⟩
          change cdisk sign a p = FiniteKinkPlumbing.localInclusion sign a.1 q at he
          by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
          · rw [cdisk_le sign a p hd] at he
            have hq := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective he
            subst hq
            have : diskPoint sign a ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.2 hd⟩) =
                (p : Ambient) := by
              unfold diskPoint
              rw [Homeomorph.apply_symm_apply]
              exact diskPoint_patchCoord sign a p
            rw [this]
            exact ⟨hp, p.2.1, p.2.2.1⟩
          · rw [cdisk_out sign a p (le_of_lt (not_le.mp hd))] at he
            obtain ⟨b, hb⟩ := lower_eq_cell sign a.1 q _ he
            have hl := label_eq_of_close p.2.2.1 hb
            rw [← hl] at hb
            exact absurd hb.le hd
        · rintro ⟨hq, hqs⟩
          have hmem : diskPoint sign a q ∈ cReg a := ⟨hqs.1, hqs.2, diskPoint_w_le sign a q hqs.1⟩
          refine ⟨⟨diskPoint sign a q, hmem⟩, hq, ?_⟩
          change cdisk sign a ⟨diskPoint sign a q, hmem⟩ = FiniteKinkPlumbing.localInclusion sign a.1 q
          rw [cdisk_le sign a _ (diskPoint_dist sign a q)]
          congr 1
          apply (homeo sign a.1).injective
          rw [Homeomorph.apply_symm_apply]
          exact Subtype.ext (patchCoord_diskPoint sign a q)
      rw [he]
      exact hO.preimage (continuous_diskPoint sign a)
    · have he : (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (⟨k, q⟩ : FiniteKinkPlumbing.LocalPatches sign)) ⁻¹'
          (Sum.inl ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
            (cdisk sign a '' {p : cReg a | (p : Ambient) ∈ S'}))) = ∅ := by
        ext q
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p _ he
        change cdisk sign a p = FiniteKinkPlumbing.localInclusion sign k q at he
        by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
        · rw [cdisk_le sign a p hd] at he
          have := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
          exact hk (congrArg Sigma.fst this).symm
        · rw [cdisk_out sign a p (le_of_lt (not_le.mp hd))] at he
          obtain ⟨b, hb⟩ := lower_eq_cell sign k q _ he
          have hl := label_eq_of_close p.2.2.1 hb
          exact hk (congrArg Prod.fst hl).symm
      rw [he]
      exact isOpen_empty
  · have he : Sum.inr ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
        (cdisk sign a '' {p : cReg a | (p : Ambient) ∈ S'})) =
        (fun o : FiniteKinkPorts.Outside n => ((o.1 : Plane), (o.2 : Plane))) ⁻¹' (S' ∩ cRegO a) := by
      ext o
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hp, he⟩
        change cdisk sign a p = FiniteKinkPlumbing.outsideInclusion sign o at he
        by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
        · rw [cdisk_out sign a p hd] at he
          have := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he)
          rw [← this]
          exact ⟨hp, p.2.1, p.2.2.1⟩
        · exact absurd he (cdisk_in_ne_lower sign a p (not_le.mp hd) o)
      · rintro ⟨ho, hos⟩
        have hmem : ((o.1 : Plane), (o.2 : Plane)) ∈ cReg a := ⟨hos.1, hos.2, mem_closedBall_zero_iff.mp o.2.2⟩
        refine ⟨⟨_, hmem⟩, ho, ?_⟩
        have hd : portRadius ≤ dist (o.1 : Plane) (center a) := by
          have := o.1.2.2
          rw [mem_iUnion, not_exists] at this
          exact not_lt.mp (this a)
        change cdisk sign a ⟨_, hmem⟩ = FiniteKinkPlumbing.outsideInclusion sign o
        rw [cdisk_out sign a _ hd]
    rw [he]
    exact hO.preimage ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))


theorem cReg_norm_lt {a : Label n} {p : Ambient} (hp : dist p.1 (center a) < 1 / 2) : ‖p.1‖ < outerRadius n := by
  have hc := FiniteKinkPorts.norm_center_le a
  have ht : ‖p.1‖ ≤ ‖center a‖ + dist p.1 (center a) := by
    rw [dist_eq_norm]
    calc ‖p.1‖ = ‖center a + (p.1 - center a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖center a‖ + ‖p.1 - center a‖ := norm_add_le _ _
  unfold outerRadius
  linarith

theorem patchCoord_norms_reg (sign : Fin n → Bool) (a : Label n) (p : Ambient) :
    (‖(patchCoord sign a p).1‖ = dist p.1 (center a) ∧ ‖(patchCoord sign a p).2‖ = ‖p.2‖) ∨
    (‖(patchCoord sign a p).2‖ = dist p.1 (center a) ∧ ‖(patchCoord sign a p).1‖ = ‖p.2‖) := by
  rw [dist_eq_norm]
  unfold patchCoord portMap
  split_ifs
  · right
    change ‖KinkyPlumbing.planeTwist _ (p.1 - center a)‖ = _ ∧ ‖KinkyPlumbing.planeTwist _ p.2‖ = _
    rw [norm_planeTwist, norm_planeTwist]; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

/-- **Interior points of the closed disk region are exactly `‖w‖ < normalRadius`.** -/
theorem cdisk_interior_iff (sign : Fin n → Bool) (a : Label n) (p : cReg a) :
    cdisk sign a p ∈ blockInterior sign ↔ ‖(p : Ambient).2‖ < normalRadius := by
  by_cases h : portRadius ≤ dist (p : Ambient).1 (center a)
  · rw [cdisk_out sign a p h, outsideInclusion_interior_iff]
    exact ⟨fun h => h.2, fun h' => ⟨cReg_norm_lt p.2.2.1, h'⟩⟩
  · rw [cdisk_le sign a p (not_le.mp h).le, localInclusion_interior_iff, realization_symm]
    have hn := p.2.1
    rcases patchCoord_norms_reg sign a p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨fun h => h.resolve_left (not_lt.mpr hn.le), Or.inr⟩
    · rw [h1, h2]
      exact ⟨fun h => h.resolve_right (not_lt.mpr hn.le), Or.inl⟩

/-- **Closed disk points with nonzero normal are off the ORIGINAL core.** -/
theorem cdisk_not_core (sign : Fin n → Bool) (a : Label n) (p : cReg a) (hw : (p : Ambient).2 ≠ 0) :
    cdisk sign a p ∉ FiniteKinkRetraction.coreSet sign := by
  by_cases h : portRadius < dist (p : Ambient).1 (center a)
  · rw [cdisk_out sign a p h.le]
    apply ThreeStageMeridian.outside_not_core
    · exact hw
    · rintro ⟨⟨a', b⟩, t⟩ ha
      have hd : dist (p : Ambient).1 (center (a', b)) = portRadius := by
        have := congrArg (fun o : FiniteKinkPorts.Outside n => (o.1 : Plane)) ha
        change center (a', b) + (t.1 : Plane) = (p : Ambient).1 at this
        rw [← this, dist_eq_norm, add_sub_cancel_left]
        exact mem_sphere_zero_iff_norm.mp t.1.2
      have hl := label_eq_of_close p.2.2.1 hd
      rw [← hl] at hd
      exact absurd hd (ne_of_gt h)
  · rw [cdisk_le sign a p (not_lt.mp h)]
    have hn := p.2.1
    have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    apply ThreeStageMeridian.local_not_core
    · rw [realization_symm]
      rcases patchCoord_norms_reg sign a p with ⟨h1, -⟩ | ⟨-, h1⟩
      · intro h0; rw [h0, norm_zero] at h1; linarith
      · intro h0; rw [h0, norm_zero] at h1; exact hw (norm_eq_zero.mp h1.symm)
    · rw [realization_symm]
      rcases patchCoord_norms_reg sign a p with ⟨-, h1⟩ | ⟨h1, -⟩
      · intro h0; rw [h0, norm_zero] at h1; exact hw (norm_eq_zero.mp h1.symm)
      · intro h0; rw [h0, norm_zero] at h1; linarith

/-! ### Port polar coordinates and their inverse -/

/-- The inverse of `jDisk` on admissible points. -/
def jDiskInv (negative : Bool) (c : ℂ) (x : Ambient) : ℂ × ℂ :=
  (⟨‖x.1 - c‖, ‖x.2‖⟩, ⟨argAt (Real.pi / 2) (x.1 - c),
    argAt (Real.pi / 2) x.2 + epsilon negative * argAt (Real.pi / 2) (x.1 - c) - phaseConstant negative⟩)

theorem jDisk_jDiskInv (negative : Bool) (c : ℂ) (x : Ambient) : jDisk negative c (jDiskInv negative c x) = x := by
  unfold jDisk jDiskInv
  refine Prod.ext ?_ ?_
  · change c + ‖x.1 - c‖ • (Circle.exp (argAt (Real.pi / 2) (x.1 - c)) : ℂ) = x.1
    rw [norm_smul_argAt, add_sub_cancel]
  · change ‖x.2‖ • (Circle.exp _ : ℂ) = x.2
    rw [show argAt (Real.pi / 2) x.2 + epsilon negative * argAt (Real.pi / 2) (x.1 - c) - phaseConstant negative -
      epsilon negative * argAt (Real.pi / 2) (x.1 - c) + phaseConstant negative = argAt (Real.pi / 2) x.2 by ring,
      norm_smul_argAt]

theorem jDiskInv_jDisk (negative : Bool) (c : ℂ) {y : ℂ × ℂ} (hy : jPolarOK negative y) :
    jDiskInv negative c (jDisk negative c y) = y := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hy
  have hr : 0 < y.1.re := lt_trans (by norm_num [normalRadius]) h1
  have hπ := Real.pi_pos
  unfold jDisk jDiskInv
  simp only [add_sub_cancel_left]
  have hα : argAt (Real.pi / 2) (y.1.re • expI y.2.re) = y.2.re := argAt_polar hr (by linarith [abs_lt.mp h4])
  have hθ : argAt (Real.pi / 2) (y.1.im • expI (y.2.im - epsilon negative * y.2.re + phaseConstant negative)) =
      y.2.im - epsilon negative * y.2.re + phaseConstant negative :=
    argAt_polar h3 (by unfold jTheta at h5; linarith [abs_lt.mp h5])
  rw [hα, hθ, norm_smul, norm_smul, norm_expI, norm_expI, mul_one, mul_one, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg h3.le]
  refine Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl ?_)
  simp only
  ring

theorem jDisk_injOn (negative : Bool) (c : ℂ) {y y' : ℂ × ℂ} (hy : jPolarOK negative y) (hy' : jPolarOK negative y')
    (h : jDisk negative c y = jDisk negative c y') : y = y' := by
  rw [← jDiskInv_jDisk negative c hy, h, jDiskInv_jDisk negative c hy']

theorem contDiff_jDisk (negative : Bool) (c : ℂ) : ContDiff ℝ ∞ (jDisk negative c) := by
  unfold jDisk
  have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.re) := contDiff_re_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.im) := contDiff_im_fst
  have h3 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.re) := contDiff_re_snd
  have h4 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.im) := contDiff_im_snd
  exact (contDiff_const.add (h1.smul (contDiff_expI.comp h3))).prodMk
    (h2.smul (contDiff_expI.comp ((h4.sub (contDiff_const.mul h3)).add contDiff_const)))

/-- The phase-window domain of `jDiskInv`. -/
def jDiskDom (c : ℂ) : Set Ambient :=
  {x | (x.1 - c) * (Circle.exp (-(Real.pi / 2)) : ℂ) ∈ Complex.slitPlane ∧
    x.2 * (Circle.exp (-(Real.pi / 2)) : ℂ) ∈ Complex.slitPlane}

theorem isOpen_jDiskDom (c : ℂ) : IsOpen (jDiskDom c) :=
  (Complex.isOpen_slitPlane.preimage ((continuous_fst.sub continuous_const).mul continuous_const)).inter
    (Complex.isOpen_slitPlane.preimage (continuous_snd.mul continuous_const))

theorem cda_jDiskInv (negative : Bool) (c : ℂ) {x : Ambient} (hx : x ∈ jDiskDom c) :
    ContDiffAt ℝ ∞ (jDiskInv negative c) x := by
  have hne1 : x.1 - c ≠ 0 := fun h => Complex.slitPlane_ne_zero hx.1 (by rw [h, zero_mul])
  have hne2 : x.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hx.2 (by rw [h, zero_mul])
  have hb : ContDiffAt ℝ ∞ (fun x : Ambient => x.1 - c) x := contDiffAt_fst.sub contDiffAt_const
  have hn1 : ContDiffAt ℝ ∞ (fun x : Ambient => ‖x.1 - c‖) x := (contDiffAt_norm ℝ hne1).comp x hb
  have hn2 : ContDiffAt ℝ ∞ (fun x : Ambient => ‖x.2‖) x := (contDiffAt_norm ℝ hne2).comp x contDiffAt_snd
  have ha1 : ContDiffAt ℝ ∞ (fun x : Ambient => argAt (Real.pi / 2) (x.1 - c)) x :=
    ContDiffAt.comp (g := argAt (Real.pi / 2)) (f := fun x : Ambient => x.1 - c) x (cda_argAt _ hx.1) hb
  have ha2 : ContDiffAt ℝ ∞ (fun x : Ambient => argAt (Real.pi / 2) x.2) x :=
    ContDiffAt.comp (g := argAt (Real.pi / 2)) (f := fun x : Ambient => x.2) x (cda_argAt _ hx.2) contDiffAt_snd
  exact (cda_complexMk hn1 hn2).prodMk (cda_complexMk ha1 ((ha2.add (ha1.const_smul (epsilon negative))).sub
    contDiffAt_const))

/-- Admissible points are mapped into the phase-window domain. -/
theorem jDisk_mem_dom (negative : Bool) (c : ℂ) {y : ℂ × ℂ} (hy : jPolarOK negative y) :
    jDisk negative c y ∈ jDiskDom c := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hy
  have hr : 0 < y.1.re := lt_trans (by norm_num [normalRadius]) h1
  have hπ := Real.pi_pos
  have key : ∀ {r a : ℝ}, 0 < r → |a - Real.pi / 2| < Real.pi / 2 →
      (r • expI a) * (Circle.exp (-(Real.pi / 2)) : ℂ) ∈ Complex.slitPlane := by
    intro r a hr ha
    rw [Complex.mem_slitPlane_iff]
    left
    unfold expI
    rw [Complex.real_smul, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Complex.re_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩)
  unfold jDisk jDiskDom
  refine ⟨?_, ?_⟩
  · simp only [add_sub_cancel_left]; exact key hr h4
  · exact key h3 h5

end Poincare4D.ThreeStageSmoothAtlas
