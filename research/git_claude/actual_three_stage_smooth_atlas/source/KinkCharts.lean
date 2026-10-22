import SmoothAtlasTarget

/-!
# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS, CP2: port disk charts of the actual block and the plumbing transition

`kinkPlumbing_holds : kinkPlumbingTarget`.

- **Seam coherence (`diskChart_le`).** On the closed patch disk `dist b (center a) ≤ portRadius`, the disk chart is
  the patch point with realization `patchCoord a (b, w)`. At the port circle this is the original adjunction
  coherence `FiniteKinkPlumbing.port_coherence`. The port point's realization is read from
  `GlobalSelfPlumbing.localPorts`: `(t₁, t₂)` at a left port and `signedSwap (t₁, t₂)` at a right port.
- **Open embedding (`isOpenEmbedding_diskChart`).**
  - Continuity: the chart is continuous on the two closed pieces `portRadius ≤ dist` and `dist ≤ portRadius`.
  - Injectivity: a patch point off both port faces is never an outside point (`cell_ne_lower`, from
    `adjunction_cell_eq_lower_iff`).
  - Openness: through the adjunction quotient map, the image has open preimages in the sum.
    - In the patch of kink `a.1` the preimage is the continuous preimage `diskPoint ⁻¹' O`.
    - In every other patch it is empty. An outside point equal to a patch point of kink `k` lies on a port
      circle of kink `k` (`lower_eq_cell`), and port circles of different labels are `2` apart
      (`label_eq_of_close`).
    - In the outside it is `coords ⁻¹' O`.
- **Transitions.**
  - With the original `outsideChart` and `localChart` the transition is the identity.
  - The two charts of kink `k` meet exactly on `dist b (center (k, false)) < normalRadius`, and there the
    transition is `plumbSwap` (`plumbing_overlap`). The realizations `(b − c_L, w)` and
    `signedSwap (b' − c_R, w')` must agree.
  - Charts of different kinks are disjoint.
  - `plumbSwap` and its inverse are affine, hence `C^∞`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)

variable {n : ℕ}

/-- The realization homeomorphism of the patch of kink `k`. -/
abbrev homeo (sign : Fin n → Bool) (k : Fin n) :=
  KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)

theorem planeTwist_twist (negative : Bool) (z : Plane) :
    KinkyPlumbing.planeTwist negative (KinkyPlumbing.planeTwist negative z) = z :=
  KinkyPlumbing.planeTwist_involutive negative z

theorem portMap_portMap (sign : Fin n → Bool) (a : Label n) (x : Ambient) :
    portMap sign a (portMap sign a x) = x := by
  unfold portMap
  split_ifs
  · change KinkyPlumbing.signedSwap _ (KinkyPlumbing.signedSwap _ x) = x
    simp only [KinkyPlumbing.signedSwap_apply, planeTwist_twist]
  · rfl

theorem norm_portMap_snd (sign : Fin n → Bool) (a : Label n) (x : Ambient) :
    (a.2 = false → (portMap sign a x) = x) ∧
    (a.2 = true → portMap sign a x = (KinkyPlumbing.planeTwist (sign a.1) x.2,
      KinkyPlumbing.planeTwist (sign a.1) x.1)) := by
  unfold portMap
  constructor
  · intro h; simp [h]
  · intro h; simp [h]

theorem patchCoord_mem_le (sign : Fin n → Bool) (a : Label n) {p : Ambient} (hw : ‖p.2‖ ≤ normalRadius)
    (hb : dist p.1 (center a) ≤ portRadius) :
    patchCoord sign a p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  rw [dist_eq_norm] at hb
  unfold patchCoord portMap
  cases a.2
  · exact Or.inl ⟨hb, hw⟩
  · refine Or.inr ⟨?_, ?_⟩
    · change ‖KinkyPlumbing.planeTwist (sign a.1) p.2‖ ≤ normalRadius
      rw [norm_planeTwist]; exact hw
    · change ‖KinkyPlumbing.planeTwist (sign a.1) (p.1 - center a)‖ ≤ portRadius
      rw [norm_planeTwist]; exact hb

theorem diskChart_out (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (h : portRadius ≤ dist (p : Ambient).1 (center a)) :
    diskChart sign a p = FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p : Ambient).1, outside_mem h p.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.le⟩) :=
  dite_eq_left h

theorem diskChart_in (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (h : dist (p : Ambient).1 (center a) < portRadius) :
    diskChart sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem sign a p.2.2 h⟩) :=
  dite_eq_right (not_le.mpr h)

/-- The realization of a port point. -/
theorem realization_localPorts (negative : Bool) (b : Bool) (t : GlobalSelfPlumbing.Torus) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
        (GlobalSelfPlumbing.localPorts negative (b, t)) =
      if b then KinkyPlumbing.signedSwap negative ((t.1 : Plane), (t.2 : Plane)) else ((t.1 : Plane), (t.2 : Plane)) := by
  cases b
  · rfl
  · rfl

/-- On the whole closed patch disk, the disk chart is the patch point. At the port circle this is the port
coherence of the original adjunction. -/
theorem diskChart_le (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (h : dist (p : Ambient).1 (center a) ≤ portRadius) :
    diskChart sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.le h⟩) := by
  rcases h.lt_or_eq with h | h
  · rw [diskChart_in sign a p h]
  rw [diskChart_out sign a p h.ge]
  let t : GlobalSelfPlumbing.Torus :=
    (⟨(p : Ambient).1 - center a, mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact h)⟩,
      ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.le⟩)
  have ho : ((⟨(p : Ambient).1, outside_mem h.ge p.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.le⟩) :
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

theorem realization_symm (sign : Fin n → Bool) (k : Fin n)
    (y : KinkyPlumbing.closedCrossSet normalRadius portRadius) :
    KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) ((homeo sign k).symm y) =
      (y : Ambient) :=
  congrArg Subtype.val ((homeo sign k).apply_symm_apply y)

/-- A patch point off both port faces is never an outside point. -/
theorem cell_ne_lower (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (h1 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1‖ < portRadius)
    (h2 : ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2‖ < portRadius)
    (o : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.localInclusion sign k q ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  intro he
  obtain ⟨⟨⟨k', b⟩, t⟩, hl, -⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k, q⟩ o).mp he
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.mp hl
  have hq := eq_of_heq hq
  subst hq
  rw [realization_localPorts] at h1 h2
  have ht := mem_sphere_zero_iff_norm.mp t.1.2
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h1
    linarith
  · simp only [ite_true, KinkyPlumbing.signedSwap_apply] at h2
    rw [norm_planeTwist] at h2
    linarith

theorem patchCoord_norms (sign : Fin n → Bool) (a : Label n) {p : Ambient} (hw : ‖p.2‖ < normalRadius)
    (hb : dist p.1 (center a) < portRadius) :
    ‖(patchCoord sign a p).1‖ < portRadius ∧ ‖(patchCoord sign a p).2‖ < portRadius := by
  have hnp : normalRadius < portRadius := by norm_num
  rw [dist_eq_norm] at hb
  unfold patchCoord portMap
  split_ifs
  · change ‖KinkyPlumbing.planeTwist _ p.2‖ < _ ∧ ‖KinkyPlumbing.planeTwist _ (p.1 - center a)‖ < _
    rw [norm_planeTwist, norm_planeTwist]
    exact ⟨hw.trans hnp, hb⟩
  · exact ⟨hb, hw.trans hnp⟩

/-- An in-branch value of a disk chart is never an outside point. -/
theorem diskChart_in_ne_lower (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (h : dist (p : Ambient).1 (center a) < portRadius) (o : FiniteKinkPorts.Outside n) :
    diskChart sign a p ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [diskChart_in sign a p h]
  have hn := patchCoord_norms sign a p.2.2 h
  apply cell_ne_lower
  · rw [realization_symm]; exact hn.1
  · rw [realization_symm]; exact hn.2

theorem outsideCoords_eq {x y : FiniteKinkPorts.Outside n} (h : x = y) :
    ((x.1 : Plane), (x.2 : Plane)) = ((y.1 : Plane), (y.2 : Plane)) := by rw [h]

theorem diskChart_injective (sign : Fin n → Bool) (a : Label n) : Injective (diskChart sign a) := by
  intro p q hpq
  by_cases hp : portRadius ≤ dist (p : Ambient).1 (center a) <;>
    by_cases hq : portRadius ≤ dist (q : Ambient).1 (center a)
  · rw [diskChart_out sign a p hp, diskChart_out sign a q hq] at hpq
    exact Subtype.ext (outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hpq))
  · rw [diskChart_out sign a p hp] at hpq
    exact absurd hpq.symm (diskChart_in_ne_lower sign a q (not_le.mp hq) _)
  · rw [diskChart_out sign a q hq] at hpq
    exact absurd hpq (diskChart_in_ne_lower sign a p (not_le.mp hp) _)
  · rw [diskChart_in sign a p (not_le.mp hp), diskChart_in sign a q (not_le.mp hq)] at hpq
    have h1 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective hpq
    have h2 := congrArg (fun y : KinkyPlumbing.closedCrossSet normalRadius portRadius => portMap sign a (y : Ambient)) ((homeo sign a.1).symm.injective h1)
    simp only [patchCoord, portMap_portMap] at h2
    apply Subtype.ext
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h2
    exact Prod.ext (sub_left_inj.mp e1) e2

theorem isOpen_diskSource (a : Label n) : IsOpen (diskSource a) :=
  (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem continuous_patchCoord (sign : Fin n → Bool) (a : Label n) : Continuous (patchCoord sign a) := by
  unfold patchCoord
  exact (portMap sign a).continuous.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)

theorem continuous_diskChart (sign : Fin n → Bool) (a : Label n) : Continuous (diskChart sign a) := by
  let s₁ : Set (diskSource a) := {p | portRadius ≤ dist (p : Ambient).1 (center a)}
  let s₂ : Set (diskSource a) := {p | dist (p : Ambient).1 (center a) ≤ portRadius}
  have hd : Continuous fun p : diskSource a => dist (p : Ambient).1 (center a) :=
    (continuous_fst.comp continuous_subtype_val).dist continuous_const
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const hd
  have hs₂ : IsClosed s₂ := isClosed_le hd continuous_const
  have h₁ : ContinuousOn (diskChart sign a) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (diskChart sign a) = fun p : s₁ => FiniteKinkPlumbing.outsideInclusion sign
        (⟨(p.1 : Ambient).1, outside_mem p.2 p.1.2.1⟩,
          ⟨(p.1 : Ambient).2, mem_closedBall_zero_iff.mpr p.1.2.2.le⟩) := by
      funext p
      exact diskChart_out sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have h₂ : ContinuousOn (diskChart sign a) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (diskChart sign a) = fun p : s₂ => FiniteKinkPlumbing.localInclusion sign a.1
        ((homeo sign a.1).symm ⟨patchCoord sign a (p.1 : Ambient),
          patchCoord_mem_le sign a p.1.2.2.le p.2⟩) := by
      funext p
      exact diskChart_le sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
      ((homeo sign a.1).symm.continuous.comp
        (((continuous_patchCoord sign a).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hu : s₁ ∪ s₂ = univ :=
    eq_univ_of_forall fun p => (le_total portRadius (dist (p : Ambient).1 (center a)) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂

/-- An outside point equal to a patch point of kink `k` lies on a port circle of kink `k`. -/
theorem lower_eq_cell (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (o : FiniteKinkPorts.Outside n)
    (h : FiniteKinkPlumbing.outsideInclusion sign o = FiniteKinkPlumbing.localInclusion sign k q) :
    ∃ b : Bool, dist (o.1 : Plane) (center (k, b)) = portRadius := by
  obtain ⟨⟨⟨k', b⟩, t⟩, hl, ho⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k, q⟩ o).mp h.symm
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hl
  refine ⟨b, ?_⟩
  rw [← ho]
  change dist (center (k', b) + (t.1 : Plane)) (center (k', b)) = portRadius
  rw [dist_eq_norm, add_sub_cancel_left]
  exact mem_sphere_zero_iff_norm.mp t.1.2

theorem label_eq_of_close {a a' : Label n} {x : Plane} (h1 : dist x (center a) < 1 / 2)
    (h2 : dist x (center a') = portRadius) : a = a' := by
  by_contra hne
  have hs := FiniteKinkPorts.center_separation a a' hne
  have ht := dist_triangle (center a) x (center a')
  rw [dist_comm (center a) x] at ht
  norm_num [portRadius] at h2
  linarith

theorem cross_bound {r : Ambient} (hr : r ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius) :
    ‖r.1‖ ≤ portRadius ∧ ‖r.2‖ ≤ portRadius := by
  have hnp : normalRadius ≤ portRadius := by norm_num
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.trans hnp⟩
  · exact ⟨h1.trans hnp, h2⟩

/-- The disk-chart coordinates of a patch point. -/
def diskPoint (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1)) : Ambient :=
  portMap sign a (homeo sign a.1 q : Ambient) + (center a, 0)

theorem continuous_diskPoint (sign : Fin n → Bool) (a : Label n) : Continuous (diskPoint sign a) :=
  ((portMap sign a).continuous.comp (continuous_subtype_val.comp (homeo sign a.1).continuous)).add
    continuous_const

theorem diskPoint_dist (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1)) :
    dist (diskPoint sign a q).1 (center a) ≤ portRadius := by
  have hb := cross_bound (homeo sign a.1 q).2
  rw [dist_eq_norm]
  unfold diskPoint portMap
  split_ifs
  · change ‖KinkyPlumbing.planeTwist _ (homeo sign a.1 q : Ambient).2 + center a - center a‖ ≤ _
    rw [add_sub_cancel_right, norm_planeTwist]; exact hb.2
  · change ‖(homeo sign a.1 q : Ambient).1 + center a - center a‖ ≤ _
    rw [add_sub_cancel_right]; exact hb.1

theorem patchCoord_diskPoint (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1)) :
    patchCoord sign a (diskPoint sign a q) = (homeo sign a.1 q : Ambient) := by
  unfold patchCoord diskPoint
  have : ((portMap sign a (homeo sign a.1 q : Ambient) + (center a, 0)).1 - center a,
      (portMap sign a (homeo sign a.1 q : Ambient) + (center a, 0)).2) =
      portMap sign a (homeo sign a.1 q : Ambient) := by
    ext <;> simp
  rw [this, portMap_portMap]

theorem diskPoint_patchCoord (sign : Fin n → Bool) (a : Label n) (p : Ambient) :
    portMap sign a (patchCoord sign a p) + (center a, 0) = p := by
  unfold patchCoord
  rw [portMap_portMap]
  ext <;> simp

theorem isOpenMap_diskChart (sign : Fin n → Bool) (a : Label n) : IsOpenMap (diskChart sign a) := by
  intro S hS
  obtain ⟨S', hS', rfl⟩ := isOpen_induced_iff.mp hS
  have hO : IsOpen (S' ∩ diskSource a) := hS'.inter (isOpen_diskSource a)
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
            (diskChart sign a '' (Subtype.val ⁻¹' S')))) = diskPoint sign a ⁻¹' (S' ∩ diskSource a) := by
        ext q
        simp only [mem_preimage, mem_image]
        constructor
        · rintro ⟨p, hp, he⟩
          change diskChart sign a p = FiniteKinkPlumbing.localInclusion sign a.1 q at he
          by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
          · rw [diskChart_le sign a p hd] at he
            have hq := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective he
            subst hq
            have : diskPoint sign a ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.le hd⟩) =
                (p : Ambient) := by
              unfold diskPoint
              rw [Homeomorph.apply_symm_apply]
              exact diskPoint_patchCoord sign a p
            rw [this]
            exact ⟨hp, p.2⟩
          · rw [diskChart_out sign a p (le_of_lt (not_le.mp hd))] at he
            obtain ⟨b, hb⟩ := lower_eq_cell sign a.1 q _ he
            have hl := label_eq_of_close p.2.1 hb
            rw [← hl] at hb
            exact absurd hb.le hd
        · rintro ⟨hq, hqs⟩
          refine ⟨⟨diskPoint sign a q, hqs⟩, hq, ?_⟩
          change diskChart sign a ⟨diskPoint sign a q, hqs⟩ = FiniteKinkPlumbing.localInclusion sign a.1 q
          rw [diskChart_le sign a _ (diskPoint_dist sign a q)]
          congr 1
          apply (homeo sign a.1).injective
          rw [Homeomorph.apply_symm_apply]
          exact Subtype.ext (patchCoord_diskPoint sign a q)
      rw [he]
      exact hO.preimage (continuous_diskPoint sign a)
    · have he : (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (⟨k, q⟩ : FiniteKinkPlumbing.LocalPatches sign)) ⁻¹'
          (Sum.inl ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
            (diskChart sign a '' (Subtype.val ⁻¹' S')))) = ∅ := by
        ext q
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p _ he
        change diskChart sign a p = FiniteKinkPlumbing.localInclusion sign k q at he
        by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
        · rw [diskChart_le sign a p hd] at he
          have := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
          exact hk (congrArg Sigma.fst this).symm
        · rw [diskChart_out sign a p (le_of_lt (not_le.mp hd))] at he
          obtain ⟨b, hb⟩ := lower_eq_cell sign k q _ he
          have hl := label_eq_of_close p.2.1 hb
          exact hk (congrArg Prod.fst hl).symm
      rw [he]
      exact isOpen_empty
  · have he : Sum.inr ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
        (diskChart sign a '' (Subtype.val ⁻¹' S'))) =
        (fun o : FiniteKinkPorts.Outside n => ((o.1 : Plane), (o.2 : Plane))) ⁻¹' (S' ∩ diskSource a) := by
      ext o
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hp, he⟩
        change diskChart sign a p = FiniteKinkPlumbing.outsideInclusion sign o at he
        by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
        · rw [diskChart_out sign a p hd] at he
          have := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he)
          rw [← this]
          exact ⟨hp, p.2⟩
        · exact absurd he (diskChart_in_ne_lower sign a p (not_le.mp hd) o)
      · rintro ⟨ho, hos⟩
        refine ⟨⟨_, hos⟩, ho, ?_⟩
        have hd : portRadius ≤ dist (o.1 : Plane) (center a) := by
          have := o.1.2.2
          rw [mem_iUnion, not_exists] at this
          exact not_lt.mp (this a)
        change diskChart sign a ⟨_, hos⟩ = FiniteKinkPlumbing.outsideInclusion sign o
        rw [diskChart_out sign a _ hd]
    rw [he]
    exact hO.preimage ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

theorem isOpenEmbedding_diskChart (sign : Fin n → Bool) (a : Label n) : IsOpenEmbedding (diskChart sign a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_diskChart sign a)
    (diskChart_injective sign a) (isOpenMap_diskChart sign a)

theorem diskChart_outsideChart (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (hp : (p : Ambient) ∈ FiniteNormalGerms.outsideSource n) :
    diskChart sign a p = FiniteNormalGerms.outsideChart sign ⟨p, hp⟩ := by
  rw [diskChart_out sign a p (hp.1.2 a).le]
  rfl

theorem diskChart_eq_outsideChart (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (q : FiniteNormalGerms.outsideSource n) (h : diskChart sign a p = FiniteNormalGerms.outsideChart sign q) :
    (p : Ambient) = q := by
  change diskChart sign a p = FiniteKinkPlumbing.outsideInclusion sign (FiniteNormalGerms.outsideLift q) at h
  by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
  · rw [diskChart_out sign a p hd] at h
    exact outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h)
  · exact absurd h (diskChart_in_ne_lower sign a p (not_le.mp hd) _)

theorem diskChart_localChart (sign : Fin n → Bool) (a : Label n) (p : diskSource a)
    (hp : patchCoord sign a p ∈ GlobalPlumbingInteriorCharts.localSource)
    (hd : dist (p : Ambient).1 (center a) < portRadius) :
    diskChart sign a p = FiniteNormalGerms.localChart sign a.1 ⟨_, hp⟩ := by
  rw [diskChart_in sign a p hd]
  rfl

theorem patchCoord_false (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    patchCoord sign (k, false) p = (p.1 - center (k, false), p.2) := by
  simp [patchCoord, portMap]

theorem patchCoord_true (sign : Fin n → Bool) (k : Fin n) (p : Ambient) :
    patchCoord sign (k, true) p = (KinkyPlumbing.planeTwist (sign k) p.2,
      KinkyPlumbing.planeTwist (sign k) (p.1 - center (k, true))) := by
  simp [patchCoord, portMap]

theorem center_far (k : Fin n) : 2 ≤ dist (center (k, false)) (center (k, true)) :=
  FiniteKinkPorts.center_separation (k, false) (k, true) (by simp)

theorem plumbing_overlap (sign : Fin n → Bool) (k : Fin n) (p : diskSource (k, false))
    (q : diskSource (k, true)) :
    diskChart sign (k, false) p = diskChart sign (k, true) q ↔
      dist (p : Ambient).1 (center (k, false)) < normalRadius ∧ (q : Ambient) = plumbSwap sign k p := by
  have hnp : normalRadius < portRadius := by norm_num
  constructor
  · intro h
    by_cases hp : portRadius ≤ dist (p : Ambient).1 (center (k, false))
    · by_cases hq : portRadius ≤ dist (q : Ambient).1 (center (k, true))
      · rw [diskChart_out sign _ p hp, diskChart_out sign _ q hq] at h
        have e := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h)
        have e1 : (p : Ambient).1 = (q : Ambient).1 := (Prod.ext_iff.mp e).1
        have h1 := p.2.1
        have h2 := q.2.1
        rw [← e1] at h2
        have ht := dist_triangle (center (k, false)) (p : Ambient).1 (center (k, true))
        rw [dist_comm (center (k, false)) (p : Ambient).1] at ht
        have := center_far k
        linarith
      · rw [diskChart_out sign _ p hp] at h
        exact absurd h.symm (diskChart_in_ne_lower sign _ q (not_le.mp hq) _)
    · by_cases hq : portRadius ≤ dist (q : Ambient).1 (center (k, true))
      · rw [diskChart_out sign _ q hq] at h
        exact absurd h (diskChart_in_ne_lower sign _ p (not_le.mp hp) _)
      · rw [diskChart_in sign _ p (not_le.mp hp), diskChart_in sign _ q (not_le.mp hq)] at h
        have h1 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective h
        have h2 := congrArg Subtype.val ((homeo sign k).symm.injective h1)
        simp only [patchCoord_false, patchCoord_true, Prod.mk.injEq] at h2
        obtain ⟨e1, e2⟩ := h2
        refine ⟨?_, ?_⟩
        · rw [dist_eq_norm]
          change ‖(p : Ambient).1 - center (k, false)‖ < normalRadius
          rw [e1, norm_planeTwist]
          exact q.2.2
        · apply Prod.ext
          · change (q : Ambient).1 = center (k, true) + KinkyPlumbing.planeTwist (sign k) (p : Ambient).2
            rw [e2, planeTwist_twist]
            abel
          · change (q : Ambient).2 = KinkyPlumbing.planeTwist (sign k) ((p : Ambient).1 - center (k, false))
            rw [e1, planeTwist_twist]
  · rintro ⟨hd, hq⟩
    rw [diskChart_in sign _ p (hd.trans hnp)]
    have hqd : dist (q : Ambient).1 (center (k, true)) < portRadius := by
      rw [hq, dist_eq_norm]
      change ‖center (k, true) + KinkyPlumbing.planeTwist (sign k) (p : Ambient).2 - center (k, true)‖ < _
      rw [add_sub_cancel_left, norm_planeTwist]
      exact p.2.2.trans hnp
    rw [diskChart_in sign _ q hqd]
    congr 2
    apply Subtype.ext
    change patchCoord sign (k, false) p = patchCoord sign (k, true) q
    rw [patchCoord_false, patchCoord_true, hq]
    unfold plumbSwap
    simp only [add_sub_cancel_left, planeTwist_twist]

theorem plumbSwap_mem (sign : Fin n → Bool) (k : Fin n) (p : Ambient) (hp : p ∈ diskSource (k, false))
    (hd : dist p.1 (center (k, false)) < normalRadius) : plumbSwap sign k p ∈ diskSource (k, true) := by
  refine ⟨?_, ?_⟩
  · change dist (center (k, true) + KinkyPlumbing.planeTwist (sign k) p.2) (center (k, true)) < 1 / 2
    rw [dist_eq_norm, add_sub_cancel_left, norm_planeTwist]
    have := hp.2
    norm_num [normalRadius] at this ⊢
    linarith
  · change ‖KinkyPlumbing.planeTwist (sign k) (p.1 - center (k, false))‖ < normalRadius
    rw [norm_planeTwist, ← dist_eq_norm]
    exact hd

theorem diskChart_disjoint (sign : Fin n → Bool) (a b : Label n) (hab : a.1 ≠ b.1) :
    Disjoint (range (diskChart sign a)) (range (diskChart sign b)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases hp : dist (p : Ambient).1 (center a) ≤ portRadius
  · by_cases hq' : dist (q : Ambient).1 (center b) ≤ portRadius
    · rw [diskChart_le sign a p hp, diskChart_le sign b q hq'] at hq
      exact hab (congrArg Sigma.fst ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective hq)).symm
    · rw [diskChart_out sign b q (not_le.mp hq').le, diskChart_le sign a p hp] at hq
      obtain ⟨c, hc⟩ := lower_eq_cell sign a.1 _ _ hq
      have hc' : dist (q : Ambient).1 (center (a.1, c)) = portRadius := hc
      exact hab (congrArg Prod.fst (label_eq_of_close q.2.1 hc')).symm
  · by_cases hq' : dist (q : Ambient).1 (center b) ≤ portRadius
    · rw [diskChart_out sign a p (not_le.mp hp).le, diskChart_le sign b q hq'] at hq
      obtain ⟨c, hc⟩ := lower_eq_cell sign b.1 _ _ hq.symm
      have hc' : dist (p : Ambient).1 (center (b.1, c)) = portRadius := hc
      have hl := label_eq_of_close p.2.1 hc'
      exact hab (by rw [hl])
    · rw [diskChart_out sign a p (not_le.mp hp).le, diskChart_out sign b q (not_le.mp hq').le] at hq
      have e := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hq)
      have e1 : (q : Ambient).1 = (p : Ambient).1 := (Prod.ext_iff.mp e).1
      have hne : a ≠ b := fun h => hab (congrArg Prod.fst h)
      have hs := FiniteKinkPorts.center_separation a b hne
      have h1 := p.2.1
      have h2 := q.2.1
      rw [e1] at h2
      have ht := dist_triangle (center a) (p : Ambient).1 (center b)
      rw [dist_comm (center a) (p : Ambient).1] at ht
      linarith

theorem contDiff_plumbSwap (sign : Fin n → Bool) (k : Fin n) : ContDiff ℝ ∞ (plumbSwap sign k) := by
  unfold plumbSwap
  exact (contDiff_const.add ((KinkyPlumbing.planeTwist (sign k)).contDiff.comp contDiff_snd)).prodMk
    ((KinkyPlumbing.planeTwist (sign k)).contDiff.comp (contDiff_fst.sub contDiff_const))

theorem contDiff_plumbSwapInv (sign : Fin n → Bool) (k : Fin n) : ContDiff ℝ ∞ (plumbSwapInv sign k) := by
  unfold plumbSwapInv
  exact (contDiff_const.add ((KinkyPlumbing.planeTwist (sign k)).contDiff.comp contDiff_snd)).prodMk
    ((KinkyPlumbing.planeTwist (sign k)).contDiff.comp (contDiff_fst.sub contDiff_const))

theorem plumbSwap_leftInverse (sign : Fin n → Bool) (k : Fin n) :
    LeftInverse (plumbSwapInv sign k) (plumbSwap sign k) := by
  intro p
  unfold plumbSwap plumbSwapInv
  ext <;> simp

theorem plumbSwap_rightInverse (sign : Fin n → Bool) (k : Fin n) :
    Function.RightInverse (plumbSwapInv sign k) (plumbSwap sign k) := by
  intro p
  unfold plumbSwap plumbSwapInv
  ext <;> simp

/-- **CP2, proved at its exact frozen type.** -/
theorem kinkPlumbing_holds : kinkPlumbingTarget := fun _ sign =>
  ⟨isOpenEmbedding_diskChart sign, diskChart_outsideChart sign, diskChart_eq_outsideChart sign,
    fun a p hp hd => diskChart_localChart sign a p hp hd, plumbing_overlap sign, plumbSwap_mem sign,
    diskChart_disjoint sign,
    fun k => ⟨contDiff_plumbSwap sign k, contDiff_plumbSwapInv sign k, plumbSwap_leftInverse sign k,
      plumbSwap_rightInverse sign k⟩⟩

end Poincare4D.ThreeStageSmoothAtlas

