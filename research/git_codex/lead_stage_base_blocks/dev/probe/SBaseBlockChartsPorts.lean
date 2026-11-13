import SBaseBlockChartsRim

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient Plane normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open DifferentialGeometry.Topology
open ThreeStageSmoothAtlas
variable {n : ℕ}

def closedPortSource (a : Label n) : Set Ambient :=
  {p | dist p.1 (center a)<1/2 ∧ ‖p.2‖≤normalRadius ∧ normalRadius<dist p.1 (center a)}

def portDiskMap (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a) : Block sign :=
  if hd : portRadius≤dist (p:Ambient).1 (center a) then
    FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p:Ambient).1,outside_mem hd p.property.1⟩,⟨(p:Ambient).2,mem_closedBall_zero_iff.mpr p.property.2.1⟩)
  else FiniteKinkPlumbing.localInclusion sign a.1
    ((homeo sign a.1).symm ⟨patchCoord sign a p,
      patchCoord_mem_le sign a p.property.2.1 (not_le.mp hd).le⟩)

theorem portDiskMap_out (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : portRadius≤dist (p:Ambient).1 (center a)) :
    portDiskMap sign a p = FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p:Ambient).1,outside_mem h p.property.1⟩,⟨(p:Ambient).2,mem_closedBall_zero_iff.mpr p.property.2.1⟩) := dite_eq_left h

theorem portDiskMap_in (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : dist (p:Ambient).1 (center a)<portRadius) :
    portDiskMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p,patchCoord_mem_le sign a p.property.2.1 h.le⟩) :=
  dite_eq_right (not_le.mpr h)

theorem portDiskMap_le (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : dist (p : Ambient).1 (center a) ≤ portRadius) :
    portDiskMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.1 h⟩) := by
  rcases h.lt_or_eq with h | h
  · rw [portDiskMap_in sign a p h]
  rw [portDiskMap_out sign a p h.ge]
  let t : GlobalSelfPlumbing.Torus :=
    (⟨(p : Ambient).1 - center a, mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact h)⟩,
      ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.1⟩)
  have ho : ((⟨(p : Ambient).1, outside_mem h.ge p.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2.1⟩) :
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

theorem closed_patchCoord_norms (sign : Fin n → Bool) (a : Label n) {p : Ambient}
    (hw : ‖p.2‖≤normalRadius) (hb : dist p.1 (center a)<portRadius) :
    ‖(patchCoord sign a p).1‖<portRadius ∧ ‖(patchCoord sign a p).2‖<portRadius := by
  have hnp : normalRadius<portRadius := by norm_num
  rw [dist_eq_norm] at hb
  unfold patchCoord portMap
  split_ifs
  · change ‖KinkyPlumbing.planeTwist _ p.2‖<_ ∧ ‖KinkyPlumbing.planeTwist _ (p.1-center a)‖<_
    rw [norm_planeTwist,norm_planeTwist]
    exact ⟨hw.trans_lt hnp,hb⟩
  · exact ⟨hb,hw.trans_lt hnp⟩

theorem portDiskMap_in_ne_lower (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a)
    (h : dist (p : Ambient).1 (center a) < portRadius) (o : FiniteKinkPorts.Outside n) :
    portDiskMap sign a p ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [portDiskMap_in sign a p h]
  have hn := closed_patchCoord_norms sign a p.2.2.1 h
  apply cell_ne_lower
  · rw [realization_symm]; exact hn.1
  · rw [realization_symm]; exact hn.2

theorem portDiskMap_injective (sign : Fin n → Bool) (a : Label n) : Injective (portDiskMap sign a) := by
  intro p q hpq
  by_cases hp : portRadius ≤ dist (p : Ambient).1 (center a) <;>
    by_cases hq : portRadius ≤ dist (q : Ambient).1 (center a)
  · rw [portDiskMap_out sign a p hp, portDiskMap_out sign a q hq] at hpq
    exact Subtype.ext (outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hpq))
  · rw [portDiskMap_out sign a p hp] at hpq
    exact absurd hpq.symm (portDiskMap_in_ne_lower sign a q (not_le.mp hq) _)
  · rw [portDiskMap_out sign a q hq] at hpq
    exact absurd hpq (portDiskMap_in_ne_lower sign a p (not_le.mp hp) _)
  · rw [portDiskMap_in sign a p (not_le.mp hp), portDiskMap_in sign a q (not_le.mp hq)] at hpq
    have h1 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective hpq
    have h2 := congrArg (fun y : KinkyPlumbing.closedCrossSet normalRadius portRadius => portMap sign a (y : Ambient)) ((homeo sign a.1).symm.injective h1)
    simp only [patchCoord, portMap_portMap] at h2
    apply Subtype.ext
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h2
    exact Prod.ext (sub_left_inj.mp e1) e2

theorem continuous_portDiskMap (sign : Fin n → Bool) (a : Label n) : Continuous (portDiskMap sign a) := by
  let s₁ : Set (closedPortSource a) := {p | portRadius ≤ dist (p : Ambient).1 (center a)}
  let s₂ : Set (closedPortSource a) := {p | dist (p : Ambient).1 (center a) ≤ portRadius}
  have hd : Continuous fun p : closedPortSource a => dist (p : Ambient).1 (center a) :=
    (continuous_fst.comp continuous_subtype_val).dist continuous_const
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const hd
  have hs₂ : IsClosed s₂ := isClosed_le hd continuous_const
  have h₁ : ContinuousOn (portDiskMap sign a) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (portDiskMap sign a) = fun p : s₁ => FiniteKinkPlumbing.outsideInclusion sign
        (⟨(p.1 : Ambient).1, outside_mem p.2 p.1.2.1⟩,
          ⟨(p.1 : Ambient).2, mem_closedBall_zero_iff.mpr p.1.2.2.1⟩) := by
      funext p
      exact portDiskMap_out sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have h₂ : ContinuousOn (portDiskMap sign a) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (portDiskMap sign a) = fun p : s₂ => FiniteKinkPlumbing.localInclusion sign a.1
        ((homeo sign a.1).symm ⟨patchCoord sign a (p.1 : Ambient),
          patchCoord_mem_le sign a p.1.2.2.1 p.2⟩) := by
      funext p
      exact portDiskMap_le sign a p.1 p.2
    rw [this]
    exact (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).continuous.comp
      ((homeo sign a.1).symm.continuous.comp
        (((continuous_patchCoord sign a).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  have hu : s₁ ∪ s₂ = univ :=
    eq_univ_of_forall fun p => (le_total portRadius (dist (p : Ambient).1 (center a)) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂



theorem closedPort_local_normal (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1))
    (h : normalRadius<dist (diskPoint sign a q).1 (center a)) : ‖(diskPoint sign a q).2‖≤normalRadius := by
  have hc : patchCoord sign a (diskPoint sign a q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
    rw [patchCoord_diskPoint]
    exact (homeo sign a.1 q).property
  rw [dist_eq_norm] at h
  unfold patchCoord portMap at hc
  split_ifs at hc
  · change (‖KinkyPlumbing.planeTwist _ (diskPoint sign a q).2‖≤portRadius ∧
      ‖KinkyPlumbing.planeTwist _ ((diskPoint sign a q).1-center a)‖≤normalRadius) ∨
      (‖KinkyPlumbing.planeTwist _ (diskPoint sign a q).2‖≤normalRadius ∧
      ‖KinkyPlumbing.planeTwist _ ((diskPoint sign a q).1-center a)‖≤portRadius) at hc
    simp only [norm_planeTwist] at hc
    rcases hc with hc|hc
    · exact False.elim (not_le_of_gt h hc.2)
    · exact hc.1
  · change (‖(diskPoint sign a q).1-center a‖≤portRadius ∧ ‖(diskPoint sign a q).2‖≤normalRadius) ∨
      (‖(diskPoint sign a q).1-center a‖≤normalRadius ∧ ‖(diskPoint sign a q).2‖≤portRadius) at hc
    rcases hc with hc|hc
    · exact hc.2
    · exact False.elim (not_le_of_gt h hc.1)

theorem closedPort_local_preimage_open (sign : Fin n → Bool) (a : Label n) (U : Set Ambient) (hU : IsOpen U) :
    IsOpen (diskPoint sign a ⁻¹' (U ∩ closedPortSource a)) := by
  have hd : Continuous (fun q : GlobalSelfPlumbing.LocalPatch (sign a.1) => dist (diskPoint sign a q).1 (center a)) :=
    (continuous_fst.comp (continuous_diskPoint sign a)).dist continuous_const
  have he : diskPoint sign a ⁻¹' (U ∩ closedPortSource a) =
      diskPoint sign a ⁻¹' U ∩ {q | dist (diskPoint sign a q).1 (center a)<1/2 ∧ normalRadius<dist (diskPoint sign a q).1 (center a)} := by
    ext q
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,h2.1,h2.2.2⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h2,closedPort_local_normal sign a q h3,h3⟩
  rw [he]
  exact (hU.preimage (continuous_diskPoint sign a)).inter
    ((isOpen_lt hd continuous_const).inter (isOpen_lt continuous_const hd))

theorem closedPort_outside_preimage_open (a : Label n) (U : Set Ambient) (hU : IsOpen U) :
    IsOpen ((fun o : FiniteKinkPorts.Outside n => ((o.1:ℂ),(o.2:ℂ))) ⁻¹' (U ∩ closedPortSource a)) := by
  have hd : Continuous (fun o : FiniteKinkPorts.Outside n => dist (o.1:ℂ) (center a)) :=
    (continuous_subtype_val.comp continuous_fst).dist continuous_const
  have he : (fun o : FiniteKinkPorts.Outside n => ((o.1:ℂ),(o.2:ℂ))) ⁻¹' (U ∩ closedPortSource a) =
      outsideCoords ⁻¹' U ∩ {o | dist (o.1:ℂ) (center a)<1/2 ∧ normalRadius<dist (o.1:ℂ) (center a)} := by
    ext o
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,h2.1,h2.2.2⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h2,mem_closedBall_zero_iff.mp o.2.property,h3⟩
  rw [he]
  exact (hU.preimage continuous_outsideCoords).inter ((isOpen_lt hd continuous_const).inter (isOpen_lt continuous_const hd))

theorem isOpenMap_portDiskMap (sign : Fin n → Bool) (a : Label n) : IsOpenMap (portDiskMap sign a) := by
  intro S hS
  obtain ⟨S', hS', rfl⟩ := isOpen_induced_iff.mp hS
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
            (portDiskMap sign a '' (Subtype.val ⁻¹' S')))) = diskPoint sign a ⁻¹' (S' ∩ closedPortSource a) := by
        ext q
        simp only [mem_preimage, mem_image]
        constructor
        · rintro ⟨p, hp, he⟩
          change portDiskMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1 q at he
          by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
          · rw [portDiskMap_le sign a p hd] at he
            have hq := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective he
            subst hq
            have : diskPoint sign a ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2.1 hd⟩) =
                (p : Ambient) := by
              unfold diskPoint
              rw [Homeomorph.apply_symm_apply]
              exact diskPoint_patchCoord sign a p
            rw [this]
            exact ⟨hp, p.2⟩
          · rw [portDiskMap_out sign a p (le_of_lt (not_le.mp hd))] at he
            obtain ⟨b, hb⟩ := lower_eq_cell sign a.1 q _ he
            have hl := label_eq_of_close p.2.1 hb
            rw [← hl] at hb
            exact absurd hb.le hd
        · rintro ⟨hq, hqs⟩
          refine ⟨⟨diskPoint sign a q, hqs⟩, hq, ?_⟩
          change portDiskMap sign a ⟨diskPoint sign a q, hqs⟩ = FiniteKinkPlumbing.localInclusion sign a.1 q
          rw [portDiskMap_le sign a _ (diskPoint_dist sign a q)]
          congr 1
          apply (homeo sign a.1).injective
          rw [Homeomorph.apply_symm_apply]
          exact Subtype.ext (patchCoord_diskPoint sign a q)
      rw [he]
      exact closedPort_local_preimage_open sign a S' hS'
    · have he : (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (⟨k, q⟩ : FiniteKinkPlumbing.LocalPatches sign)) ⁻¹'
          (Sum.inl ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
            (portDiskMap sign a '' (Subtype.val ⁻¹' S')))) = ∅ := by
        ext q
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p _ he
        change portDiskMap sign a p = FiniteKinkPlumbing.localInclusion sign k q at he
        by_cases hd : dist (p : Ambient).1 (center a) ≤ portRadius
        · rw [portDiskMap_le sign a p hd] at he
          have := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
          exact hk (congrArg Sigma.fst this).symm
        · rw [portDiskMap_out sign a p (le_of_lt (not_le.mp hd))] at he
          obtain ⟨b, hb⟩ := lower_eq_cell sign k q _ he
          have hl := label_eq_of_close p.2.1 hb
          exact hk (congrArg Prod.fst hl).symm
      rw [he]
      exact isOpen_empty
  · have he : Sum.inr ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
        (portDiskMap sign a '' (Subtype.val ⁻¹' S'))) =
        (fun o : FiniteKinkPorts.Outside n => ((o.1 : Plane), (o.2 : Plane))) ⁻¹' (S' ∩ closedPortSource a) := by
      ext o
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hp, he⟩
        change portDiskMap sign a p = FiniteKinkPlumbing.outsideInclusion sign o at he
        by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
        · rw [portDiskMap_out sign a p hd] at he
          have := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he)
          rw [← this]
          exact ⟨hp, p.2⟩
        · exact absurd he (portDiskMap_in_ne_lower sign a p (not_le.mp hd) o)
      · rintro ⟨ho, hos⟩
        refine ⟨⟨_, hos⟩, ho, ?_⟩
        have hd : portRadius ≤ dist (o.1 : Plane) (center a) := by
          have := o.1.2.2
          rw [mem_iUnion, not_exists] at this
          exact not_lt.mp (this a)
        change portDiskMap sign a ⟨_, hos⟩ = FiniteKinkPlumbing.outsideInclusion sign o
        rw [portDiskMap_out sign a _ hd]
    rw [he]
    exact closedPort_outside_preimage_open a S' hS'

theorem isOpenEmbedding_portDiskMap (sign : Fin n → Bool) (a : Label n) : IsOpenEmbedding (portDiskMap sign a) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_portDiskMap sign a)
    (portDiskMap_injective sign a) (isOpenMap_portDiskMap sign a)


def fullPortSource (a : Label n) : Set Ambient := {p | dist p.1 (center a)<1/2 ∧ ‖p.2‖≤normalRadius}

def fullPortMap (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a) : Block sign :=
  if hd : portRadius≤dist (p:Ambient).1 (center a) then
    FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p:Ambient).1,outside_mem hd p.property.1⟩,⟨(p:Ambient).2,mem_closedBall_zero_iff.mpr p.property.2⟩)
  else FiniteKinkPlumbing.localInclusion sign a.1
    ((homeo sign a.1).symm ⟨patchCoord sign a p,
      patchCoord_mem_le sign a p.property.2 (not_le.mp hd).le⟩)

theorem fullPortMap_out (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a)
    (h : portRadius≤dist (p:Ambient).1 (center a)) :
    fullPortMap sign a p = FiniteKinkPlumbing.outsideInclusion sign
      (⟨(p:Ambient).1,outside_mem h p.property.1⟩,⟨(p:Ambient).2,mem_closedBall_zero_iff.mpr p.property.2⟩) := dite_eq_left h

theorem fullPortMap_in (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a)
    (h : dist (p:Ambient).1 (center a)<portRadius) :
    fullPortMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p,patchCoord_mem_le sign a p.property.2 h.le⟩) :=
  dite_eq_right (not_le.mpr h)

theorem fullPortMap_le (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a)
    (h : dist (p : Ambient).1 (center a) ≤ portRadius) :
    fullPortMap sign a p = FiniteKinkPlumbing.localInclusion sign a.1
      ((homeo sign a.1).symm ⟨patchCoord sign a p, patchCoord_mem_le sign a p.2.2 h⟩) := by
  rcases h.lt_or_eq with h | h
  · rw [fullPortMap_in sign a p h]
  rw [fullPortMap_out sign a p h.ge]
  let t : GlobalSelfPlumbing.Torus :=
    (⟨(p : Ambient).1 - center a, mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact h)⟩,
      ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2⟩)
  have ho : ((⟨(p : Ambient).1, outside_mem h.ge p.2.1⟩, ⟨(p : Ambient).2, mem_closedBall_zero_iff.mpr p.2.2⟩) :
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

theorem fullPortMap_in_ne_lower (sign : Fin n → Bool) (a : Label n) (p : fullPortSource a)
    (h : dist (p : Ambient).1 (center a) < portRadius) (o : FiniteKinkPorts.Outside n) :
    fullPortMap sign a p ≠ FiniteKinkPlumbing.outsideInclusion sign o := by
  rw [fullPortMap_in sign a p h]
  have hn := closed_patchCoord_norms sign a p.2.2 h
  apply cell_ne_lower
  · rw [realization_symm]; exact hn.1
  · rw [realization_symm]; exact hn.2

theorem fullPortMap_injective (sign : Fin n → Bool) (a : Label n) : Injective (fullPortMap sign a) := by
  intro p q hpq
  by_cases hp : portRadius ≤ dist (p : Ambient).1 (center a) <;>
    by_cases hq : portRadius ≤ dist (q : Ambient).1 (center a)
  · rw [fullPortMap_out sign a p hp, fullPortMap_out sign a q hq] at hpq
    exact Subtype.ext (outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hpq))
  · rw [fullPortMap_out sign a p hp] at hpq
    exact absurd hpq.symm (fullPortMap_in_ne_lower sign a q (not_le.mp hq) _)
  · rw [fullPortMap_out sign a q hq] at hpq
    exact absurd hpq (fullPortMap_in_ne_lower sign a p (not_le.mp hp) _)
  · rw [fullPortMap_in sign a p (not_le.mp hp), fullPortMap_in sign a q (not_le.mp hq)] at hpq
    have h1 := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.1).injective hpq
    have h2 := congrArg (fun y : KinkyPlumbing.closedCrossSet normalRadius portRadius => portMap sign a (y : Ambient)) ((homeo sign a.1).symm.injective h1)
    simp only [patchCoord, portMap_portMap] at h2
    apply Subtype.ext
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h2
    exact Prod.ext (sub_left_inj.mp e1) e2

theorem fullPortMap_closed (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a) :
    fullPortMap sign a ⟨p.val,p.property.1,p.property.2.1⟩ = portDiskMap sign a p := by
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [fullPortMap_out _ _ _ hd,portDiskMap_out _ _ _ hd]
  · rw [fullPortMap_in _ _ _ (not_le.mp hd),portDiskMap_in _ _ _ (not_le.mp hd)]

theorem fullPortMap_disk (sign : Fin n → Bool) (a : Label n) (p : diskSource a) :
    fullPortMap sign a ⟨p.val,p.property.1,p.property.2.le⟩ = diskChart sign a p := by
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [fullPortMap_out _ _ _ hd,diskChart_out _ _ _ hd]
  · rw [fullPortMap_in _ _ _ (not_le.mp hd),diskChart_in _ _ _ (not_le.mp hd)]

open SmoothStageLead (H4 Compat)
open PlumbingCorner (Deficit radialWindow)
open BoundaryPhaseCoordinates (AngleWindow)

def portBaseSet (a : Label n) (c : ℂ) (η : ℝ) : Set ℂ :=
  ball c η ∩ {z | normalRadius<dist z (center a) ∧ dist z (center a)<1/2}

def portParams (a : Label n) (c : ℂ) (η : ℝ) :
    portDomain a c η ≃ₜ portBaseSet a c η × (Deficit η × AngleWindow) where
  toFun u := (⟨Complex.equivRealProdCLM.symm (u.val.val 1,u.val.val 2),u.property.2.1,u.property.2.2.1,u.property.2.2.2.1⟩,
    ⟨u.val.val 0,u.val.property,u.property.1⟩,⟨u.val.val 3,abs_lt.mp u.property.2.2.2.2⟩)
  invFun p := ⟨⟨!₂[(p.2.1:ℝ),(p.1:ℂ).re,(p.1:ℂ).im,(p.2.2:ℝ)],p.2.1.property.1⟩,
    p.2.1.property.2,p.1.property.1,p.1.property.2.1,p.1.property.2.2,abs_lt.mpr p.2.2.property⟩
  left_inv u := by apply Subtype.ext;apply Subtype.ext;ext i;fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨z,h,a⟩;rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem portBaseSet_open (a : Label n) (c : ℂ) (η : ℝ) : IsOpen (portBaseSet a c η) :=
  isOpen_ball.inter ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const))

def portToClosed (a : Label n) (c : ℂ) (θ η : ℝ) (hη : η<normalRadius) : portDomain a c η → closedPortSource a :=
  fun u => ⟨normalF θ u.val.val,u.property.2.2.2.1,by
    change ‖(normalRadius-u.val.val 0) • ThreeStageSmoothAtlas.expI (θ+u.val.val 3)‖≤normalRadius
    rw [norm_smul,norm_expI,mul_one,Real.norm_of_nonneg (sub_pos.mpr (u.property.1.trans hη)).le]
    linarith [u.val.property],u.property.2.2.1⟩

theorem portToClosed_open (a : Label n) (c : ℂ) (θ η : ℝ) (hη : η<normalRadius) : IsOpenEmbedding (portToClosed a c θ η hη) := by
  let Y := ℂ × closedBall (0:ℂ) normalRadius
  let f : portDomain a c η → Y := Prod.map Subtype.val (radialWindow normalRadius η hη.le θ) ∘ portParams a c η
  have hf : IsOpenEmbedding f :=
    ((portBaseSet_open a c η).isOpenEmbedding_subtypeVal.prodMap
      (PlumbingCorner.isOpenEmbedding_radialWindow _ _ hη.le θ)).comp (portParams a c η).isOpenEmbedding
  let j : closedPortSource a → Y := fun z => (z.val.1,⟨z.val.2,mem_closedBall_zero_iff.mpr z.property.2.1⟩)
  apply open_lift f hf j (by fun_prop) ?_ (portToClosed a c θ η hη) ?_ (fun _ => rfl)
  · intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p : Y => p.1) h) (congrArg (fun p : Y => (p.2:ℂ)) h)
  · apply Continuous.subtype_mk
    have hc := ThreeStageSmoothAtlas.contDiff_expI.continuous
    unfold normalF
    fun_prop

def portSheetMap (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ) (hη : η<normalRadius) :
    portDomain a c η → Block sign := portDiskMap sign a ∘ portToClosed a c θ η hη

theorem portSheetMap_open (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ) (hη : η<normalRadius) :
    IsOpenEmbedding (portSheetMap sign a c θ η hη) :=
  (isOpenEmbedding_portDiskMap sign a).comp (portToClosed_open a c θ η hη)

theorem portDomain_open (a : Label n) (c : ℂ) (η : ℝ) : IsOpen (portDomain a c η) := by
  have h0 : Continuous (fun u : H4 => u.val 0) := by fun_prop
  have hz : Continuous (fun u : H4 => Complex.equivRealProdCLM.symm (u.val 1,u.val 2)) := by fun_prop
  have hd := hz.dist (continuous_const (y := center a))
  have h3 : Continuous (fun u : H4 => |u.val 3|) := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter ((isOpen_ball.preimage hz).inter
    ((isOpen_lt continuous_const hd).inter ((isOpen_lt hd continuous_const).inter (isOpen_lt h3 continuous_const))))

theorem portDomain_nonempty (a : Label n) (c : ℂ) (η : ℝ) (hc : dist c (center a)=portRadius) (hη : 0<η) :
    Nonempty (portDomain a c η) := by
  refine ⟨⟨⟨!₂[(0:ℝ),c.re,c.im,0],by simp⟩,hη,?_,?_,?_,?_⟩⟩
  · change c∈ball c η;simpa using hη
  · change normalRadius<dist c (center a);rw [hc];norm_num [normalRadius,portRadius]
  · change dist c (center a)<1/2;rw [hc];norm_num [portRadius]
  · simpa using Real.pi_pos

def portChart (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius) : Chart sign :=
  chartFrom (portDomain a c η) (portDomain_open a c η) (portDomain_nonempty a c η hc hη0)
    (portSheetMap sign a c θ η hη) (portSheetMap_open sign a c θ η hη)

theorem portDiskMap_rep (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a) :
    PortRep sign a p.val (portDiskMap sign a p) := by
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · left
    exact ⟨_,rfl,portDiskMap_out sign a p hd⟩
  · right
    refine ⟨(homeo sign a.1).symm ⟨patchCoord sign a p,patchCoord_mem_le sign a p.property.2.1 (not_le.mp hd).le⟩,
      ?_,portDiskMap_in sign a p (not_le.mp hd)⟩
    unfold diskPoint
    rw [Homeomorph.apply_symm_apply]
    exact diskPoint_patchCoord sign a p

theorem portChart_topology (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius) :
    (portChart sign a c θ η hc hη0 hη).target = portDomain a c η ∧
    ∀ u∈portDomain a c η, PortRep sign a (normalCoord θ u) ((portChart sign a c θ η hc hη0 hη).symm u) := by
  refine ⟨chartFrom_target _ _ _ _ _,?_⟩
  intro u hu
  rw [portChart,chartFrom_symm _ _ _ _ _ ⟨u,hu⟩]
  exact portDiskMap_rep sign a (portToClosed a c θ η hη ⟨u,hu⟩)

open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

def FullPortRep (sign : Fin n → Bool) (a : Label n) (y : Ambient) (x : Block sign) : Prop :=
  ∃ p : fullPortSource a, p.val=y ∧ x=fullPortMap sign a p

structure FullPortCoordinates (sign : Fin n → Bool) (a : Label n) (e : Chart sign) where
  F : E4 → Ambient
  G : Ambient → E4
  inverse : ∀ u ∈ e.target, FullPortRep sign a (F u.val) (e.symm u)
  forward : ∀ o : fullPortSource a,
    fullPortMap sign a o ∈ e.source →
    (e (fullPortMap sign a o)).val = G (o.val)
  smooth_inverse : ∀ y : E4, (𝓡∂ 4).symm y ∈ e.target → y ∈ range (𝓡∂ 4) → ContDiffAt ℝ ∞ F y
  smooth_forward : ∀ o : fullPortSource a,
    fullPortMap sign a o ∈ e.source → ContDiffAt ℝ ∞ G (o.val)

theorem fullPort_coordinates_transition (sign : Fin n → Bool) (a : Label n) {e e' : Chart sign}
    (A : FullPortCoordinates sign a e) (B : FullPortCoordinates sign a e') :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)) := by
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y ∈ S) :
      (∀ f : E4 → E4, f = B.G ∘ A.F → ContDiffAt ℝ ∞ f y) ∧
      (((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y = B.G (A.F y)) := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hy.2
    obtain ⟨o, ho, hx⟩ := A.inverse _ hu.1
    have hos : fullPortMap sign a o ∈ e'.source := by rw [← hx]; exact hu.2
    change o.val = A.F (((𝓡∂ 4).symm y).val) at ho
    have hG := B.smooth_forward o hos
    rw [ho, hyv] at hG
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hf]
      exact hG.comp y (A.smooth_inverse y hu.1 hy.2)
    · change (e' (e.symm ((𝓡∂ 4).symm y))).val = _
      rw [hx, B.forward o hos, ho, hyv]
  have hs : ContDiffOn ℝ ∞ (B.G ∘ A.F) S := fun y hy => ((info y hy).1 _ rfl).contDiffWithinAt
  exact hs.congr fun y hy => (info y hy).2

theorem fullPort_coordinates_compat (sign : Fin n → Bool) (a : Label n) {e e' : Chart sign}
    (A : FullPortCoordinates sign a e) (B : FullPortCoordinates sign a e') : Compat e e' := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨fullPort_coordinates_transition sign a A B, ?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  exact fullPort_coordinates_transition sign a B A

theorem fullPort_inverse_info (sign : Fin n → Bool) (a : Label n) (e : Chart sign) (F : E4 → Ambient)
    (hi : ∀ u∈e.target, FullPortRep sign a (F u.val) (e.symm u))
    (p : fullPortSource a) (hp : fullPortMap sign a p∈e.source) : p.val=F (e (fullPortMap sign a p)).val := by
  obtain ⟨q,hc,hx⟩ := hi _ (e.map_source hp)
  have hh := fullPortMap_injective sign a (hx.symm.trans (e.left_inv hp))
  exact (congrArg Subtype.val hh).symm.trans hc

def diskPortCoordinates (sign : Fin n → Bool) (a : Label n) : FullPortCoordinates sign a (blockPatch sign (some a)).half where
  F := fun y => ambientEquiv.symm (logMap y)
  G := fun z => expMap (ambientEquiv z)
  inverse u hu := by
    obtain ⟨p,rfl⟩ := (blockPatch sign (some a)).half_target_mem hu
    refine ⟨⟨p.val,p.property.1,p.property.2.le⟩,?_,?_⟩
    · change p.val=ambientEquiv.symm (logMap ((modelChart (ambientEquiv p.val)).val))
      rw [ThreeStageSmoothAtlas.modelChart_val,SmoothStageLead.AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]
    · exact ((blockPatch sign (some a)).half_symm_apply p).trans (fullPortMap_disk sign a p).symm
  forward p hp := by
    rw [SmoothStageLead.AmbientPatch.half_source] at hp
    obtain ⟨q,hq⟩ := hp
    have he := fullPortMap_injective sign a ((fullPortMap_disk sign a q).trans hq)
    have hc : q.val=p.val := congrArg Subtype.val he
    rw [← hq,SmoothStageLead.AmbientPatch.half_apply,ThreeStageSmoothAtlas.modelChart_val,hc]
  smooth_inverse y hy hyr := by
    have hp := (blockPatch sign (some a)).half_target_pos hy
    have he : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hyr
    rw [he] at hp
    exact ambientEquiv.symm.contDiff.contDiffAt.comp y
      (ThreeStageSmoothAtlas.contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hp))
  smooth_forward _ _ := (ThreeStageSmoothAtlas.contDiff_expMap.comp ambientEquiv.contDiff).contDiffAt

theorem polar_normal_inverse (θ η : ℝ) (hη : η<normalRadius) (u : H4) (hu : u.val 0<η) (ha : |u.val 3|<Real.pi) :
    normalG θ (normalF θ u.val)=u.val := by
  have hr : 0<normalRadius-u.val 0 := sub_pos.mpr (hu.trans hη)
  have hn : ‖(normalF θ u.val).2‖=normalRadius-u.val 0 := by
    rw [normalF,norm_smul,norm_expI,mul_one,Real.norm_of_nonneg hr.le]
  have hb : SmoothStageLead.argNear θ (normalF θ u.val).2=θ+u.val 3 :=
    ThreeStageSmoothAtlas.argAt_polar hr (by simpa using ha)
  ext i
  fin_cases i
  · change normalRadius-‖(normalF θ u.val).2‖=u.val 0
    rw [hn];ring
  · rfl
  · rfl
  · change SmoothStageLead.argNear θ (normalF θ u.val).2-θ=u.val 3
    rw [hb];ring

theorem port_inverse (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (u : H4) (hu : u∈(portChart sign a c θ η hc hη0 hη).target) :
    FullPortRep sign a (normalF θ u.val) ((portChart sign a c θ η hc hη0 hη).symm u) := by
  rw [(portChart_topology sign a c θ η hc hη0 hη).1] at hu
  let p := portToClosed a c θ η hη ⟨u,hu⟩
  refine ⟨⟨p.val,p.property.1,p.property.2.1⟩,rfl,?_⟩
  exact (chartFrom_symm _ _ _ _ _ ⟨u,hu⟩).trans (fullPortMap_closed sign a p).symm

def portCoordinates (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius) :
    FullPortCoordinates sign a (portChart sign a c θ η hc hη0 hη) where
  F := normalF θ
  G := normalG θ
  inverse := port_inverse sign a c θ η hc hη0 hη
  forward p hp := by
    have hi := port_inverse sign a c θ η hc hη0 hη
    have hu := (portChart sign a c θ η hc hη0 hη).map_source hp
    have ht := hu
    rw [(portChart_topology sign a c θ η hc hη0 hη).1] at ht
    rw [fullPort_inverse_info sign a _ _ hi p hp]
    exact (polar_normal_inverse θ η hη _ ht.1 ht.2.2.2.2).symm
  smooth_inverse y _ _ := by
    have hs := contDiff_expI
    unfold normalF
    fun_prop
  smooth_forward p hp := by
    have hi := port_inverse sign a c θ η hc hη0 hη
    let u : portDomain a c η := ⟨portChart sign a c θ η hc hη0 hη (fullPortMap sign a p),by
      rw [← (portChart_topology sign a c θ η hc hη0 hη).1]
      exact (portChart sign a c θ η hc hη0 hη).map_source hp⟩
    have he : p.val=normalF θ u.val.val := fullPort_inverse_info sign a _ _ hi p hp
    have hr : 0<normalRadius-u.val.val 0 := sub_pos.mpr (u.property.1.trans hη)
    have hz : p.val.2≠0 := by rw [he];exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
    have hs : p.val.2*(Circle.exp (-θ):ℂ)∈Complex.slitPlane := by rw [he];exact polar_slit hr (by simpa using u.property.2.2.2.2)
    have hn : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) p.val := (contDiffAt_norm ℝ hz).comp _ contDiffAt_snd
    have ha : ContDiffAt ℝ ∞ (fun z : Ambient => SmoothStageLead.argNear θ z.2) p.val :=
      (cda_argAt θ hs).comp _ contDiffAt_snd
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.sub hn
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact ha.sub contDiffAt_const

theorem portDiskMap_boundary (sign : Fin n → Bool) (a : Label n) (p : closedPortSource a) :
    portDiskMap sign a p∈FiniteKinkBoundary.boundarySet sign ↔ ‖p.val.2‖=normalRadius := by
  by_cases hd : portRadius≤dist p.val.1 (center a)
  · rw [portDiskMap_out sign a p hd,FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsideBoundary_iff]
    have hb : ‖p.val.1‖<outerRadius n := by
      have ht := dist_triangle p.val.1 (center a) 0
      rw [dist_zero_right,dist_zero_right] at ht
      have hc := FiniteKinkPorts.norm_center_le a
      unfold outerRadius
      linarith [p.property.1]
    change ‖p.val.1‖=outerRadius n ∨ ‖p.val.2‖=normalRadius ↔ _
    rw [or_iff_right (ne_of_lt hb)]
  · rw [portDiskMap_in sign a p (not_le.mp hd)]
    let q := (homeo sign a.1).symm ⟨patchCoord sign a p,patchCoord_mem_le sign a p.property.2.1 (not_le.mp hd).le⟩
    have hh := not_congr (localInclusion_interior_iff sign a.1 q)
    simp only [blockInterior,mem_compl_iff,not_not,not_or,not_lt] at hh
    rw [hh]
    change normalRadius≤‖(KinkyPlumbing.closedRealization (sign a.1) _ q).1‖ ∧
      normalRadius≤‖(KinkyPlumbing.closedRealization (sign a.1) _ q).2‖ ↔ _
    dsimp only [q]
    rw [realization_symm]
    have hb : normalRadius<‖p.val.1-center a‖ := by simpa only [dist_eq_norm] using p.property.2.2
    have hn := p.property.2.1
    unfold patchCoord portMap
    split_ifs
    · change normalRadius≤‖KinkyPlumbing.planeTwist _ p.val.2‖ ∧
        normalRadius≤‖KinkyPlumbing.planeTwist _ (p.val.1-center a)‖ ↔ _
      simp only [norm_planeTwist]
      exact ⟨fun h => le_antisymm hn h.1,fun h => ⟨h.ge,hb.le⟩⟩
    · change normalRadius≤‖p.val.1-center a‖ ∧ normalRadius≤‖p.val.2‖ ↔ _
      exact ⟨fun h => le_antisymm hn h.2,fun h => ⟨hb.le,h.ge⟩⟩

theorem portChart_reads (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius)
    (x : Block sign) (hx : x∈(portChart sign a c θ η hc hη0 hη).source) :
    x∈FiniteKinkBoundary.boundarySet sign ↔ (portChart sign a c θ η hc hη0 hη x).val 0=0 := by
  rw [portChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [portChart,chartFrom_apply]
  change portDiskMap sign a (portToClosed a c θ η hη u)∈_ ↔ u.val.val 0=0
  rw [portDiskMap_boundary]
  change ‖(normalRadius-u.val.val 0) • expI (θ+u.val.val 3)‖=normalRadius ↔ _
  rw [norm_smul,norm_expI,mul_one,Real.norm_of_nonneg (sub_pos.mpr (u.property.1.trans hη)).le]
  constructor <;> intro h <;> linarith

theorem good_of_patch (sign : Fin n → Bool) (i0 : Option (Label n)) (e : Chart sign)
    (hr : ∀ x∈e.source,x∈FiniteKinkBoundary.boundarySet sign ↔ (e x).val 0=0)
    (hc : Compat e (blockPatch sign i0).half)
    (hi : ∀ x∈e.source,x∉FiniteKinkBoundary.boundarySet sign → x∈(blockPatch sign i0).half.source) : GoodChart sign e := by
  refine ⟨hr,fun i => SmoothStageLead.compat_of_local ?_⟩
  intro y hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  exact ⟨(blockPatch sign i0).half,hi _ (e.map_target hy.1) (blockPatch_source_interior sign i hy.2),hc,blockPatch_compat sign i0 i⟩

theorem portChart_good (sign : Fin n → Bool) (a : Label n) (c : ℂ) (θ η : ℝ)
    (hc : dist c (center a)=portRadius) (hη0 : 0<η) (hη : η<normalRadius) :
    GoodChart sign (portChart sign a c θ η hc hη0 hη) := by
  apply good_of_patch sign (some a) _ (portChart_reads sign a c θ η hc hη0 hη)
    (fullPort_coordinates_compat sign a (portCoordinates sign a c θ η hc hη0 hη) (diskPortCoordinates sign a))
  intro x hx hnb
  rw [portChart,chartFrom_source] at hx
  obtain ⟨u,rfl⟩ := hx
  let p := portToClosed a c θ η hη u
  have hn : ‖p.val.2‖<normalRadius := lt_of_le_of_ne p.property.2.1 (by
    intro h;exact hnb ((portDiskMap_boundary sign a p).mpr h))
  let q : diskSource a := ⟨p.val,p.property.1,hn⟩
  rw [SmoothStageLead.AmbientPatch.half_source]
  exact ⟨q,(fullPortMap_disk sign a q).symm.trans (fullPortMap_closed sign a p)⟩

theorem a1_port : A1Port := by
  intro n sign a c hc θ
  have hp : 0<normalRadius/2 := by norm_num [normalRadius]
  have hl : normalRadius/2<normalRadius := by norm_num [normalRadius]
  exact ⟨normalRadius/2,hp,hl,portChart sign a c θ _ hc hp hl,(portChart_topology sign a c θ _ hc hp hl).1,
    (portChart_topology sign a c θ _ hc hp hl).2,portChart_good sign a c θ _ hc hp hl⟩

theorem portChart_compat (sign : Fin n → Bool) (a : Label n) (c d : ℂ) (θ φ η κ : ℝ)
    (hc : dist c (center a)=portRadius) (hd : dist d (center a)=portRadius)
    (hη0 : 0<η) (hκ0 : 0<κ) (hη : η<normalRadius) (hκ : κ<normalRadius) :
    Compat (portChart sign a c θ η hc hη0 hη) (portChart sign a d φ κ hd hκ0 hκ) :=
  fullPort_coordinates_compat sign a (portCoordinates sign a c θ η hc hη0 hη) (portCoordinates sign a d φ κ hd hκ0 hκ)

theorem port_boundary_coverage (sign : Fin n → Bool) (a : Label n) (o : FiniteKinkPorts.Outside n)
    (hb : dist (o.1:ℂ) (center a)=portRadius) (hn : ‖(o.2:ℂ)‖=normalRadius) :
    ∃ (θ η : ℝ) (hη0 : 0<η) (hη : η<normalRadius),
      FiniteKinkPlumbing.outsideInclusion sign o∈(portChart sign a o.1 θ η hb hη0 hη).source := by
  let η := normalRadius/2
  have hp : 0<η := by norm_num [η,normalRadius]
  have hl : η<normalRadius := by norm_num [η,normalRadius]
  let θ := SmoothStageLead.argNear 0 (o.2:ℂ)
  let u : portDomain a o.1 η := ⟨⟨!₂[(0:ℝ),(o.1:ℂ).re,(o.1:ℂ).im,0],by simp⟩,
    hp,by simpa using hp,by change normalRadius<dist (o.1:ℂ) (center a);rw [hb];norm_num [normalRadius,portRadius],
    by change dist (o.1:ℂ) (center a)<1/2;rw [hb];norm_num [portRadius],by simpa using Real.pi_pos⟩
  refine ⟨θ,η,hp,hl,?_⟩
  rw [portChart,chartFrom_source]
  refine ⟨u,?_⟩
  change portDiskMap sign a (portToClosed a o.1 θ η hl u)=_
  rw [portDiskMap_out sign a _ (by change portRadius≤dist (o.1:ℂ) (center a);rw [hb])]
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext <;> apply Subtype.ext
  · rfl
  · change (normalRadius-0) • (Circle.exp (θ+0):ℂ)=(o.2:ℂ)
    simpa only [sub_zero,add_zero,hn,θ,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using norm_smul_argAt 0 (o.2:ℂ)

end Poincare4D.SBase

