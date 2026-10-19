import Poincare4D.LocalPlumbingInwardCollar
import Poincare4D.GlobalPlumbingInwardHeight
import Poincare4D.PlumbingInwardRadialBridge

/-! Actual inward collar of the complete lateral boundary away from the
retained compact outer collar. The map is the original global homotopy;
its inverse is recovered from the actual radial pieces and descended
through the actual quotient topology. -/

noncomputable section
open Set Metric Topology ContinuousMap unitInterval

namespace Poincare4D.GlobalPlumbingInwardCollar

open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight
open LocalPlumbingInwardCollar (Time timeToInterval)

abbrev Side (negative : Bool) := sideBoundary negative
abbrev Target (negative : Bool) := offCoreAndCollar negative
abbrev Source (negative : Bool) := Side negative × Time

def collar (negative : Bool) (p : Source negative) : Target negative :=
  ⟨GlobalPlumbingRetraction.homotopyFun negative (timeToInterval p.2,p.1),
    homotopy_mem_offCoreAndCollar negative (timeToInterval p.2) p.2.2.2 p.1
      (sideBoundary_subset_offCoreAndCollar negative p.1.2)⟩

theorem continuous_collar (negative : Bool) : Continuous (collar negative) := by
  apply Continuous.subtype_mk
  apply (GlobalPlumbingRetraction.homotopyFun_continuous negative).comp
  exact (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
    (continuous_subtype_val.comp continuous_fst))

def inverseTimePoint (negative : Bool) (q : Target negative) : Time :=
  ⟨inverseTime negative q,inverseTime_mem negative q q.2⟩

theorem continuous_inverseTimePoint (negative : Bool) : Continuous (inverseTimePoint negative) :=
  ((continuous_inverseTime negative).comp continuous_subtype_val).subtype_mk _

theorem inverseTimePoint_collar (negative : Bool) (p : Source negative) :
    inverseTimePoint negative (collar negative p) = p.2 :=
  Subtype.ext (inverseTime_homotopy_sideBoundary negative (timeToInterval p.2) p.1 p.1.2)

theorem height_one_mem_boundary (negative : Bool) (p : Space negative) (hp : height negative p = 1) :
    p ∈ boundarySet negative := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      apply (localInclusion_mem_iff negative p).mpr
      have hh : normalRadius ≤ min
          ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1‖
          ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2‖ :=
        (one_le_div (by norm_num : 0 < normalRadius)).mp hp.ge
      change ¬ (_ < normalRadius ∨ _ < normalRadius)
      exact not_or.mpr ⟨not_lt_of_ge ((le_min_iff.mp hh).1),not_lt_of_ge ((le_min_iff.mp hh).2)⟩
    | inr p =>
      apply (outsideInclusion_mem_iff negative p).mpr
      have hh : normalRadius ≤ ‖(p.2:Plane)‖ :=
        (one_le_div (by norm_num : 0 < normalRadius)).mp hp.ge
      change ¬ (‖(p.1:Plane)‖ < 3 ∧ ‖(p.2:Plane)‖ < normalRadius)
      exact fun h => (not_lt_of_ge hh) h.2

open LocalPlumbingInwardCollar (localImage isOpen_localImage)
open PlumbingInwardRadialBridge

def normalizeLocalTotal (negative : Bool) (p : LocalPatch negative) : LocalPatch negative := by
  classical
  exact if h : p ∈ localImage negative then normalizeLocal negative ⟨p,h⟩ else p

def normalizeOutsideTotal (p : Outside) : Outside := by
  classical
  exact if h : p ∈ outsideImage then normalizeOutside ⟨p,h⟩ else p

def normalizeRep (negative : Bool) : LocalPatch negative ⊕ Outside → Space negative :=
  Sum.elim (localInclusion negative ∘ normalizeLocalTotal negative)
    (outsideInclusion negative ∘ normalizeOutsideTotal)

theorem normalizeRep_rel (negative : Bool) (x y : LocalPatch negative ⊕ Outside)
    (h : adjunctionRel (localPorts negative) outsidePorts x y) :
    normalizeRep negative x = normalizeRep negative y := by
  classical
  have hp (a : Ports) : normalizeRep negative (Sum.inl (localPorts negative a)) =
      normalizeRep negative (Sum.inr (outsidePorts a)) := by
    by_cases ha : (a.2.2:Plane) ≠ 0
    · have hl := (localPorts_mem_localImage_iff negative a).mpr ha
      have ho := (outsidePorts_mem_outsideImage_iff a).mpr ha
      simp only [normalizeRep,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
        normalizeLocalTotal,normalizeOutsideTotal,dite_eq_left hl,dite_eq_left ho]
      exact normalize_port_coherence negative a ha hl
    · have hl : localPorts negative a ∉ localImage negative :=
        fun h => ha ((localPorts_mem_localImage_iff negative a).mp h)
      have ho : outsidePorts a ∉ outsideImage :=
        fun h => ha ((outsidePorts_mem_outsideImage_iff a).mp h)
      simp only [normalizeRep,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
        normalizeLocalTotal,normalizeOutsideTotal,dite_eq_right hl,dite_eq_right ho]
      exact innerPort_coherence negative a
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hp a
  · exact (hp a).symm

/-- Actual radial normalization descends through both signed ports. Its
values at the excluded core are harmless identities, used only to define
a total quotient function; continuity is proved on the actual open target. -/
def normalize (negative : Bool) : Space negative → Space negative :=
  Quot.lift (normalizeRep negative) (normalizeRep_rel negative)

theorem normalize_local (negative : Bool) (p : LocalPatch negative) (hp : p ∈ localImage negative) :
    normalize negative (localInclusion negative p) = localInclusion negative (normalizeLocal negative ⟨p,hp⟩) := by
  classical
  change localInclusion negative (normalizeLocalTotal negative p) = _
  simp only [normalizeLocalTotal,dite_eq_left hp]

theorem normalize_outside (negative : Bool) (p : Outside) (hp : p ∈ outsideImage) :
    normalize negative (outsideInclusion negative p) = outsideInclusion negative (normalizeOutside ⟨p,hp⟩) := by
  classical
  change outsideInclusion negative (normalizeOutsideTotal p) = _
  simp only [normalizeOutsideTotal,dite_eq_left hp]

theorem local_mem_image_of_target (negative : Bool) (p : LocalPatch negative)
    (hp : localInclusion negative p ∈ offCoreAndCollar negative) : p ∈ localImage negative :=
  (localImage_iff_height_pos negative p).mpr (height_mem_offCoreAndCollar negative _ hp).1

theorem outside_mem_image_of_target (negative : Bool) (p : Outside)
    (hp : outsideInclusion negative p ∈ offCoreAndCollar negative) : p ∈ outsideImage := by
  intro hz
  have hpos := (height_mem_offCoreAndCollar negative _ hp).1
  have hh := (outsideHeight_eq_zero_iff p).mpr hz
  change 0 < outsideHeight p at hpos
  linarith

theorem continuousOn_normalizeLocalTotal (negative : Bool) :
    ContinuousOn (normalizeLocalTotal negative) (localImage negative) := by
  classical
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_normalizeLocal negative using 1
  funext p
  simp [normalizeLocalTotal,p.2]

theorem continuousOn_normalizeOutsideTotal : ContinuousOn normalizeOutsideTotal outsideImage := by
  classical
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_normalizeOutside using 1
  funext p
  simp [normalizeOutsideTotal,p.2]

theorem continuousOn_normalize (negative : Bool) : ContinuousOn (normalize negative) (offCoreAndCollar negative) := by
  apply ((isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).continuousOn_isOpen_iff
    (isOpen_offCoreAndCollar negative)).mpr
  intro x hx
  cases x with
  | inl p =>
    have hp := local_mem_image_of_target negative p hx
    have h := (isClosedEmbedding_localInclusion negative).continuous.continuousAt.comp
      ((continuousOn_normalizeLocalTotal negative).continuousAt ((isOpen_localImage negative).mem_nhds hp))
    apply ContinuousAt.continuousWithinAt
    apply IsOpenEmbedding.inl.continuousAt_iff.mp
    exact h
  | inr p =>
    have hp := outside_mem_image_of_target negative p hx
    have h := (isClosedEmbedding_outsideInclusion negative).continuous.continuousAt.comp
      (continuousOn_normalizeOutsideTotal.continuousAt (isOpen_outsideImage.mem_nhds hp))
    apply ContinuousAt.continuousWithinAt
    apply IsOpenEmbedding.inr.continuousAt_iff.mp
    exact h

theorem normalize_height (negative : Bool) (p : Space negative) (hp : p ∈ offCoreAndCollar negative) :
    height negative (normalize negative p) = 1 := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change height negative (normalize negative (localInclusion negative p)) = 1
      rw [normalize_local negative p (local_mem_image_of_target negative p hp),height_local]
      exact normalizeLocal_height negative _
    | inr p =>
      change height negative (normalize negative (outsideInclusion negative p)) = 1
      rw [normalize_outside negative p (outside_mem_image_of_target negative p hp),height_outside]
      exact normalizeOutside_height _

theorem normalize_mem_collar_iff (negative : Bool) (p : Space negative) :
    normalize negative p ∈ range (GlobalPlumbingCollar.collar negative) ↔
      p ∈ range (GlobalPlumbingCollar.collar negative) := by
  classical
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change normalize negative (localInclusion negative p) ∈ _ ↔ localInclusion negative p ∈ _
      by_cases hp : p ∈ localImage negative
      · rw [normalize_local negative p hp]
        exact iff_of_false (local_not_mem_collar negative _) (local_not_mem_collar negative p)
      · change localInclusion negative (normalizeLocalTotal negative p) ∈ _ ↔ _
        simp only [normalizeLocalTotal,dite_eq_right hp]
    | inr p =>
      change normalize negative (outsideInclusion negative p) ∈ _ ↔ outsideInclusion negative p ∈ _
      by_cases hp : p ∈ outsideImage
      · rw [normalize_outside negative p hp,outside_mem_collar_iff,outside_mem_collar_iff]
        rfl
      · change outsideInclusion negative (normalizeOutsideTotal p) ∈ _ ↔ _
        simp only [normalizeOutsideTotal,dite_eq_right hp]

def normalizedBoundary (negative : Bool) (q : Target negative) : Side negative :=
  ⟨normalize negative q,height_one_mem_boundary negative _ (normalize_height negative q q.2),
    fun h => q.2 (Or.inr ((normalize_mem_collar_iff negative q).mp h))⟩

theorem continuous_normalizedBoundary (negative : Bool) : Continuous (normalizedBoundary negative) :=
  ((continuousOn_iff_continuous_domRestrict.mp (continuousOn_normalize negative))).subtype_mk _

theorem collar_normalizedBoundary (negative : Bool) (q : Target negative) :
    collar negative (normalizedBoundary negative q,inverseTimePoint negative q) = q := by
  apply Subtype.ext
  rcases q with ⟨q,hq⟩
  induction q using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      have hp := local_mem_image_of_target negative p hq
      have ht : inverseTimePoint negative ⟨localInclusion negative p,hq⟩ = localTime negative ⟨p,hp⟩ :=
        Subtype.ext (localTime_eq_inverseTime negative ⟨p,hp⟩).symm
      change GlobalPlumbingRetraction.homotopyFun negative
        (timeToInterval (inverseTimePoint negative ⟨localInclusion negative p,hq⟩),
          normalize negative (localInclusion negative p)) = localInclusion negative p
      rw [ht,normalize_local negative p hp,GlobalPlumbingRetraction.homotopyFun_local,
        local_homotopy_recover]
    | inr p =>
      have hp := outside_mem_image_of_target negative p hq
      have ht : inverseTimePoint negative ⟨outsideInclusion negative p,hq⟩ = outsideTime ⟨p,hp⟩ :=
        Subtype.ext (outsideTime_eq_inverseTime negative ⟨p,hp⟩).symm
      change GlobalPlumbingRetraction.homotopyFun negative
        (timeToInterval (inverseTimePoint negative ⟨outsideInclusion negative p,hq⟩),
          normalize negative (outsideInclusion negative p)) = outsideInclusion negative p
      rw [ht,normalize_outside negative p hp,GlobalPlumbingRetraction.homotopyFun_outside,
        outside_homotopy_recover]

theorem normalize_homotopy_side (negative : Bool) (t : Time) (p : Space negative)
    (hp : p ∈ sideBoundary negative) :
    normalize negative (GlobalPlumbingRetraction.homotopyFun negative (timeToInterval t,p)) = p := by
  have hh := height_sideBoundary negative p hp
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change normalize negative (GlobalPlumbingRetraction.homotopyFun negative
        (timeToInterval t,localInclusion negative p)) = localInclusion negative p
      have hm := local_homotopy_mem_image negative t p hh
      rw [GlobalPlumbingRetraction.homotopyFun_local,normalize_local negative _ hm]
      exact congrArg (localInclusion negative) (normalizeLocal_homotopy negative t p hh hm)
    | inr p =>
      change normalize negative (GlobalPlumbingRetraction.homotopyFun negative
        (timeToInterval t,outsideInclusion negative p)) = outsideInclusion negative p
      have hm := outside_homotopy_mem_image t p hh
      rw [GlobalPlumbingRetraction.homotopyFun_outside,normalize_outside negative _ hm]
      exact congrArg (outsideInclusion negative) (normalizeOutside_homotopy t p hh hm)

/-- The actual complete lateral inward collar, including both glued port
faces, with an inverse derived from the actual radial quotient geometry. -/
def collarHomeomorph (negative : Bool) : Source negative ≃ₜ Target negative where
  toFun := collar negative
  invFun q := (normalizedBoundary negative q,inverseTimePoint negative q)
  left_inv p := Prod.ext (Subtype.ext (normalize_homotopy_side negative p.2 p.1 p.1.2))
    (inverseTimePoint_collar negative p)
  right_inv := collar_normalizedBoundary negative
  continuous_toFun := continuous_collar negative
  continuous_invFun := (continuous_normalizedBoundary negative).prodMk (continuous_inverseTimePoint negative)


/-- The collar as an actual map into the original plumbing space. -/
def collarToSpace (negative : Bool) : Source negative → Space negative :=
  Subtype.val ∘ collar negative

theorem collarToSpace_apply (negative : Bool) (p : Source negative) :
    collarToSpace negative p = GlobalPlumbingRetraction.homotopyFun negative (timeToInterval p.2,p.1) := rfl

theorem isOpenEmbedding_collarToSpace (negative : Bool) : IsOpenEmbedding (collarToSpace negative) :=
  (isOpen_offCoreAndCollar negative).isOpenEmbedding_subtypeVal.comp (collarHomeomorph negative).isOpenEmbedding

theorem range_collarToSpace (negative : Bool) : range (collarToSpace negative) = offCoreAndCollar negative := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact (collar negative p).2
  · intro hq
    exact ⟨(collarHomeomorph negative).symm ⟨q,hq⟩,
      congrArg Subtype.val ((collarHomeomorph negative).apply_symm_apply ⟨q,hq⟩)⟩

theorem collarToSpace_zero (negative : Bool) (p : Side negative) :
    collarToSpace negative (p,LocalPlumbingInwardCollar.zeroTime) = (p:Space negative) := by
  change GlobalPlumbingRetraction.homotopyFun negative
    (timeToInterval LocalPlumbingInwardCollar.zeroTime,p) = p
  have ht : timeToInterval LocalPlumbingInwardCollar.zeroTime = (0:unitInterval) := Subtype.ext rfl
  rw [ht,GlobalPlumbingRetraction.homotopyFun_zero]

/-- Using a whole open boundary neighborhood gives an actual ambient open
collar neighborhood, including edge points of any smaller closed tube. -/
theorem isOpen_collar_image (negative : Bool) {N : Set (Side negative)} (hN : IsOpen N) :
    IsOpen (collarToSpace negative '' (N ×ˢ (univ:Set Time))) :=
  (isOpenEmbedding_collarToSpace negative).isOpenMap _ (hN.prod isOpen_univ)

theorem side_mem_collar_image (negative : Bool) {N : Set (Side negative)}
    (p : Side negative) (hp : p ∈ N) :
    (p:Space negative) ∈ collarToSpace negative '' (N ×ˢ (univ:Set Time)) :=
  ⟨(p,LocalPlumbingInwardCollar.zeroTime),⟨hp,mem_univ _⟩,collarToSpace_zero negative p⟩


end Poincare4D.GlobalPlumbingInwardCollar
