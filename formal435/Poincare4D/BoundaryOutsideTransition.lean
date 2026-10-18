import Poincare4D.BoundaryPortFlowbox
import Poincare4D.BoundaryOutsideFlowbox

/-!
The complete transverse overlap between either actual port chart and the
outside boundary chart.  Both transverse variables are retained.  These
local transition functions do not assert a periodic tube or a framing.
-/

noncomputable section

namespace Poincare4D.BoundaryOutsideTransition

open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

/-- Translation from the port-centered plane, followed by the actual outside
Cartesian coordinates. -/
def baseTransition (b : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (BoundaryPortFlowbox.baseHomeomorph b).trans
    ((Homeomorph.addLeft (center b)).trans BoundaryOutsideFlowbox.baseCoordinates.symm)

theorem baseTransition_apply (b : Bool) (p : ℝ × ℝ) :
    baseTransition b p =
      ((1 - (center b + BoundaryPortFlowbox.baseMap b p).re) / 2,
        (center b + BoundaryPortFlowbox.baseMap b p).im - portRadius) := rfl

theorem baseTransition_symm_apply (b : Bool) (q : ℝ × ℝ) :
    (baseTransition b).symm q =
      BoundaryPortFlowbox.baseInverse b (BoundaryOutsideFlowbox.baseCoordinates q - center b) := by
  change BoundaryPortFlowbox.baseInverse b (-center b + BoundaryOutsideFlowbox.baseCoordinates q) = _
  rw [neg_add_eq_sub]

theorem baseCoordinates_baseTransition (b : Bool) (p : ℝ × ℝ) :
    BoundaryOutsideFlowbox.baseCoordinates (baseTransition b p) = center b + BoundaryPortFlowbox.baseMap b p :=
  BoundaryOutsideFlowbox.baseCoordinates.apply_symm_apply _

/-- The angular transverse coordinate is unchanged. -/
def ambientTransition (b : Bool) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
  (baseTransition b).prodCongr (Homeomorph.refl ℝ)

theorem ambientTransition_apply (b : Bool) (p : (ℝ × ℝ) × ℝ) :
    ambientTransition b p = (baseTransition b p.1, p.2) := rfl

theorem ambientTransition_symm_apply (b : Bool) (q : (ℝ × ℝ) × ℝ) :
    (ambientTransition b).symm q =
      (BoundaryPortFlowbox.baseInverse b (BoundaryOutsideFlowbox.baseCoordinates q.1 - center b), q.2) := by
  rw [show (ambientTransition b).symm q = ((baseTransition b).symm q.1, q.2) from rfl,
    baseTransition_symm_apply]

theorem translated_annulus_mem_baseSet (b : Bool) {z : Plane}
    (hz : z ∈ GlobalPlumbingBoundarySeam.baseAnnulus) (hhigh : portRadius < ‖z‖) :
    center b + z ∈ BoundaryOutsideFlowbox.baseSet := by
  have hup : ‖z‖ < portRadius + GlobalPlumbingBoundarySeam.width := hz.2
  have hout : ‖center b + z‖ < 3 := by
    have hn := norm_add_le (center b) z
    rw [norm_center] at hn
    norm_num [portRadius, GlobalPlumbingBoundarySeam.width] at hup ⊢
    linarith
  have hd (c : Bool) : portRadius < dist (center b + z) (center c) := by
    by_cases hc : c = b
    · subst c
      simpa [dist_eq_norm] using hhigh
    · have ht := dist_triangle (center b) (center b + z) (center c)
      have he : dist (center b) (center b + z) = ‖z‖ := by
        simp [dist_eq_norm]
      rw [dist_center_of_ne (Ne.symm hc), he] at ht
      norm_num [portRadius, GlobalPlumbingBoundarySeam.width] at hup ⊢
      linarith
  exact ⟨hout, by simpa [GlobalSelfPlumbing.center] using hd false, by simpa [GlobalSelfPlumbing.center] using hd true⟩

def highSet (b : Bool) : Set (BoundaryPortFlowbox.CoordinateSource b) :=
  {p | portRadius < ‖BoundaryPortFlowbox.baseMap b p.1‖}

abbrev High (b : Bool) := highSet b

theorem isOpen_highSet (b : Bool) : IsOpen (highSet b) :=
  isOpen_lt continuous_const
    (((BoundaryPortFlowbox.baseHomeomorph b).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).norm)

def shiftedBase (b : Bool) (q : BoundaryOutsideFlowbox.cartesianSource) : Plane :=
  BoundaryOutsideFlowbox.baseCoordinates q.1.1 - center b

theorem continuous_shiftedBase (b : Bool) : Continuous (shiftedBase b) :=
  (BoundaryOutsideFlowbox.baseCoordinates.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).sub continuous_const

/-- The outside chart is restricted to the same open annulus as the port
chart.  Its own strict hole inequality already implies the high-side test. -/
def outsideOverlap (b : Bool) : Set BoundaryOutsideFlowbox.cartesianSource :=
  {q | shiftedBase b q ∈ GlobalPlumbingBoundarySeam.baseAnnulus}

theorem isOpen_outsideOverlap (b : Bool) : IsOpen (outsideOverlap b) :=
  GlobalPlumbingBoundarySeam.isOpen_baseAnnulus.preimage (continuous_shiftedBase b)

theorem shiftedBase_norm_gt (b : Bool) (q : BoundaryOutsideFlowbox.cartesianSource) :
    portRadius < ‖shiftedBase b q‖ := by
  have h := q.2.1
  cases b
  · simpa [shiftedBase, GlobalSelfPlumbing.center, dist_eq_norm] using h.2.1
  · simpa [shiftedBase, GlobalSelfPlumbing.center, dist_eq_norm] using h.2.2

def transition (b : Bool) (p : High b) : BoundaryOutsideFlowbox.cartesianSource :=
  ⟨ambientTransition b ((p.1.1 : ℝ × ℝ), (p.1.2 : ℝ)), by
    constructor
    · rw [show (ambientTransition b ((p.1.1 : ℝ × ℝ), (p.1.2 : ℝ))).1 =
          baseTransition b p.1.1 from rfl, baseCoordinates_baseTransition]
      exact translated_annulus_mem_baseSet b p.1.1.2 p.2
    · exact p.1.2.2⟩

theorem transition_formula (b : Bool) (p : High b) :
    (transition b p : (ℝ × ℝ) × ℝ) =
      (((1 - (center b + BoundaryPortFlowbox.baseMap b p.1.1).re) / 2,
        (center b + BoundaryPortFlowbox.baseMap b p.1.1).im - portRadius), (p.1.2 : ℝ)) := rfl

theorem continuous_transition (b : Bool) : Continuous (transition b) :=
  ((ambientTransition b).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val))).subtype_mk _

theorem shiftedBase_transition (b : Bool) (p : High b) :
    shiftedBase b (transition b p) = BoundaryPortFlowbox.baseMap b p.1.1 := by
  change BoundaryOutsideFlowbox.baseCoordinates (baseTransition b p.1.1) - center b = _
  rw [baseCoordinates_baseTransition, add_sub_cancel_left]

theorem transition_mem_overlap (b : Bool) (p : High b) :
    transition b p ∈ outsideOverlap b := by
  change shiftedBase b (transition b p) ∈ GlobalPlumbingBoundarySeam.baseAnnulus
  rw [shiftedBase_transition]
  exact p.1.1.2

def inverse (b : Bool) (q : outsideOverlap b) : High b :=
  ⟨(⟨BoundaryPortFlowbox.baseInverse b (shiftedBase b q.1), by
      change BoundaryPortFlowbox.baseHomeomorph b ((BoundaryPortFlowbox.baseHomeomorph b).symm _) ∈ GlobalPlumbingBoundarySeam.baseAnnulus
      rw [(BoundaryPortFlowbox.baseHomeomorph b).apply_symm_apply]
      exact q.2⟩, ⟨q.1.1.2, q.1.2.2⟩), by
    change portRadius < ‖BoundaryPortFlowbox.baseHomeomorph b ((BoundaryPortFlowbox.baseHomeomorph b).symm _)‖
    rw [(BoundaryPortFlowbox.baseHomeomorph b).apply_symm_apply]
    exact shiftedBase_norm_gt b q.1⟩

theorem inverse_formula (b : Bool) (q : outsideOverlap b) :
    (((inverse b q).1.1 : ℝ × ℝ), ((inverse b q).1.2 : ℝ)) =
      (BoundaryPortFlowbox.baseInverse b (BoundaryOutsideFlowbox.baseCoordinates q.1.1.1 - center b), q.1.1.2) := rfl

theorem continuous_inverse (b : Bool) : Continuous (inverse b) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (BoundaryPortFlowbox.baseHomeomorph b).symm.continuous.comp
      ((continuous_shiftedBase b).comp continuous_subtype_val)
  · exact ((continuous_snd.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _

theorem inverse_transition (b : Bool) (p : High b) :
    inverse b ⟨transition b p, transition_mem_overlap b p⟩ = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (BoundaryPortFlowbox.baseHomeomorph b).symm (shiftedBase b (transition b p)) = _
    rw [shiftedBase_transition]
    exact (BoundaryPortFlowbox.baseHomeomorph b).symm_apply_apply _
  · rfl

theorem transition_inverse (b : Bool) (q : outsideOverlap b) :
    transition b (inverse b q) = q.1 := by
  apply Subtype.ext
  apply Prod.ext
  · change baseTransition b (BoundaryPortFlowbox.baseInverse b
      (BoundaryOutsideFlowbox.baseCoordinates q.1.1.1 - center b)) = q.1.1.1
    rw [← baseTransition_symm_apply]
    exact (baseTransition b).apply_symm_apply _
  · rfl

def overlapHomeomorph (b : Bool) : High b ≃ₜ outsideOverlap b where
  toFun p := ⟨transition b p, transition_mem_overlap b p⟩
  invFun := inverse b
  left_inv := inverse_transition b
  right_inv q := Subtype.ext (transition_inverse b q)
  continuous_toFun := (continuous_transition b).subtype_mk _
  continuous_invFun := continuous_inverse b

theorem isOpenEmbedding_transition (b : Bool) : IsOpenEmbedding (transition b) :=
  (isOpen_outsideOverlap b).isOpenEmbedding_subtypeVal.comp
    (overlapHomeomorph b).isOpenEmbedding

theorem range_transition (b : Bool) : range (transition b) = outsideOverlap b := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact transition_mem_overlap b p
  · intro hq
    exact ⟨inverse b ⟨q, hq⟩, transition_inverse b ⟨q, hq⟩⟩

theorem flowboxMap_high_eq_outside (negative b : Bool) (p : High b) :
    BoundaryPortFlowbox.flowboxMap negative b p.1 = BoundaryOutsideFlowbox.flowbox negative (transition b p) := by
  apply Subtype.ext
  rw [BoundaryPortFlowbox.flowboxMap_high_val negative b p.1 p.2.le]
  change outsideInclusion negative _ = outsideInclusion negative _
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change center b + BoundaryPortFlowbox.baseMap b p.1.1 =
      BoundaryOutsideFlowbox.baseCoordinates (baseTransition b p.1.1)
    exact (baseCoordinates_baseTransition b p.1.1).symm
  · rfl

theorem flowboxMap_inverse_eq_outside (negative b : Bool) (q : outsideOverlap b) :
    BoundaryPortFlowbox.flowboxMap negative b (inverse b q).1 = BoundaryOutsideFlowbox.flowbox negative q.1 := by
  rw [flowboxMap_high_eq_outside, transition_inverse]

/-- Uniqueness holds for every outside coordinate, with both transverse
coordinates present. -/
theorem flowboxMap_high_eq_iff (negative b : Bool) (p : High b)
    (q : BoundaryOutsideFlowbox.cartesianSource) :
    BoundaryPortFlowbox.flowboxMap negative b p.1 =
        BoundaryOutsideFlowbox.flowbox negative q ↔ transition b p = q := by
  rw [flowboxMap_high_eq_outside]
  exact (BoundaryOutsideFlowbox.isOpenEmbedding_flowbox negative).injective.eq_iff

theorem image_high_eq_image_overlap (negative b : Bool) :
    BoundaryPortFlowbox.flowboxMap negative b '' highSet b =
      BoundaryOutsideFlowbox.flowbox negative '' outsideOverlap b := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨transition b ⟨p, hp⟩, transition_mem_overlap b ⟨p, hp⟩,
      (flowboxMap_high_eq_outside negative b ⟨p, hp⟩).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(inverse b ⟨q, hq⟩).1, (inverse b ⟨q, hq⟩).2,
      flowboxMap_inverse_eq_outside negative b ⟨q, hq⟩⟩

end Poincare4D.BoundaryOutsideTransition
