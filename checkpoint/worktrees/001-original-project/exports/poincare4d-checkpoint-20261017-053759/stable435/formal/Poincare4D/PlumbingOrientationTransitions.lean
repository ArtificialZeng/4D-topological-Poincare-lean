import Poincare4D.GlobalPlumbingInteriorAtlas
import Poincare4D.PlumbingPushOffLocalSigns

/-! Exact overlaps for the actual unsheared interior coordinate maps.
These statements calculate the transition maps on their full overlaps. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingInteriorCharts
open Poincare4D.GlobalPlumbingSeam Poincare4D.GlobalPlumbingInteriorAtlas

namespace Poincare4D.PlumbingOrientationTransitions

def localChange (negative b : Bool) : Ambient ≃L[ℝ] Ambient :=
  if b then KinkyPlumbing.signedSwap negative else ContinuousLinearEquiv.refl ℝ Ambient

@[simp] theorem localChange_involutive (negative b : Bool) (p : Ambient) :
    localChange negative b (localChange negative b p) = p := by
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative p

theorem det_localChange (negative b : Bool) : (localChange negative b).toLinearMap.det = 1 := by
  cases b
  · exact LinearMap.det_id
  · exact PlumbingPushOffLocalSigns.det_signedSwap negative

theorem localChart_ne_outsideInclusion (negative : Bool) (p : localSource) (q : Outside) :
    localChart negative p ≠ outsideInclusion negative q := by
  intro h
  obtain ⟨a, ha, _⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (localLift negative p) q).mp h
  apply localPorts_not_mem_localRegion negative a
  rw [ha]
  change KinkyPlumbing.closedRealization negative _ (localLift negative p) ∈ localSource
  rw [realization_localLift]
  exact p.2

theorem outsideChart_ne_localInclusion (negative : Bool) (p : outsideSource) (q : LocalPatch negative) :
    outsideChart negative p ≠ localInclusion negative q := by
  intro h
  obtain ⟨a, _, ha⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      q (outsideLift p)).mp h.symm
  apply outsidePorts_not_mem_outsideRegion a
  rw [ha]
  exact p.2

/-- The local-side overlap uses exactly the signed swap (or identity). -/
theorem local_seam_coordinates (negative b : Bool) (p : localSource) (q : GlobalPlumbingSeam.Source)
    (h : localChart negative p = seamMap negative b q) :
    (p : Ambient) = localChange negative b (q : Ambient) := by
  by_cases hq : q ∈ lowPiece
  · rw [seamMap_low negative b ⟨q, hq⟩] at h
    have he := congrArg (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius))
        ((isClosedEmbedding_localInclusion negative).injective h)
    rw [realization_localLift, tubeMap_realization] at he
    cases b <;> exact he
  · rw [seamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    exact (localChart_ne_outsideInclusion negative p _ h).elim

/-- The outside-side overlap uses exactly translation of the base complex
coordinate and leaves the entire normal complex coordinate unchanged. -/
theorem outside_seam_coordinates (negative b : Bool) (p : outsideSource) (q : GlobalPlumbingSeam.Source)
    (h : outsideChart negative p = seamMap negative b q) :
    (p : Ambient) = (q : Ambient) + (GlobalSelfPlumbing.center b, 0) := by
  by_cases hq : q ∈ lowPiece
  · rw [seamMap_low negative b ⟨q, hq⟩] at h
    exact (outsideChart_ne_localInclusion negative p _ h).elim
  · rw [seamMap_high negative b ⟨q, not_low_mem_high hq⟩] at h
    have he := (isClosedEmbedding_outsideInclusion negative).injective h
    have hp := congrArg outsideCoordinates he
    change (p : Ambient) = (GlobalSelfPlumbing.center b + (q : Ambient).1, (q : Ambient).2) at hp
    simpa [Prod.add_def, add_comm] using hp

theorem lowMap_eq_lowMap_index (negative b c : Bool) (p q : lowPiece)
    (h : lowMap negative b p = lowMap negative c q) : b = c := by
  have he := congrArg (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius))
      ((isClosedEmbedding_localInclusion negative).injective h)
  rw [tubeMap_realization, tubeMap_realization] at he
  have hp := source_base_gt_normal p.1
  have hq := source_base_gt_normal q.1
  have hpw := p.1.2.2.2
  have hqw := q.1.2.2.2
  cases b <;> cases c
  · rfl
  · have hn := congrArg (fun a : Ambient => ‖a.2‖) he
    simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist] at hn
    change ‖(p.1 : Ambient).2‖ = ‖(q.1 : Ambient).1‖ at hn
    exact ((not_lt_of_ge (hq.le.trans hn.ge)) hpw).elim
  · have hn := congrArg (fun a : Ambient => ‖a.1‖) he
    simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist] at hn
    change ‖(p.1 : Ambient).2‖ = ‖(q.1 : Ambient).1‖ at hn
    exact ((not_lt_of_ge (hq.le.trans hn.ge)) hpw).elim
  · rfl

theorem highMap_eq_highMap_index (negative b c : Bool) (p q : highPiece)
    (h : highMap negative b p = highMap negative c q) : b = c := by
  by_contra hbc
  have he := congrArg (fun a : Outside => (a.1 : Plane))
    ((isClosedEmbedding_outsideInclusion negative).injective h)
  change GlobalSelfPlumbing.center b + (p.1 : Ambient).1 =
    GlobalSelfPlumbing.center c + (q.1 : Ambient).1 at he
  have ht := dist_triangle (GlobalSelfPlumbing.center b)
    (GlobalSelfPlumbing.center b + (p.1 : Ambient).1) (GlobalSelfPlumbing.center c)
  rw [dist_center_of_ne hbc] at ht
  have hfirst : dist (GlobalSelfPlumbing.center b)
      (GlobalSelfPlumbing.center b + (p.1 : Ambient).1) = ‖(p.1 : Ambient).1‖ := by simp [dist_eq_norm]
  have hlast : dist (GlobalSelfPlumbing.center b + (p.1 : Ambient).1)
      (GlobalSelfPlumbing.center c) = ‖(q.1 : Ambient).1‖ := by rw [he]; simp [dist_eq_norm]
  rw [hfirst, hlast] at ht
  have hp := p.1.2.2.1
  have hq := q.1.2.2.1
  norm_num [portRadius, width] at hp hq
  linarith

theorem lowMap_eq_highMap_index (negative b c : Bool) (p : lowPiece) (q : highPiece)
    (h : lowMap negative b p = highMap negative c q) : b = c := by
  obtain ⟨a, ha, hq⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (tubeMap negative b (lowTube p)) (highOutside c q)).mp h
  obtain ⟨hb, _⟩ := tubeMap_eq_port negative b (lowTube p) a
    (source_base_gt_normal p.1) ha.symm
  have he := congrArg (fun a : Outside => (a.1 : Plane)) hq
  change GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) =
    GlobalSelfPlumbing.center c + (q.1 : Ambient).1 at he
  rw [hb] at he
  by_contra hbc
  have ht := dist_triangle (GlobalSelfPlumbing.center b)
    (GlobalSelfPlumbing.center b + (a.2.1 : Plane)) (GlobalSelfPlumbing.center c)
  rw [dist_center_of_ne hbc] at ht
  have hfirst : dist (GlobalSelfPlumbing.center b)
      (GlobalSelfPlumbing.center b + (a.2.1 : Plane)) = portRadius := by
    simp [dist_eq_norm, mem_sphere_zero_iff_norm.mp a.2.1.2]
  have hlast : dist (GlobalSelfPlumbing.center b + (a.2.1 : Plane))
      (GlobalSelfPlumbing.center c) = ‖(q.1 : Ambient).1‖ := by rw [he]; simp [dist_eq_norm]
  rw [hfirst, hlast] at ht
  have hqu := q.1.2.2.1
  norm_num [portRadius, width] at ht hqu
  linarith

theorem seamMap_eq_index (negative b c : Bool) (p q : GlobalPlumbingSeam.Source)
    (h : seamMap negative b p = seamMap negative c q) : b = c := by
  by_cases hp : p ∈ lowPiece <;> by_cases hq : q ∈ lowPiece
  · rw [seamMap_low negative b ⟨p, hp⟩, seamMap_low negative c ⟨q, hq⟩] at h
    exact lowMap_eq_lowMap_index negative b c _ _ h
  · rw [seamMap_low negative b ⟨p, hp⟩, seamMap_high negative c ⟨q, not_low_mem_high hq⟩] at h
    exact lowMap_eq_highMap_index negative b c _ _ h
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩, seamMap_low negative c ⟨q, hq⟩] at h
    exact (lowMap_eq_highMap_index negative c b _ _ h.symm).symm
  · rw [seamMap_high negative b ⟨p, not_low_mem_high hp⟩,
      seamMap_high negative c ⟨q, not_low_mem_high hq⟩] at h
    exact highMap_eq_highMap_index negative b c _ _ h

def transitionLinear (negative : Bool) : ChartIndex → ChartIndex → Ambient ≃L[ℝ] Ambient
  | .localPiece, .seam b => localChange negative b
  | .seam b, .localPiece => localChange negative b
  | _, _ => ContinuousLinearEquiv.refl ℝ Ambient

def transitionOffset : ChartIndex → ChartIndex → Ambient
  | .outside, .seam b => (-GlobalSelfPlumbing.center b, 0)
  | .seam b, .outside => (GlobalSelfPlumbing.center b, 0)
  | _, _ => 0

def transition (negative : Bool) (i j : ChartIndex) (p : Ambient) : Ambient :=
  transitionLinear negative i j p + transitionOffset i j

theorem det_transitionLinear (negative : Bool) (i j : ChartIndex) :
    (transitionLinear negative i j).toLinearMap.det = 1 := by
  cases i <;> cases j <;> first | exact det_localChange negative _ | exact LinearMap.det_id

/-- Every nonempty overlap in the existing full interior atlas has this
explicit affine transition. The two seam images are disjoint when their
indices differ, and local and outside chart images are disjoint. -/
theorem chartMap_overlap_transition (negative : Bool) (i j : ChartIndex)
    (p : sourceSet i) (q : sourceSet j)
    (h : chartMap negative i p = chartMap negative j q) :
    (q : Ambient) = transition negative i j (p : Ambient) := by
  cases i with
  | localPiece =>
    cases j with
    | localPiece =>
      have he := congrArg Subtype.val ((isOpenEmbedding_localChart negative).injective h)
      simpa [transition, transitionLinear, transitionOffset] using he.symm
    | outside => exact (localChart_ne_outsideInclusion negative p (outsideLift q) h).elim
    | seam b =>
      have he := congrArg (localChange negative b) (local_seam_coordinates negative b p q h)
      rw [localChange_involutive] at he
      simpa [transition, transitionLinear, transitionOffset] using he.symm
  | outside =>
    cases j with
    | localPiece => exact (outsideChart_ne_localInclusion negative p (localLift negative q) h).elim
    | outside =>
      have he := congrArg Subtype.val ((isOpenEmbedding_outsideChart negative).injective h)
      simpa [transition, transitionLinear, transitionOffset] using he.symm
    | seam b =>
      have he := outside_seam_coordinates negative b p q h
      change (q : Ambient) = (p : Ambient) + (-GlobalSelfPlumbing.center b, 0)
      rw [he]
      apply Prod.ext <;> simp
  | seam b =>
    cases j with
    | localPiece =>
      have he := local_seam_coordinates negative b q p h.symm
      simpa [transition, transitionLinear, transitionOffset] using he
    | outside =>
      have he := outside_seam_coordinates negative b q p h.symm
      exact he
    | seam c =>
      have hbc := seamMap_eq_index negative b c p q h
      subst c
      have he := congrArg Subtype.val (injective_seamMap negative b h)
      simpa [transition, transitionLinear, transitionOffset] using he.symm

theorem hasFDerivAt_transition (negative : Bool) (i j : ChartIndex) (p : Ambient) :
    HasFDerivAt (transition negative i j)
      (transitionLinear negative i j).toContinuousLinearMap p :=
  (transitionLinear negative i j).toContinuousLinearMap.hasFDerivAt.add_const (transitionOffset i j)

theorem det_fderiv_transition (negative : Bool) (i j : ChartIndex) (p : Ambient) :
    (fderiv ℝ (transition negative i j) p).toLinearMap.det = 1 := by
  rw [(hasFDerivAt_transition negative i j p).fderiv]
  exact det_transitionLinear negative i j

/-- An explicit positive-orientation compatibility certificate for every
actual interior coordinate overlap. It concerns the existing physical
coordinate atlas; no arbitrary four-manifold intersection invariant follows
from this statement alone. -/
theorem positive_actual_overlap (negative : Bool) (i j : ChartIndex)
    (p : sourceSet i) (q : sourceSet j)
    (h : chartMap negative i p = chartMap negative j q) :
    (q : Ambient) = transition negative i j (p : Ambient) ∧
      0 < (fderiv ℝ (transition negative i j) (p : Ambient)).toLinearMap.det := by
  exact ⟨chartMap_overlap_transition negative i j p q h,
    by rw [det_fderiv_transition]; norm_num⟩

end Poincare4D.PlumbingOrientationTransitions
