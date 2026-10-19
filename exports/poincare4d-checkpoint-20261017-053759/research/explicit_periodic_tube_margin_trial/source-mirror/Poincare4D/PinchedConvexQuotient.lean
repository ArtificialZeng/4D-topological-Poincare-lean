import Poincare4D.PinchedConvexCore

/-!
The pinched convex-source circle deformation for an actual quotient map,
without any compactness assumption on the convex source. This supports the
open core inside the actual four-dimensional interior. Quotient topology is
an explicit input which geometric applications must establish separately.
-/

noncomputable section

namespace Poincare4D.PinchedConvexQuotient

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open PinchedConvexCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {X : Type*} [TopologicalSpace X]
variable (d : Data K X)

private def representative (y : X) : K := (d.surjective y).choose

private theorem representative_spec (y : X) :
    d.map (representative d y) = y := (d.surjective y).choose_spec

/-- The actual straight-line disk contraction descends to a retraction onto
the marked circle, with an actual homotopy fixing the whole marked circle. -/
theorem exists_circle_strong_retraction (hq : IsQuotientMap d.map) :
    ∃ r : C(X, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      ∃ H : (ContinuousMap.id X).Homotopy (d.circleLoop.comp r),
        ∀ t z, H (t, d.circleLoop z) = d.circleLoop z := by
  obtain ⟨θ, hθa, hθb, hθseg⟩ := d.exists_connector_parameter
  let c : C(K, loopCircle) :=
    ⟨fun x => ((θ x : ℝ) : loopCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp θ.continuous)⟩
  have hc (x y : K) (h : d.map x = d.map y) : c x = c y := by
    have hf : d.map x = d.map y := h
    rcases (d.fiber_eq_iff x y).mp hf with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · change ((θ d.first : ℝ) : loopCircle) = ((θ d.second : ℝ) : loopCircle)
      rw [hθa, hθb]
      exact (AddCircle.coe_period (1 : ℝ)).symm
    · change ((θ d.second : ℝ) : loopCircle) = ((θ d.first : ℝ) : loopCircle)
      rw [hθa, hθb]
      exact AddCircle.coe_period (1 : ℝ)
  let rFun : X → loopCircle := fun y => c (representative d y)
  have hr (x : K) : rFun (d.map x) = c x :=
    hc _ _ (representative_spec d (d.map x))
  have hrcont : Continuous rFun := hq.continuous_iff.mpr (by
    have heq : rFun ∘ d.map = c := funext hr
    rw [heq]
    exact c.continuous)
  let r : C(X, loopCircle) := ⟨rFun, hrcont⟩
  have hright (z : loopCircle) : r (d.circleLoop z) = z := by
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
    rw [d.circleLoop_interval]
    change rFun (d.map (d.connector t)) = _
    rw [hr]
    change ((θ (d.connector t) : ℝ) : loopCircle) = _
    rw [hθseg]
  let R : C(K, K) := d.connector.toContinuousMap.comp θ
  have hRa : R d.first = d.first := by change d.connector (θ d.first) = _; rw [hθa]; exact d.connector.source
  have hRb : R d.second = d.second := by change d.connector (θ d.second) = _; rw [hθb]; exact d.connector.target
  let B : I × K → K := fun p =>
    ⟨AffineMap.lineMap p.2.1 (R p.2).1 (p.1 : ℝ),
      d.convex.lineMap_mem p.2.2 (R p.2).2 p.1.2⟩
  have hBcont : Continuous B := by
    dsimp only [B]
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (R.continuous.comp continuous_snd)))
  have hBa (t : I) : B (t, d.first) = d.first := by
    apply Subtype.ext
    change AffineMap.lineMap d.first.1 (R d.first).1 (t : ℝ) = d.first.1
    rw [hRa, AffineMap.lineMap_same]
    rfl
  have hBb (t : I) : B (t, d.second) = d.second := by
    apply Subtype.ext
    change AffineMap.lineMap d.second.1 (R d.second).1 (t : ℝ) = d.second.1
    rw [hRb, AffineMap.lineMap_same]
    rfl
  have hBfiber (t : I) (x y : K) (h : d.map x = d.map y) :
      d.map (B (t, x)) = d.map (B (t, y)) := by
    rcases (d.fiber_eq_iff x y).mp h with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [hBa, hBb]; exact d.map_first_eq_second
    · rw [hBb, hBa]; exact d.map_first_eq_second.symm
  let HFun : I × X → X := fun p => d.map (B (p.1, representative d p.2))
  have hH (t : I) (x : K) : HFun (t, d.map x) = d.map (B (t, x)) :=
    hBfiber t _ _ (representative_spec d (d.map x))
  have hHcont : Continuous HFun := hq.continuous_lift_prod_right (by
    have heq : (fun p : I × K => HFun (p.1, d.map p.2)) = d.map ∘ B :=
      funext fun p => hH p.1 p.2
    rw [heq]
    exact d.map.continuous.comp hBcont)
  let H : (ContinuousMap.id X).Homotopy (d.circleLoop.comp r) := {
    toFun := HFun
    continuous_toFun := hHcont
    map_zero_left := by
      intro y
      obtain ⟨x, rfl⟩ := hq.surjective y
      rw [hH]
      change d.map (B (0, x)) = d.map x
      congr 1
      apply Subtype.ext
      exact AffineMap.lineMap_apply_zero _ _
    map_one_left := by
      intro y
      obtain ⟨x, rfl⟩ := hq.surjective y
      rw [hH]
      change d.map (B (1, x)) = d.circleLoop (rFun (d.map x))
      rw [hr]
      change d.map (B (1, x)) = d.circleLoop ((θ x : ℝ) : loopCircle)
      rw [d.circleLoop_interval]
      congr 1
      apply Subtype.ext
      exact AffineMap.lineMap_apply_one _ _
  }
  refine ⟨r, hright, H, ?_⟩
  intro t z
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective z
  change HFun (t, d.circleLoop ((s : ℝ) : loopCircle)) = _
  rw [d.circleLoop_interval, hH]
  congr 1
  apply Subtype.ext
  change AffineMap.lineMap (d.connector s).1 (R (d.connector s)).1 (t : ℝ) = _
  have hR : R (d.connector s) = d.connector s := by
    change d.connector (θ (d.connector s)) = _
    rw [hθseg]
  rw [hR, AffineMap.lineMap_same]
  rfl

/-- The actual marked circle has a continuous left inverse, and its composite
with that inverse is homotopic to the identity of the actual disk image. -/
theorem exists_circle_retraction (hq : IsQuotientMap d.map) :
    ∃ r : C(X, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      (d.circleLoop.comp r).Homotopic (ContinuousMap.id X) := by
  obtain ⟨r, hr, H, _⟩ := exists_circle_strong_retraction d hq
  exact ⟨r, hr, ⟨H.symm⟩⟩

/-- An actual circle homotopy equivalence, with inverse exactly the marked
double-point circle map of this quotient. -/
def homotopyEquivCircle (hq : IsQuotientMap d.map) : X ≃ₕ loopCircle where
  toFun := (exists_circle_retraction d hq).choose
  invFun := d.circleLoop
  left_inv := (exists_circle_retraction d hq).choose_spec.2
  right_inv := by
    have heq : ((exists_circle_retraction d hq).choose).comp d.circleLoop =
        ContinuousMap.id loopCircle := ContinuousMap.ext (exists_circle_retraction d hq).choose_spec.1
    rw [heq]

/-- Filling the actual marked circle suffices to nullhomotope a map of the
entire singular core image. There is no assumed generation or nullity field. -/
theorem nullhomotopic_of_circle_comp (hq : IsQuotientMap d.map) {Y : Type*} [TopologicalSpace Y]
    (F : C(X, Y)) (h : (F.comp d.circleLoop).Nullhomotopic) : F.Nullhomotopic := by
  obtain ⟨r, _, hleft⟩ := exists_circle_retraction d hq
  obtain ⟨y, hnull⟩ := h.comp_left r
  refine ⟨y, ?_⟩
  have hequiv := (ContinuousMap.Homotopic.refl F).comp hleft
  have hsame : F.comp (ContinuousMap.id X) = F := by ext; rfl
  rw [hsame] at hequiv
  exact hequiv.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hnull)

end Poincare4D.PinchedConvexQuotient
