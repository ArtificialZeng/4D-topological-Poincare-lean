import Poincare4D.ActualKinkLoop
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
A compact convex source with exactly two points identified has a genuine
marked-circle strong deformation retract. The target is arbitrary Hausdorff;
in particular this applies to a core inside the actual global plumbing
quotient, without identifying that target with a subset of Euclidean four-space.
No retraction or homotopy type is a field of the raw quotient data.
-/

noncomputable section

namespace Poincare4D.PinchedConvexCore

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {X : Type*} [TopologicalSpace X]

/-- Only an actual convex source, an actual quotient map and its exact fibers. -/
structure Data (K : Set E) (X : Type*) [TopologicalSpace X] where
  convex : Convex ℝ K
  map : C(K, X)
  surjective : Function.Surjective map
  first : K
  second : K
  first_ne_second : first ≠ second
  fiber_eq_iff : ∀ x y, map x = map y ↔
    x = y ∨ (x = first ∧ y = second) ∨ (x = second ∧ y = first)

namespace Data

variable (d : Data K X)

theorem map_first_eq_second : d.map d.first = d.map d.second :=
  (d.fiber_eq_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The actual affine segment between the two identified source points. -/
def connector : Path d.first d.second where
  toFun t := ⟨AffineMap.lineMap d.first.1 d.second.1 (t : ℝ),
    d.convex.lineMap_mem d.first.2 d.second.2 t.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by apply Subtype.ext; exact AffineMap.lineMap_apply_zero _ _
  target' := by apply Subtype.ext; exact AffineMap.lineMap_apply_one _ _

theorem connector_injective : Function.Injective d.connector := by
  intro s t hst
  apply Path.segment_injective_of_ne (a := d.first.1) (b := d.second.1)
    (fun h => d.first_ne_second (Subtype.ext h))
  exact congrArg (fun x : K => x.1) hst

def basepoint : X := d.map d.first

def doublePointLoop : Path d.basepoint d.basepoint :=
  (d.connector.map d.map.continuous).cast rfl d.map_first_eq_second

def circleLoop : C(loopCircle, X) := pathToCircle d.doublePointLoop

theorem circleLoop_interval (t : I) :
    d.circleLoop ((t : ℝ) : loopCircle) = d.map (d.connector t) :=
  pathToCircle_coe d.doublePointLoop t

theorem circleLoop_injective : Function.Injective d.circleLoop := by
  intro θ η hθη
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective η
  rw [d.circleLoop_interval, d.circleLoop_interval] at hθη
  rcases (d.fiber_eq_iff (d.connector s) (d.connector t)).mp hθη with
    heq | ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact congrArg (fun u : I => ((u : ℝ) : loopCircle)) (d.connector_injective heq)
  · have hs0 : s = 0 := d.connector_injective (hs.trans d.connector.source.symm)
    have ht1 : t = 1 := d.connector_injective (ht.trans d.connector.target.symm)
    rw [hs0, ht1]
    exact (AddCircle.coe_period (1 : ℝ)).symm
  · have hs1 : s = 1 := d.connector_injective (hs.trans d.connector.target.symm)
    have ht0 : t = 0 := d.connector_injective (ht.trans d.connector.source.symm)
    rw [hs1, ht0]
    exact AddCircle.coe_period (1 : ℝ)

variable [T2Space X]

theorem circleLoop_isClosedEmbedding : IsClosedEmbedding d.circleLoop :=
  d.circleLoop.continuous.isClosedEmbedding d.circleLoop_injective

omit [T2Space X] in
/-- Orthogonal projection onto the segment, clamped to its parameter interval. -/
theorem exists_connector_parameter :
    ∃ θ : C(K, I), θ d.first = 0 ∧ θ d.second = 1 ∧
      ∀ t, θ (d.connector t) = t := by
  let v : E := d.second.1 - d.first.1
  let δ : ℝ := inner ℝ v v
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => d.first_ne_second (Subtype.ext h.symm))
  have hδ : δ ≠ 0 := inner_self_ne_zero.mpr hv
  let g : C(K, ℝ) :=
    ⟨fun x => inner ℝ v (x.1 - d.first.1) / δ, by fun_prop⟩
  let θ : C(K, I) := ⟨Set.projIcc 0 1 zero_le_one ∘ g,
    continuous_projIcc.comp g.continuous⟩
  have hθ (t : I) : θ (d.connector t) = t := by
    have hline : AffineMap.lineMap d.first.1 d.second.1 (t : ℝ) - d.first.1 =
        (t : ℝ) • v := by
      simp only [AffineMap.lineMap_apply_module, v]
      module
    have hg : g (d.connector t) = (t : ℝ) := by
      change inner ℝ v (AffineMap.lineMap d.first.1 d.second.1 (t : ℝ) - d.first.1) / δ = _
      rw [hline, inner_smul_right]
      exact mul_div_cancel_right₀ (t : ℝ) hδ
    change Set.projIcc 0 1 zero_le_one (g (d.connector t)) = t
    rw [hg]
    exact Set.projIcc_of_mem zero_le_one t.2
  refine ⟨θ, ?_, ?_, hθ⟩
  · simpa only [d.connector.source] using hθ 0
  · simpa only [d.connector.target] using hθ 1

variable [CompactSpace K]

private def representative (y : X) : K := (d.surjective y).choose

omit [T2Space X] [CompactSpace K] in
private theorem representative_spec (y : X) :
    d.map (representative d y) = y := (d.surjective y).choose_spec

private theorem map_quotient : IsQuotientMap d.map :=
  IsQuotientMap.of_surjective_continuous d.surjective d.map.continuous

/-- The actual straight-line disk contraction descends to a retraction onto
the marked circle, with an actual homotopy fixing the whole marked circle. -/
theorem exists_circle_strong_retraction :
    ∃ r : C(X, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      ∃ H : (ContinuousMap.id X).Homotopy (d.circleLoop.comp r),
        ∀ t z, H (t, d.circleLoop z) = d.circleLoop z := by
  obtain ⟨θ, hθa, hθb, hθseg⟩ := exists_connector_parameter d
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
  have hrcont : Continuous rFun := (map_quotient d).continuous_iff.mpr (by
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
  have hHcont : Continuous HFun := (map_quotient d).continuous_lift_prod_right (by
    have heq : (fun p : I × K => HFun (p.1, d.map p.2)) = d.map ∘ B :=
      funext fun p => hH p.1 p.2
    rw [heq]
    exact d.map.continuous.comp hBcont)
  let H : (ContinuousMap.id X).Homotopy (d.circleLoop.comp r) := {
    toFun := HFun
    continuous_toFun := hHcont
    map_zero_left := by
      intro y
      obtain ⟨x, rfl⟩ := (map_quotient d).surjective y
      rw [hH]
      change d.map (B (0, x)) = d.map x
      congr 1
      apply Subtype.ext
      exact AffineMap.lineMap_apply_zero _ _
    map_one_left := by
      intro y
      obtain ⟨x, rfl⟩ := (map_quotient d).surjective y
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
theorem exists_circle_retraction :
    ∃ r : C(X, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      (d.circleLoop.comp r).Homotopic (ContinuousMap.id X) := by
  obtain ⟨r, hr, H, _⟩ := exists_circle_strong_retraction d
  exact ⟨r, hr, ⟨H.symm⟩⟩

/-- An actual circle homotopy equivalence, with inverse exactly the marked
double-point circle map of this quotient. -/
def homotopyEquivCircle : X ≃ₕ loopCircle where
  toFun := (exists_circle_retraction d).choose
  invFun := d.circleLoop
  left_inv := (exists_circle_retraction d).choose_spec.2
  right_inv := by
    have heq : ((exists_circle_retraction d).choose).comp d.circleLoop =
        ContinuousMap.id loopCircle := ContinuousMap.ext (exists_circle_retraction d).choose_spec.1
    rw [heq]

/-- Filling the actual marked circle suffices to nullhomotope a map of the
entire singular core image. There is no assumed generation or nullity field. -/
theorem nullhomotopic_of_circle_comp {Y : Type*} [TopologicalSpace Y]
    (F : C(X, Y)) (h : (F.comp d.circleLoop).Nullhomotopic) : F.Nullhomotopic := by
  obtain ⟨r, _, hleft⟩ := exists_circle_retraction d
  obtain ⟨y, hnull⟩ := h.comp_left r
  refine ⟨y, ?_⟩
  have hequiv := (ContinuousMap.Homotopic.refl F).comp hleft
  have hsame : F.comp (ContinuousMap.id X) = F := by ext; rfl
  rw [hsame] at hequiv
  exact hequiv.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hnull)

end Data
end Poincare4D.PinchedConvexCore
