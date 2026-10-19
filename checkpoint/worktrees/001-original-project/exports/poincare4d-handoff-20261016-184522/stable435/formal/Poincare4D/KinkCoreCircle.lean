import Poincare4D.ActualKinkLoop
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Equiv

/-!
The actual one-double-point disk image has the homotopy type of its marked
double-point circle. An explicit clamped affine disk coordinate and a straight
line homotopy descend through the actual compact Hausdorff quotient. Filling
the marked circle therefore kills the entire old core, not just one class.
These are singular core spaces, not four-dimensional handle neighborhoods.
-/

noncomputable section

namespace Poincare4D.KinkCoreCircle

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualKinkLoop

variable (d : CoreData)

/-- A clamped affine coordinate along the actual connector. Its construction
uses a coordinate on which the two distinct source points differ. -/
theorem exists_connector_parameter :
    ∃ θ : C(Disk 2, I), θ d.first = 0 ∧ θ d.second = 1 ∧
      ∀ t, θ (d.connector t) = t := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, d.first.1 i ≠ d.second.1 i := by
    by_contra h
    apply d.first_ne_second
    apply Subtype.ext
    ext i
    exact not_not.mp (not_exists.mp h i)
  let δ : ℝ := d.second.1 i - d.first.1 i
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hi.symm
  let g : C(Disk 2, ℝ) :=
    ⟨fun x => (x.1 i - d.first.1 i) / δ, by fun_prop⟩
  let θ : C(Disk 2, I) := ⟨Set.projIcc 0 1 zero_le_one ∘ g,
    continuous_projIcc.comp g.continuous⟩
  have hθ (t : I) : θ (d.connector t) = t := by
    have hg : g (d.connector t) = (t : ℝ) := by
      change (((AffineMap.lineMap d.first.1 d.second.1 (t : ℝ)) i - d.first.1 i) / δ) = _
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      apply (div_eq_iff hδ).mpr
      dsimp only [δ]
      ring
    change Set.projIcc 0 1 zero_le_one (g (d.connector t)) = t
    rw [hg]
    exact Set.projIcc_of_mem zero_le_one t.2
  refine ⟨θ, ?_, ?_, hθ⟩
  · simpa only [d.connector.source] using hθ 0
  · simpa only [d.connector.target] using hθ 1

private def representative (y : d.Image) : Disk 2 := y.property.choose

private theorem representative_spec (y : d.Image) :
    d.imageCore (representative d y) = y := by
  apply Subtype.ext
  exact y.property.choose_spec

private theorem imageCore_quotient : IsQuotientMap d.imageCore := by
  apply d.imageCore.continuous.isClosedMap.isQuotientMap d.imageCore.continuous
  intro y
  exact ⟨representative d y, representative_spec d y⟩

/-- The actual straight-line disk contraction descends to a retraction onto
the marked circle, with an actual homotopy fixing the whole marked circle. -/
theorem exists_circle_strong_retraction :
    ∃ r : C(d.Image, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      ∃ H : (ContinuousMap.id d.Image).Homotopy (d.circleLoop.comp r),
        ∀ t z, H (t, d.circleLoop z) = d.circleLoop z := by
  obtain ⟨θ, hθa, hθb, hθseg⟩ := exists_connector_parameter d
  let c : C(Disk 2, loopCircle) :=
    ⟨fun x => ((θ x : ℝ) : loopCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp θ.continuous)⟩
  have hc (x y : Disk 2) (h : d.imageCore x = d.imageCore y) : c x = c y := by
    have hf : d.map x = d.map y := congrArg Subtype.val h
    rcases (d.fiber_eq_iff x y).mp hf with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · change ((θ d.first : ℝ) : loopCircle) = ((θ d.second : ℝ) : loopCircle)
      rw [hθa, hθb]
      exact (AddCircle.coe_period (1 : ℝ)).symm
    · change ((θ d.second : ℝ) : loopCircle) = ((θ d.first : ℝ) : loopCircle)
      rw [hθa, hθb]
      exact AddCircle.coe_period (1 : ℝ)
  let rFun : d.Image → loopCircle := fun y => c (representative d y)
  have hr (x : Disk 2) : rFun (d.imageCore x) = c x :=
    hc _ _ (representative_spec d (d.imageCore x))
  have hrcont : Continuous rFun := (imageCore_quotient d).continuous_iff.mpr (by
    have heq : rFun ∘ d.imageCore = c := funext hr
    rw [heq]
    exact c.continuous)
  let r : C(d.Image, loopCircle) := ⟨rFun, hrcont⟩
  have hright (z : loopCircle) : r (d.circleLoop z) = z := by
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
    rw [d.circleLoop_interval]
    change rFun (d.imageCore (d.connector t)) = _
    rw [hr]
    change ((θ (d.connector t) : ℝ) : loopCircle) = _
    rw [hθseg]
  let R : C(Disk 2, Disk 2) := d.connector.toContinuousMap.comp θ
  have hRa : R d.first = d.first := by change d.connector (θ d.first) = _; rw [hθa]; exact d.connector.source
  have hRb : R d.second = d.second := by change d.connector (θ d.second) = _; rw [hθb]; exact d.connector.target
  let B : I × Disk 2 → Disk 2 := fun p =>
    ⟨AffineMap.lineMap p.2.1 (R p.2).1 (p.1 : ℝ),
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).lineMap_mem p.2.2 (R p.2).2 p.1.2⟩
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
  have hBfiber (t : I) (x y : Disk 2) (h : d.imageCore x = d.imageCore y) :
      d.imageCore (B (t, x)) = d.imageCore (B (t, y)) := by
    rcases (d.fiber_eq_iff x y).mp (congrArg Subtype.val h) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [hBa, hBb]; exact d.imageCore_first_eq_second
    · rw [hBb, hBa]; exact d.imageCore_first_eq_second.symm
  let HFun : I × d.Image → d.Image := fun p => d.imageCore (B (p.1, representative d p.2))
  have hH (t : I) (x : Disk 2) : HFun (t, d.imageCore x) = d.imageCore (B (t, x)) :=
    hBfiber t _ _ (representative_spec d (d.imageCore x))
  have hHcont : Continuous HFun := (imageCore_quotient d).continuous_lift_prod_right (by
    have heq : (fun p : I × Disk 2 => HFun (p.1, d.imageCore p.2)) = d.imageCore ∘ B :=
      funext fun p => hH p.1 p.2
    rw [heq]
    exact d.imageCore.continuous.comp hBcont)
  let H : (ContinuousMap.id d.Image).Homotopy (d.circleLoop.comp r) := {
    toFun := HFun
    continuous_toFun := hHcont
    map_zero_left := by
      intro y
      obtain ⟨x, rfl⟩ := (imageCore_quotient d).surjective y
      rw [hH]
      change d.imageCore (B (0, x)) = d.imageCore x
      congr 1
      apply Subtype.ext
      exact AffineMap.lineMap_apply_zero _ _
    map_one_left := by
      intro y
      obtain ⟨x, rfl⟩ := (imageCore_quotient d).surjective y
      rw [hH]
      change d.imageCore (B (1, x)) = d.circleLoop (rFun (d.imageCore x))
      rw [hr]
      change d.imageCore (B (1, x)) = d.circleLoop ((θ x : ℝ) : loopCircle)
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
    ∃ r : C(d.Image, loopCircle),
      (∀ z, r (d.circleLoop z) = z) ∧
      (d.circleLoop.comp r).Homotopic (ContinuousMap.id d.Image) := by
  obtain ⟨r, hr, H, _⟩ := exists_circle_strong_retraction d
  exact ⟨r, hr, ⟨H.symm⟩⟩

/-- An actual circle homotopy equivalence, with inverse exactly the marked
double-point circle map of `ActualKinkLoop`. -/
def homotopyEquivCircle : d.Image ≃ₕ loopCircle where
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
    (F : C(d.Image, Y)) (h : (F.comp d.circleLoop).Nullhomotopic) : F.Nullhomotopic := by
  obtain ⟨r, _, hleft⟩ := exists_circle_retraction d
  obtain ⟨y, hnull⟩ := h.comp_left r
  refine ⟨y, ?_⟩
  have hequiv := (ContinuousMap.Homotopic.refl F).comp hleft
  have hsame : F.comp (ContinuousMap.id d.Image) = F := by ext; rfl
  rw [hsame] at hequiv
  exact hequiv.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hnull)

/-- In the actual child adjunction, the whole old singular core inclusion is
nullhomotopic, not just its single displayed double-point loop. -/
theorem oldInclusion_nullhomotopic : d.oldInclusion.Nullhomotopic := by
  apply nullhomotopic_of_circle_comp d d.oldInclusion
  let j : C(loopCircle, CellBoundary 2) :=
    ⟨ActualKinkLoop.boundaryCircle.symm, ActualKinkLoop.boundaryCircle.symm.continuous⟩
  have h := d.attached_doublePointLoop_nullhomotopic.comp_left j
  have heq : (d.oldInclusion.comp d.boundaryLoop).comp j = d.oldInclusion.comp d.circleLoop := by
    ext z
    change d.oldInclusion (d.circleLoop (ActualKinkLoop.boundaryCircle
      (ActualKinkLoop.boundaryCircle.symm z))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  rwa [heq] at h

/-- Every actual fundamental-group class of the old core is killed by the
actual old inclusion into the next child adjunction. -/
theorem next_kills_all_classes (x : d.Image) (g : FundamentalGroup d.Image x) :
    FundamentalGroup.map d.oldInclusion x g = 1 :=
  fundamentalGroup_map_eq_one_of_nullhomotopic d.oldInclusion (oldInclusion_nullhomotopic d) x g

end Poincare4D.KinkCoreCircle
