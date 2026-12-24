import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives

noncomputable section

/-! A base map lifts in a trivial microbundle germ after an actual shrinking of
its representative source. The chart target is only a neighbourhood of the
section; it is never assumed to be the whole product. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology

variable {E B T : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace T]
  {ξ : Microbundle E B T}

/-- Lift a continuous base map through a trivialization of the germ. The source
ensures that the changed base coordinate and the original fibre coordinate
really lie in the target of the partial chart. -/
def GermEquiv.liftBaseMap (g : GermEquiv ξ (trivial E B)) (r : C(B, B)) :
    BundleMapRepresentative ξ ξ r := by
  let q : T → B × E := fun x ↦ (r (ξ.projection x), (g.chart x).2)
  have hq : ContinuousOn q g.chart.source :=
    (r.continuous.comp ξ.projection.continuous).continuousOn.prodMk
      (continuous_snd.comp_continuousOn g.chart.continuousOn)
  refine
    { source := g.chart.source ∩ q ⁻¹' g.chart.target
      open_source := hq.isOpen_inter_preimage g.chart.open_source g.chart.open_target
      section_mem_source := ?_
      toFun := g.chart.symm ∘ q
      continuousOn_toFun := g.chart.continuousOn_symm.comp
        (hq.mono inter_subset_left) (fun _ hx ↦ hx.2)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro b
    refine ⟨g.section_mem_source b, ?_⟩
    change (r (ξ.projection (ξ.sectionMap b)), (g.chart (ξ.sectionMap b)).2) ∈ g.chart.target
    simpa only [ξ.projection_section, g.map_section, trivial, ContinuousMap.coe_mk] using g.section_mem_target (r b)
  · intro b
    change g.chart.symm (r (ξ.projection (ξ.sectionMap b)),
      (g.chart (ξ.sectionMap b)).2) = ξ.sectionMap (r b)
    simpa only [ξ.projection_section, g.map_section, trivial, GermEquiv.symm, ContinuousMap.coe_mk] using g.symm.map_section (r b)
  · intro x hx
    exact g.symm.projection_eq (q x) hx.2
  · intro b x hx y hy he
    have hxy : q x = q y := by
      rw [← g.chart.right_inv hx.1.2, ← g.chart.right_inv hy.1.2]
      exact congrArg g.chart he
    apply g.chart.injOn hx.1.1 hy.1.1
    apply Prod.ext
    · have hpx : (g.chart x).1 = ξ.projection x := g.projection_eq x hx.1.1
      have hpy : (g.chart y).1 = ξ.projection y := g.projection_eq y hy.1.1
      exact hpx.trans ((show ξ.projection x = b from hx.2).trans
        ((show ξ.projection y = b from hy.2).symm.trans hpy.symm))
    · simpa only [q] using congrArg (fun p : B × E ↦ p.2) hxy

@[simp] theorem GermEquiv.liftBaseMap_source
    (g : GermEquiv ξ (trivial E B)) (r : C(B, B)) :
    (g.liftBaseMap r).source = g.chart.source ∩
      {x | (r (ξ.projection x), (g.chart x).2) ∈ g.chart.target} := rfl

@[simp] theorem GermEquiv.liftBaseMap_apply
    (g : GermEquiv ξ (trivial E B)) (r : C(B, B)) (x : T) :
    (g.liftBaseMap r).toFun x =
      g.chart.symm (r (ξ.projection x), (g.chart x).2) := rfl

/-- A fixed base point does not force any further shrinking beyond the original
chart source. -/
theorem GermEquiv.liftBaseMap_mem_source_of_fixed
    (g : GermEquiv ξ (trivial E B)) (r : C(B, B)) {x : T}
    (hx : x ∈ g.chart.source) (hr : r (ξ.projection x) = ξ.projection x) :
    x ∈ (g.liftBaseMap r).source := by
  refine ⟨hx, ?_⟩
  have hpx : (g.chart x).1 = ξ.projection x := g.projection_eq x hx
  have hq : (r (ξ.projection x), (g.chart x).2) = g.chart x :=
    Prod.ext (hr.trans hpx.symm) rfl
  change (r (ξ.projection x), (g.chart x).2) ∈ g.chart.target
  rw [hq]
  exact g.chart.map_source hx

/-- The lifted representative fixes every point in its source whose base is fixed.
This is a pointwise equality of actual maps, not just an equality of germs. -/
theorem GermEquiv.liftBaseMap_eq_self
    (g : GermEquiv ξ (trivial E B)) (r : C(B, B)) {x : T}
    (hx : x ∈ (g.liftBaseMap r).source)
    (hr : r (ξ.projection x) = ξ.projection x) :
    (g.liftBaseMap r).toFun x = x := by
  have hpx : (g.chart x).1 = ξ.projection x := g.projection_eq x hx.1
  have hq : (r (ξ.projection x), (g.chart x).2) = g.chart x :=
    Prod.ext (hr.trans hpx.symm) rfl
  rw [g.liftBaseMap_apply r x, hq]
  exact g.chart.left_inv hx.1

end PunctureSmoothing.Microbundle
