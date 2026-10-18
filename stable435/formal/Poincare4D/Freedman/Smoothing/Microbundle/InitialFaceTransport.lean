import Poincare4D.Freedman.Smoothing.Microbundle.FixedFaceIntervalLift
import Poincare4D.Freedman.Smoothing.Microbundle.GermEquivalenceControl

/-! Transport in an actual pulled-back family, with its time-zero face fixed. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology
open scoped ContinuousMap

variable {E A B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

private def timeZero (A : Type*) [TopologicalSpace A] : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, 0), continuous_fst.prodMk continuous_const⟩

private def timeFlip (A : Type*) [TopologicalSpace A] : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, unitInterval.symm p.2),
    continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩

private def reverseTotalHomeomorph (η : Microbundle E B T) (H : C(A × unitInterval, B)) :
    PullbackTotal η H ≃ₜ PullbackTotal η (H.comp (timeFlip A)) := by
  let f : PullbackTotal η H → PullbackTotal η (H.comp (timeFlip A)) := fun z ↦
    ⟨((z.val.1.1, unitInterval.symm z.val.1.2), z.val.2), by
      change H (z.val.1.1, unitInterval.symm (unitInterval.symm z.val.1.2)) = _
      rw [unitInterval.symm_symm]
      exact z.property⟩
  let g : PullbackTotal η (H.comp (timeFlip A)) → PullbackTotal η H := fun z ↦
    ⟨((z.val.1.1, unitInterval.symm z.val.1.2), z.val.2), z.property⟩
  refine { toFun := f
           invFun := g
           left_inv := fun z ↦ Subtype.ext
             (Prod.ext (Prod.ext rfl (unitInterval.symm_symm _)) rfl)
           right_inv := fun z ↦ Subtype.ext
             (Prod.ext (Prod.ext rfl (unitInterval.symm_symm _)) rfl)
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · exact (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (unitInterval.continuous_symm.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · exact (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (unitInterval.continuous_symm.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem exists_fixedZero_familyLift [T2Space A] [ParacompactSpace A]
    (η : Microbundle E B T) (H : C(A × unitInterval, B)) :
    ∃ L : BundleMapRepresentative (pullback η H) (pullback η H) (timeZero A),
      ∀ z ∈ L.source, z.val.1.2 = 0 → L.toFun z = z := by
  let Ξ := pullback η H
  let Ξ' := pullback η (H.comp (timeFlip A))
  let e := reverseTotalHomeomorph η H
  obtain ⟨R, hR⟩ := exists_fixedFace_intervalRetractionLift Ξ'
  have heSec (p : A × unitInterval) :
      e (Ξ.sectionMap p) = Ξ'.sectionMap (timeFlip A p) := by
    apply Subtype.ext
    change ((p.1, unitInterval.symm p.2), η.sectionMap (H p)) =
      ((p.1, unitInterval.symm p.2), η.sectionMap
        (H (p.1, unitInterval.symm (unitInterval.symm p.2))))
    rw [unitInterval.symm_symm]
  have heSec' (p : A × unitInterval) :
      e.symm (Ξ'.sectionMap p) = Ξ.sectionMap (timeFlip A p) := rfl
  let L : BundleMapRepresentative Ξ Ξ (timeZero A) :=
    { source := e ⁻¹' R.source
      open_source := R.open_source.preimage e.continuous
      section_mem_source := fun p ↦ by
        change e (Ξ.sectionMap p) ∈ R.source
        rw [heSec]
        exact R.section_mem_source _
      toFun := fun z ↦ e.symm (R.toFun (e z))
      continuousOn_toFun := e.symm.continuous.continuousOn.comp
        (R.continuousOn_toFun.comp e.continuous.continuousOn (fun _ hz ↦ hz))
        (fun _ _ ↦ mem_univ _)
      map_section := fun p ↦ by
        rw [heSec, R.map_section, heSec']
        change Ξ.sectionMap (p.1, unitInterval.symm 1) = Ξ.sectionMap (p.1, 0)
        rw [unitInterval.symm_one]
      projection_eq := fun z hz ↦ by
        have hr := R.projection_eq (e z) hz
        change (R.toFun (e z)).val.1 = (z.val.1.1, 1) at hr
        change ((R.toFun (e z)).val.1.1, unitInterval.symm (R.toFun (e z)).val.1.2) = _
        rw [hr, unitInterval.symm_one]
        rfl
      fibre_injective := fun p ↦ by
        intro z hz w hw heq
        apply e.injective
        apply R.fibre_injective (timeFlip A p) ⟨hz.1, ?_⟩ ⟨hw.1, ?_⟩
          (e.symm.injective heq)
        · change (z.val.1.1, unitInterval.symm z.val.1.2) = timeFlip A p
          rw [show z.val.1 = p from hz.2]
          rfl
        · change (w.val.1.1, unitInterval.symm w.val.1.2) = timeFlip A p
          rw [show w.val.1 = p from hw.2]
          rfl }
  refine ⟨L, ?_⟩
  intro z hz hzero
  have hone : (Ξ'.projection (e z)).2 = 1 := by
    change unitInterval.symm z.val.1.2 = 1
    rw [hzero, unitInterval.symm_zero]
  change e.symm (R.toFun (e z)) = z
  rw [hR (e z) hz hone, e.symm_apply_apply]

/-- The constant-in-time family obtained from the actual time-zero endpoint. -/
def initialFamily (H : C(A × unitInterval, B)) : C(A × unitInterval, B) :=
  ⟨fun p ↦ H (p.1, 0), H.continuous.comp (continuous_fst.prodMk continuous_const)⟩

/-- A genuine family transport from the time-zero family to the whole family.
On the entire time-zero face in its actual source it preserves the original
total-space point. No chosen endpoint-compatible equivalence is an input. -/
theorem exists_initialFace_transport [T2Space A] [ParacompactSpace A]
    (η : Microbundle E B T) (H : C(A × unitInterval, B)) :
    ∃ e : GermEquiv (pullback η (initialFamily H)) (pullback η H),
      ∀ z ∈ e.chart.source, z.val.1.2 = 0 → (e.chart z).val.2 = z.val.2 := by
  let Ξ := pullback η H
  obtain ⟨L, hL⟩ := exists_fixedZero_familyLift η H
  let i := pullbackIdentityGermEquiv Ξ
  let P : BundleMapRepresentative Ξ (pullback Ξ (timeZero A))
      (ContinuousMap.id (A × unitInterval)) :=
    (L.pullback (ContinuousMap.id _) (timeZero A) (fun _ ↦ rfl)).comp
      i.symm.toBundleMapRepresentative
  obtain ⟨G, hsource, happly⟩ := P.exists_controlled_germEquiv
  let c := pullbackCompositionGermEquiv η H (timeZero A)
  let e : GermEquiv (pullback η (initialFamily H)) Ξ := c.symm.trans G.symm
  refine ⟨e, ?_⟩
  intro z hz htime
  let w := c.chart.symm z
  have hw : w ∈ G.chart.target := hz.2
  let v := G.chart.symm w
  have hv : v ∈ G.chart.source := G.chart.map_target hw
  have hveq : G.chart v = w := G.chart.right_inv hw
  have hvL : v ∈ L.source := (hsource hv).2
  have hPv : (P.toFun v).val.2 = L.toFun v := by
    exact congrArg Prod.snd
      (L.pullback_apply (ContinuousMap.id _) (timeZero A) (fun _ ↦ rfl)
        (i.chart.symm v) hvL)
  have hLw : L.toFun v = w.val.2 := hPv.symm.trans
    (congrArg (fun x : PullbackTotal Ξ (timeZero A) ↦ x.val.2)
      ((happly v hv).symm.trans hveq))
  have hbase : v.val.1 = z.val.1 := by
    have hg := G.projection_eq v hv
    rw [hveq] at hg
    exact hg.symm
  have hvt : v.val.1.2 = 0 := (congrArg Prod.snd hbase).trans htime
  have hvw : v = w.val.2 := (hL v hvL hvt).symm.trans hLw
  change v.val.2 = z.val.2
  rw [hvw]
  rfl

end PunctureSmoothing.Microbundle
