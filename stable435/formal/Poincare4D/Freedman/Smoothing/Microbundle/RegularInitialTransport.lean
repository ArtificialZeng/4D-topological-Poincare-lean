import Poincare4D.Freedman.Smoothing.Microbundle.RegularIntervalLift
import Poincare4D.Freedman.Smoothing.Microbundle.InitialFaceHomotopyLift
import Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse

/-! Regular time-zero transport for the literal pullback of the original microbundle.
Closed sets of constant base paths preserve the original physical point. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology
open scoped ContinuousMap

variable {E A B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

private def regularTimeZero (A : Type*) [TopologicalSpace A] : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, 0), continuous_fst.prodMk continuous_const⟩

private def regularTimeFlip (A : Type*) [TopologicalSpace A] : C(A × unitInterval, A × unitInterval) :=
  ⟨fun p ↦ (p.1, unitInterval.symm p.2),
    continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)⟩

private def regularReverseTotalHomeomorph (η : Microbundle E B T) (H : C(A × unitInterval, B)) :
    PullbackTotal η H ≃ₜ PullbackTotal η (H.comp (regularTimeFlip A)) := by
  let f : PullbackTotal η H → PullbackTotal η (H.comp (regularTimeFlip A)) := fun z ↦
    ⟨((z.val.1.1, unitInterval.symm z.val.1.2), z.val.2), by
      change H (z.val.1.1, unitInterval.symm (unitInterval.symm z.val.1.2)) = _
      rw [unitInterval.symm_symm]
      exact z.property⟩
  let g : PullbackTotal η (H.comp (regularTimeFlip A)) → PullbackTotal η H := fun z ↦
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

private theorem exists_regular_fixedZero_familyLift [T2Space A] [ParacompactSpace A]
    (η : Microbundle E B T) (H : C(A × unitInterval, B))
    (Z : Set A) (hZ : IsClosed Z)
    (hconstant : ∀ a ∈ Z, ∀ t : unitInterval, H (a, t) = H (a, 0)) :
    ∃ L : BundleMapRepresentative (pullback η H) (pullback η H) (regularTimeZero A),
      (∀ z ∈ L.source, z.val.1.2 = 0 → L.toFun z = z) ∧
      ∀ z ∈ L.source, z.val.1.1 ∈ Z → (L.toFun z).val.2 = z.val.2 := by
  let Ξ := pullback η H
  let Ξ' := pullback η (H.comp (regularTimeFlip A))
  let e := regularReverseTotalHomeomorph η H
  obtain ⟨R, hR, hphysical⟩ := exists_regular_fixedFace_intervalLift η
    (H.comp (regularTimeFlip A)) Z hZ (fun a ha t ↦
      (hconstant a ha _).trans (hconstant a ha _).symm)
  have heSec (p : A × unitInterval) :
      e (Ξ.sectionMap p) = Ξ'.sectionMap (regularTimeFlip A p) := by
    apply Subtype.ext
    change ((p.1, unitInterval.symm p.2), η.sectionMap (H p)) =
      ((p.1, unitInterval.symm p.2), η.sectionMap
        (H (p.1, unitInterval.symm (unitInterval.symm p.2))))
    rw [unitInterval.symm_symm]
  have heSec' (p : A × unitInterval) :
      e.symm (Ξ'.sectionMap p) = Ξ.sectionMap (regularTimeFlip A p) := rfl
  let L : BundleMapRepresentative Ξ Ξ (regularTimeZero A) :=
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
        apply R.fibre_injective (regularTimeFlip A p) ⟨hz.1, ?_⟩ ⟨hw.1, ?_⟩
          (e.symm.injective heq)
        · change (z.val.1.1, unitInterval.symm z.val.1.2) = regularTimeFlip A p
          rw [show z.val.1 = p from hz.2]
          rfl
        · change (w.val.1.1, unitInterval.symm w.val.1.2) = regularTimeFlip A p
          rw [show w.val.1 = p from hw.2]
          rfl }
  refine ⟨L, ?_, ?_⟩
  · intro z hz hzero
    have hone : (Ξ'.projection (e z)).2 = 1 := by
      change unitInterval.symm z.val.1.2 = 1
      rw [hzero, unitInterval.symm_zero]
    change e.symm (R.toFun (e z)) = z
    rw [hR (e z) hz hone, e.symm_apply_apply]

  · intro z hz hzZ
    exact hphysical (e z) hz hzZ

/-- The initial-family equivalence is produced from a regular actual lift.
It preserves the original physical point on its whole time-zero source and
on every closed set of constant base paths. No initial equivalence is input. -/
theorem exists_regular_initialFace_transport [T2Space A] [ParacompactSpace A]
    (η : Microbundle E B T) (H : C(A × unitInterval, B))
    (Z : Set A) (hZ : IsClosed Z)
    (hconstant : ∀ a ∈ Z, ∀ t : unitInterval, H (a, t) = H (a, 0)) :
    ∃ e : GermEquiv (pullback η (initialFamily H)) (pullback η H),
      (∀ z ∈ e.chart.source, z.val.1.2 = 0 → (e.chart z).val.2 = z.val.2) ∧
      ∀ z ∈ e.chart.source, z.val.1.1 ∈ Z → (e.chart z).val.2 = z.val.2 := by
  let Ξ := pullback η H
  obtain ⟨L, hL, hphysical⟩ := exists_regular_fixedZero_familyLift η H Z hZ hconstant
  let i := pullbackIdentityGermEquiv Ξ
  let P : BundleMapRepresentative Ξ (pullback Ξ (regularTimeZero A))
      (ContinuousMap.id (A × unitInterval)) :=
    (L.pullback (ContinuousMap.id _) (regularTimeZero A) (fun _ ↦ rfl)).comp
      i.symm.toBundleMapRepresentative
  obtain ⟨G, hsource, happly⟩ := P.exists_controlled_germEquiv
  let c := pullbackCompositionGermEquiv η H (regularTimeZero A)
  let e : GermEquiv (pullback η (initialFamily H)) Ξ := c.symm.trans G.symm
  have hgraph (z : PullbackTotal η (initialFamily H)) (hz : z ∈ e.chart.source) :
      let w := c.chart.symm z
      let v := G.chart.symm w
      v ∈ L.source ∧ v.val.1 = z.val.1 ∧ L.toFun v = w.val.2 := by
    dsimp only
    let w := c.chart.symm z
    have hw : w ∈ G.chart.target := hz.2
    let v := G.chart.symm w
    have hv : v ∈ G.chart.source := G.chart.map_target hw
    have hveq : G.chart v = w := G.chart.right_inv hw
    have hvL : v ∈ L.source := (hsource hv).2
    have hPv : (P.toFun v).val.2 = L.toFun v :=
      congrArg Prod.snd (L.pullback_apply (ContinuousMap.id _) (regularTimeZero A)
        (fun _ ↦ rfl) (i.chart.symm v) hvL)
    have hLw : L.toFun v = w.val.2 := hPv.symm.trans
      (congrArg (fun x : PullbackTotal Ξ (regularTimeZero A) ↦ x.val.2)
        ((happly v hv).symm.trans hveq))
    have hbase : v.val.1 = z.val.1 := by
      have hg := G.projection_eq v hv
      rw [hveq] at hg
      exact hg.symm
    exact ⟨hvL, hbase, hLw⟩
  refine ⟨e, ?_, ?_⟩
  · intro z hz htime
    obtain ⟨hvL, hbase, hLw⟩ := hgraph z hz
    let w := c.chart.symm z
    let v := G.chart.symm w
    have hvt : v.val.1.2 = 0 := (congrArg Prod.snd hbase).trans htime
    have hvw : v = w.val.2 := (hL v hvL hvt).symm.trans hLw
    change v.val.2 = z.val.2
    rw [hvw]
    rfl
  · intro z hz hzZ
    obtain ⟨hvL, hbase, hLw⟩ := hgraph z hz
    let w := c.chart.symm z
    let v := G.chart.symm w
    have hvZ : v.val.1.1 ∈ Z := (congrArg Prod.fst hbase).symm ▸ hzZ
    change v.val.2 = z.val.2
    exact (hphysical v hvL hvZ).symm.trans
      (congrArg (fun y : PullbackTotal η H ↦ y.val.2) hLw)

/-- Lift the same actual base homotopy from a given initial representative.
If that homotopy is constant on a closed set Z, the produced map retains the
initial physical value on Z at every point of its actual source, all times.
Initial agreement also holds on a genuine common whole-section neighbourhood. -/
theorem exists_closed_stationary_homotopyLift [T2Space A] [ParacompactSpace A]
    {T₀ : Type*} [TopologicalSpace T₀]
    (ξ : Microbundle E A T₀) (η : Microbundle E B T)
    (H : C(A × unitInterval, B)) (f₀ : C(A, B))
    (h₀ : ∀ a, H (a, 0) = f₀ a) (F₀ : BundleMapRepresentative ξ η f₀)
    (Z : Set A) (hZ : IsClosed Z)
    (hconstant : ∀ a ∈ Z, ∀ t : unitInterval, H (a, t) = H (a, 0)) :
    ∃ F : BundleMapRepresentative
        (pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η H,
      (∀ z ∈ F.source, z.val.2 ∈ F₀.source) ∧
      (∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2) ∧
      (∃ W : Set T₀, IsOpen W ∧ (∀ a, ξ.sectionMap a ∈ W) ∧ W ⊆ F₀.source ∧
        ∀ x ∈ W, initialTotalMap ξ x ∈ F.source ∧
          F.toFun (initialTotalMap ξ x) = F₀.toFun x) ∧
      ∀ z ∈ F.source, z.val.1.1 ∈ Z → F.toFun z = F₀.toFun z.val.2 := by
  let pr : C(A × unitInterval, A) := ContinuousMap.fst
  let Δ := pullback ξ pr
  let Ξ := pullback η H
  obtain ⟨e, he, heZ⟩ := exists_regular_initialFace_transport η H Z hZ hconstant
  let F₀I : BundleMapRepresentative Δ (pullback η (initialFamily H))
      (ContinuousMap.id (A × unitInterval)) :=
    F₀.pullback pr (initialFamily H) (fun p ↦ (h₀ p.1).symm)
  let R : BundleMapRepresentative Δ Ξ (ContinuousMap.id (A × unitInterval)) :=
    e.toBundleMapRepresentative.comp F₀I
  let P := (pullbackProjectionRepresentative η H).comp R
  let F : BundleMapRepresentative Δ η H :=
    P.restrict R.source R.open_source (fun _ hz ↦ ⟨hz, mem_univ _⟩) R.section_mem_source
  have hsource (z) (hz : z ∈ F.source) : z.val.2 ∈ F₀.source := hz.1
  have hvalue (z) (hz : z ∈ F.source) :
      (F₀I.toFun z).val.2 = F₀.toFun z.val.2 :=
    congrArg Prod.snd (F₀.pullback_apply pr (initialFamily H)
      (fun p ↦ (h₀ p.1).symm) z (hsource z hz))
  have hface : ∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2 := by
    intro z hz ht
    have htz : (F₀I.toFun z).val.1.2 = 0 :=
      (congrArg Prod.snd (F₀I.projection_eq z hz.1)).trans ht
    exact (he (F₀I.toFun z) hz.2 htz).trans (hvalue z hz)
  let W : Set T₀ := F₀.source ∩ initialTotalMap ξ ⁻¹' F.source
  have hW : IsOpen W := F₀.open_source.inter
    (F.open_source.preimage (initialTotalMap ξ).continuous)
  have hsW (a : A) : ξ.sectionMap a ∈ W := by
    have hi : initialTotalMap ξ (ξ.sectionMap a) = Δ.sectionMap (a, 0) := by
      apply Subtype.ext
      change ((ξ.projection (ξ.sectionMap a), (0 : unitInterval)), ξ.sectionMap a) =
        ((a, 0), ξ.sectionMap a)
      rw [ξ.projection_section]
    refine ⟨F₀.section_mem_source a, ?_⟩
    change initialTotalMap ξ (ξ.sectionMap a) ∈ F.source
    rw [hi]
    exact F.section_mem_source (a, 0)
  refine ⟨F, hsource, hface, ⟨W, hW, hsW, inter_subset_left, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨hx.2, hface (initialTotalMap ξ x) hx.2 rfl⟩
  · intro z hz hzZ
    have hyZ : (F₀I.toFun z).val.1.1 ∈ Z :=
      (congrArg Prod.fst (F₀I.projection_eq z hz.1)).symm ▸ hzZ
    exact (heZ (F₀I.toFun z) hz.2 hyZ).trans (hvalue z hz)

end PunctureSmoothing.Microbundle
