import Submission.P4D.Port436
import Submission.P4D.AnchoredTubeGeometry
import Submission.P4D.PunctureRaySeedPrimitive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Transport through an actual punctured chart with a common closed-ball margin.
An arbitrary open chart is not claimed proper: properness is supplied by its
restriction to the punctured closed ball, whose image is closed in the puncture. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace PunctureClosedMargin
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P0 := ({0}ᶜ : Set E4)

variable {M : Type*} [TopologicalSpace M] [T2Space M]

def punctureMap (u : E4 → M) (hu : IsOpenEmbedding u) :
    P0 → ({u 0}ᶜ : Set M) := fun x =>
  ⟨u x, fun h => x.property (hu.isEmbedding.injective h)⟩

omit [T2Space M] in
theorem isOpenEmbedding_punctureMap (u : E4 → M) (hu : IsOpenEmbedding u) :
    IsOpenEmbedding (punctureMap u hu) := by
  have h : IsOpenEmbedding (fun x : P0 => u x) :=
    hu.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  refine ⟨h.isEmbedding.codRestrict ({u 0}ᶜ)
    (fun x h => x.property (hu.isEmbedding.injective h)), ?_⟩
  have he : range (punctureMap u hu) = Subtype.val ⁻¹' range (fun x : P0 => u x) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact mem_range_self _
    · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩
  rw [he]
  exact h.isOpen_range.preimage continuous_subtype_val

theorem closed_margin_embedding (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) :
    IsClosedEmbedding (fun x : {x : P0 | ‖(x : E4)‖ ≤ R} => punctureMap u hu x.1) := by
  refine ⟨(isOpenEmbedding_punctureMap u hu).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have he : range (fun x : {x : P0 | ‖(x : E4)‖ ≤ R} => punctureMap u hu x.1) =
      Subtype.val ⁻¹' (u '' Metric.closedBall (0 : E4) R) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, by simpa only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
        using x.2, rfl⟩
    · rintro ⟨x, hx, he⟩
      have hx0 : x ≠ 0 := by
        intro h
        have hy0 : (y : M) ≠ u 0 := y.property
        exact hy0 (he.symm.trans (congrArg u h))
      refine ⟨⟨⟨x, hx0⟩, ?_⟩, Subtype.ext he⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hx
  rw [he]
  exact ((isCompact_closedBall (0 : E4) R).image hu.continuous).isClosed.preimage
    continuous_subtype_val

theorem proper_transfer {Z : Type*} [TopologicalSpace Z]
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (f : Z → P0) (hf : IsProperMap f) (hbound : ∀ z, ‖(f z : E4)‖ ≤ R) :
    IsProperMap (punctureMap u hu ∘ f) := by
  let g : Z → {x : P0 | ‖(x : E4)‖ ≤ R} := fun z => ⟨f z, hbound z⟩
  have hg : IsProperMap g := isProperMap_of_comp_of_inj
    (hf.continuous.subtype_mk _) continuous_subtype_val hf Subtype.val_injective
  exact (closed_margin_embedding u hu R).isProperMap.comp hg

/-- A closed embedding preserves locally finite families of arbitrary sets. -/
theorem locallyFinite_image_closedEmbedding {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    (hg : IsClosedEmbedding g) (A : ι → Set X) (hA : LocallyFinite A) :
    LocallyFinite (fun i => g '' A i) := by
  intro y
  by_cases hy : y ∈ range g
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨U, hxU, hfin⟩ := hA x
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hxU
    refine ⟨(g '' Vᶜ)ᶜ, (hg.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_,
      hfin.subset ?_⟩
    · rintro ⟨z, hz, hzx⟩
      exact hz (hg.injective hzx ▸ hxV)
    · rintro i ⟨z, ⟨x', hxA, rfl⟩, hz⟩
      refine ⟨x', hxA, hVU ?_⟩
      by_contra h
      exact hz ⟨x', h, rfl⟩
  · refine ⟨(range g)ᶜ, hg.isClosed_range.isOpen_compl.mem_nhds hy, ?_⟩
    apply Set.finite_empty.subset
    rintro i ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact (hz (mem_range_self x)).elim

theorem locallyFinite_transfer {ι : Type*}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (A : ι → Set P0) (hA : LocallyFinite A)
    (hbound : ∀ i x, x ∈ A i → ‖(x : E4)‖ ≤ R) :
    LocallyFinite (fun i => punctureMap u hu '' A i) := by
  let B : ι → Set {x : P0 | ‖(x : E4)‖ ≤ R} := fun i => Subtype.val ⁻¹' A i
  have hB : LocallyFinite B := hA.preimage_continuous continuous_subtype_val
  have h := locallyFinite_image_closedEmbedding (closed_margin_embedding u hu R) B hB
  have he : (fun i => (fun x : {x : P0 | ‖(x : E4)‖ ≤ R} => punctureMap u hu x.1) '' B i) =
      (fun i => punctureMap u hu '' A i) := by
    funext i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hbound i x hx⟩, hx, rfl⟩
  rwa [he] at h

/-- Literal transport of the original five-field regular ray chart. The common
closed margin is required only on its WHOLE closed half-space. -/
def transportRegularRayChart {k : ℕ}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ x : ↥(LashofTubeAssembly.HalfSpace k), ‖(r.F x.1 : E4)‖ ≤ R) :
    LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart ({u 0}ᶜ : Set M) k where
  ray := punctureMap u hu ∘ r.ray
  F := punctureMap u hu ∘ r.F
  openEmbedding := (isOpenEmbedding_punctureMap u hu).comp r.openEmbedding
  properHalf := proper_transfer u hu R (fun x : ↥(LashofTubeAssembly.HalfSpace k) => r.F x.1)
    r.properHalf hbound
  axis := by
    intro t ht
    change punctureMap u hu (r.F (1 + t, 0)) = punctureMap u hu (r.ray ⟨t, ht⟩)
    rw [r.axis t ht]

@[simp] theorem transportRegularRayChart_center {k : ℕ}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k) (hbound) :
    (transportRegularRayChart u hu R r hbound).center = punctureMap u hu r.center := rfl

@[simp] theorem transportRegularRayChart_ray {k : ℕ}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k) (hbound) :
    (transportRegularRayChart u hu R r hbound).ray = punctureMap u hu ∘ r.ray := rfl

theorem transportRegularRayChart_tube {k : ℕ}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k) (hbound) :
    (transportRegularRayChart u hu R r hbound).tube = punctureMap u hu '' r.tube := by
  change range (punctureMap u hu ∘ (fun x : ↥(LashofTubeAssembly.HalfSpace k) => r.F x.1)) = _
  exact range_comp _ _

/-- Every member keeps the entire original half-space tube, with local finiteness
and disjointness transported through the SAME original chart and closed margin. -/
theorem transport_family_geometry {k : ℕ} {ι : Type*}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace k)), ‖((r i).F x.1 : E4)‖ ≤ R)
    (hLF : LocallyFinite (fun i => (r i).tube))
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i).tube (r j).tube) :
    LocallyFinite (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).tube) ∧
      ∀ i j, i ≠ j → Disjoint (transportRegularRayChart u hu R (r i) (hbound i)).tube
        (transportRegularRayChart u hu R (r j) (hbound j)).tube := by
  have he : (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).tube) =
      (fun i => punctureMap u hu '' (r i).tube) := by
    funext i
    exact transportRegularRayChart_tube u hu R (r i) (hbound i)
  rw [he]
  constructor
  · apply locallyFinite_transfer u hu R (fun i => (r i).tube) hLF
    rintro i x ⟨z, rfl⟩
    exact hbound i z
  · intro i j hij
    rw [transportRegularRayChart_tube, transportRegularRayChart_tube]
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := (isOpenEmbedding_punctureMap u hu).injective (hyx.trans hzx.symm)
    exact Set.disjoint_left.mp (hdisj i j hij) hy (hyz.symm ▸ hz)

/-- A nonempty literal punctured-E4 chart: the already proved primitive exponential
escape followed by radial inversion, instantiated at p=0 and the ACTUAL identity. -/
def identitySeedChart : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 3 where
  F := Poincare4D.PunctureRaySeedPrimitive.seed 0 id IsOpenEmbedding.id rfl
  ray := fun t => Poincare4D.PunctureRaySeedPrimitive.seed 0 id IsOpenEmbedding.id rfl
    (1 + (t : ℝ), 0)
  openEmbedding := Poincare4D.PunctureRaySeedPrimitive.seed_openEmbedding
    0 id IsOpenEmbedding.id rfl
  properHalf := Poincare4D.PunctureRaySeedPrimitive.seed_half_proper
    0 id IsOpenEmbedding.id rfl
  axis := fun _ _ => rfl

theorem identitySeedChart_closed_margin :
    ∀ x : ↥(LashofTubeAssembly.HalfSpace 3), ‖(identitySeedChart.F x.1 : E4)‖ ≤ 1 := by
  intro x
  change ‖Poincare4D.PunctureRaySeedPrimitive.invertedEscape x.1‖ ≤ 1
  rw [Poincare4D.PunctureRaySeedPrimitive.invertedEscape,
    Poincare4D.PunctureRaySeedPrimitive.norm_inv4]
  have h : 1 ≤ ‖Poincare4D.PunctureRaySeedPrimitive.escape x.1‖ := by
    have hc := PiLp.norm_apply_le (Poincare4D.PunctureRaySeedPrimitive.escape x.1) 0
    rw [Poincare4D.PunctureRaySeedPrimitive.escape_zero_coord, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hc
    have hp := Real.exp_pos x.val.1
    linarith
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h)).mpr
  simpa only [one_mul] using h

/-- The actual u=id instance transports this genuine chart, fixes its exact center
and full parametrization, and has nonempty full ambient image. Properness and open
embedding remain the literal fields of the produced RegularRayChart. -/
theorem identity_chart_calibration :
    ∃ r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 3,
      r.F = identitySeedChart.F ∧ r.center = identitySeedChart.center ∧ (range r.F).Nonempty := by
  let r := transportRegularRayChart (id : E4 → E4) IsOpenEmbedding.id 1
    identitySeedChart identitySeedChart_closed_margin
  have hF : r.F = identitySeedChart.F := by
    funext x
    apply Subtype.ext
    rfl
  refine ⟨r, hF, ?_, ⟨r.F (1, 0), mem_range_self _⟩⟩
  exact congrFun hF (1, 0)

end PunctureClosedMargin
