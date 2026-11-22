import A3RResidual

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H2F A2X
open H1.Handle (Side)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def stripDepth (s : Side) (x : W U) : ℝ :=
  match s with
  | .bottom => 8 * level U x
  | .top => 8 * (1 - level U x)

theorem continuous_stripDepth (s : Side) : Continuous (stripDepth (U := U) s) := by
  cases s
  · exact continuous_const.mul (continuous_level U)
  · exact continuous_const.mul (continuous_const.sub (continuous_level U))

theorem stripDepth_on {s : Side} {m : P ⊕ U} (hm : m ∈ endBases U s) (a : WidthTwo) :
    stripDepth s ((boundaryCollar U).map (m,a)) = (a : ℝ) := by
  cases s with
  | bottom =>
    change 8 * level U _ = _
    rw [level_of_footprint hm]
    ring
  | top =>
    change 8 * (1 - level U _) = _
    rw [level_of_footprint hm]
    ring

theorem stripDepth_opposite {s : Side} {m : P ⊕ U}
    (hm : m ∈ endBases U (match s with | .bottom => .top | .top => .bottom)) (a : WidthTwo) :
    6 ≤ stripDepth s ((boundaryCollar U).map (m,a)) := by
  cases s with
  | bottom =>
    change 8 * level U _ ≥ _
    rw [level_of_footprint hm]
    linarith [a.property.2]
  | top =>
    change 8 * (1 - level U _) ≥ _
    rw [level_of_footprint hm]
    linarith [a.property.2]

def stripParams (r : ℝ) : Set WidthTwo := Subtype.val ⁻¹' Ioo 0 r

def openStrip (s : Side) (r : ℝ) : Set ((P ⊕ U) × WidthTwo) :=
  endBases U s ×ˢ stripParams r

theorem isOpen_openStrip (s : Side) (r : ℝ) : IsOpen (openStrip (U := U) s r) :=
  (isOpen_endBases (U := U) s).prod (isOpen_Ioo.preimage continuous_subtype_val)

private theorem openStrip_image (s : Side) {r : ℝ} (hr : r ≤ 2) :
    (boundaryCollar U).map '' openStrip s r =
      (stripDepth (U := U) s) ⁻¹' Ioo 0 r ∩
      (match s with | .bottom => univ | .top => (fun x : W U => x.val.1) ⁻¹' (U : Set P)) := by
  ext x
  constructor
  · rintro ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩
    refine ⟨?_,?_⟩
    · change stripDepth s ((boundaryCollar U).map (m,a)) ∈ Ioo 0 r
      rw [stripDepth_on hm]
      exact ha
    · cases s with
      | bottom => exact mem_univ _
      | top =>
        obtain ⟨u,rfl⟩ := (show m ∈ range (Sum.inr : U → P ⊕ U) from hm)
        exact u.property
  · rintro ⟨hd,hside⟩
    let a : WidthTwo := ⟨stripDepth s x, hd.1.le,hd.2.le.trans hr⟩
    cases s with
    | bottom =>
      refine ⟨(Sum.inl x.val.1,a),⟨mem_range_self _,hd⟩,?_⟩
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change 8 * level U x / 8 = level U x
      ring
    | top =>
      let u : U := ⟨x.val.1,hside⟩
      refine ⟨(Sum.inr u,a),⟨mem_range_self _,hd⟩,?_⟩
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change 1 - 8 * (1 - level U x) / 8 = level U x
      ring

theorem openStrip_embedding (s : Side) {r : ℝ} (hr : r ≤ 2) :
    IsOpenEmbedding (fun a : openStrip (U := U) s r => (boundaryCollar U).map a.val) := by
  refine ⟨(boundaryCollar U).embedding.comp IsEmbedding.subtypeVal,?_⟩
  have himg : range (fun a : openStrip (U := U) s r => (boundaryCollar U).map a.val) =
      (boundaryCollar U).map '' openStrip s r := by
    rw [show (fun a : openStrip (U := U) s r => (boundaryCollar U).map a.val) =
      (boundaryCollar U).map ∘ Subtype.val from rfl,range_comp,Subtype.range_coe]
  rw [himg,openStrip_image s hr]
  refine (isOpen_Ioo.preimage (continuous_stripDepth s)).inter ?_
  cases s with
  | bottom => exact isOpen_univ
  | top => exact U.isOpen.preimage (continuous_fst.comp continuous_subtype_val)

theorem strip_boundary_free {s : Side} {r : ℝ} (hr : r ≤ 2)
    {x : W U} (hx : stripDepth s x ∈ Ioo 0 r) :
    x ∉ cylinderBoundary U := by
  rintro (⟨p,rfl⟩ | ⟨q,rfl⟩)
  · cases s with
    | bottom =>
      have h : (0 : ℝ) < 8 * 0 := hx.1
      linarith
    | top =>
      have h : (8 : ℝ) * (1 - 0) < r := hx.2
      linarith
  · cases s with
    | bottom =>
      have h : (8 : ℝ) * 1 < r := hx.2
      linarith
    | top =>
      have h : (0 : ℝ) < 8 * (1 - 1) := hx.1
      linarith

/-- A product strip which is exposed in the literal ambient carrier.
In this open slice, all carrier points come from the stated footprint. -/
structure ExposedBand (C : Set (W U)) (s : Side) (r : ℝ) (B : Set (P ⊕ U)) : Prop where
  r_le : r ≤ 2
  base_on : B ⊆ endBases U s
  carrier_strip : C ∩ (stripDepth (U := U) s) ⁻¹' Ioo 0 r =
    (boundaryCollar U).map '' (B ×ˢ stripParams r)


theorem ExposedBand.frontier_strip {C : Set (W U)} {s : Side} {r : ℝ} {B : Set (P ⊕ U)}
    (D : ExposedBand C s r B) (hC : IsClosed C) (hB : IsClosed B) :
    frontier C ∩ (stripDepth (U := U) s) ⁻¹' Ioo 0 r =
      (boundaryCollar U).map '' (frontier B ×ˢ stripParams r) := by
  let e : openStrip (U := U) s r → W U := fun x => (boundaryCollar U).map x.val
  let k : openStrip (U := U) s r → P ⊕ U := fun x => x.val.1
  have he : IsOpenEmbedding e := openStrip_embedding s D.r_le
  have hkC : Continuous k := continuous_fst.comp continuous_subtype_val
  have hkO : IsOpenMap k := isOpenMap_fst.comp (isOpen_openStrip s r).isOpenMap_subtype_val
  have hpre : e ⁻¹' C = k ⁻¹' B := by
    ext x
    have hx : stripDepth s (e x) ∈ Ioo 0 r := (stripDepth_on x.property.1 x.val.2).symm ▸ x.property.2
    constructor
    · intro h
      have hh : e x ∈ C ∩ (stripDepth (U := U) s) ⁻¹' Ioo 0 r := ⟨h,hx⟩
      rw [D.carrier_strip] at hh
      obtain ⟨u,hu,heq⟩ := hh
      have hu' : u = x.val := (boundaryCollar U).embedding.injective heq
      change x.val.1 ∈ B
      rw [← hu']
      exact hu.1
    · intro h
      have hh : e x ∈ (boundaryCollar U).map '' (B ×ˢ stripParams r) :=
        ⟨x.val,⟨h,x.property.2⟩,rfl⟩
      rw [← D.carrier_strip] at hh
      exact hh.1
  have hF : e ⁻¹' frontier C = k ⁻¹' frontier B := by
    rw [he.isOpenMap.preimage_frontier_eq_frontier_preimage he.continuous,
      hpre,← hkO.preimage_frontier_eq_frontier_preimage hkC]
  ext x
  constructor
  · rintro ⟨hx,hdep⟩
    have hc : x ∈ C ∩ (stripDepth (U := U) s) ⁻¹' Ioo 0 r := ⟨hC.frontier_subset hx,hdep⟩
    rw [D.carrier_strip] at hc
    obtain ⟨u,hu,rfl⟩ := hc
    let v : openStrip (U := U) s r := ⟨u,D.base_on hu.1,hu.2⟩
    have hv : v ∈ e ⁻¹' frontier C := hx
    rw [hF] at hv
    exact ⟨u,⟨hv,hu.2⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    have hb := D.base_on (hB.frontier_subset hu.1)
    let v : openStrip (U := U) s r := ⟨u,hb,hu.2⟩
    have hv : v ∈ k ⁻¹' frontier B := hu.1
    rw [← hF] at hv
    refine ⟨hv,?_⟩
    change stripDepth s ((boundaryCollar U).map u) ∈ Ioo 0 r
    rw [stripDepth_on hb]
    exact hu.2

end Poincare4D.H2L
