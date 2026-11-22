import H2LStrip
import B2SOriginalDualTriad

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H2F A2X NativeComparisonTransport
open H1.Handle (Side)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def intrinsicBoundary (C : Set (W U)) : Set (W U) :=
  frontier C ∪ (C ∩ cylinderBoundary U)

theorem intrinsicBoundary_sub {C : Set (W U)} (hC : IsClosed C) : intrinsicBoundary C ⊆ C :=
  union_subset hC.frontier_subset inter_subset_left

theorem intrinsicBoundary_compact {C : Set (W U)} (hC : IsCompact C) :
    IsCompact (intrinsicBoundary C) := by
  have hbd : IsClosed (cylinderBoundary U) := by
    have h : cylinderBoundary U = {x | physicalDepth x = 0} :=
      ext fun x => (physicalDepth_zero_iff x).symm
    rw [h]
    exact isClosed_eq physicalDepth_smooth.continuous continuous_const
  exact (hC.of_isClosed_subset isClosed_frontier hC.isClosed.frontier_subset).union
    (hC.inter_right hbd)

theorem intrinsicBoundary_no_interior_seam {C : Set (W U)} {x : W U}
    (hx : x ∈ intrinsicBoundary C) (hi : nativeModel.IsInteriorPoint x) :
    x ∉ interior C := by
  rcases hx with hx | hx
  · exact hx.2
  · have hb : nativeModel.IsBoundaryPoint x := by
      have h := hx.2
      rw [cylinderBoundary,bottomFace,topFace,← CappedBoundary.boundary_eq_ends (E := Euclidean4)] at h
      exact h
    exact False.elim ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).1 hi hb)

def bandNear {r : ℝ} (h₀ : 0 < r) (h₂ : r ≤ 2) : WidthTwo :=
  ⟨r/3,by constructor <;> linarith⟩

def bandFar {r : ℝ} (h₀ : 0 < r) (h₂ : r ≤ 2) : WidthTwo :=
  ⟨2*r/3,by constructor <;> linarith⟩

theorem bandNear_lt_far {r : ℝ} (h₀ : 0 < r) (h₂ : r ≤ 2) :
    bandNear h₀ h₂ < bandFar h₀ h₂ := by
  change r/3 < 2*r/3
  linarith

variable {C : Set (W U)} {s : Side} {r : ℝ} {B : Set (P ⊕ U)}

private theorem band_bounds (h₀ : 0 < r) (h₂ : r ≤ 2) {a : WidthTwo}
    (ha : a ∈ Icc (bandNear h₀ h₂) (bandFar h₀ h₂)) : a ∈ stripParams r := by
  have h₁ : r/3 ≤ (a : ℝ) := ha.1
  have h₂' : (a : ℝ) ≤ 2*r/3 := ha.2
  exact ⟨by linarith,by linarith⟩

/-- Place the side chart on a genuine exposed band of the intrinsic
boundary. The upper mark faces the physical end indicated by `s`. -/
def markExposedCarrier (hC : IsCompact C) (hB : IsCompact B) (hr : 0 < r)
    (D : ExposedBand C s r B) : RelTriad U := by
  let a := bandNear hr D.r_le
  let b := bandFar hr D.r_le
  let T := footprintTriad (boundaryCollar U) B hB a b (bandNear_lt_far hr D.r_le)
  let F := intrinsicBoundary C
  let A := F ∩ (stripDepth (U := U) s) ⁻¹' Iic (a : ℝ)
  let H := F ∩ (stripDepth (U := U) s) ⁻¹' Ici (b : ℝ)
  have hsub : T.side ⊆ F := by
    rintro _ ⟨u,hu,rfl⟩
    apply Or.inl
    have hx : (boundaryCollar U).map u ∈
        (boundaryCollar U).map '' (frontier B ×ˢ stripParams r) :=
      ⟨u,⟨hu.1,band_bounds hr D.r_le hu.2⟩,rfl⟩
    rw [← D.frontier_strip hC.isClosed hB.isClosed] at hx
    exact hx.1
  have hcover : F = A ∪ T.side ∪ H := by
    apply Subset.antisymm _ (union_subset (union_subset inter_subset_left hsub) inter_subset_left)
    intro x hx
    by_cases hxA : stripDepth s x ≤ (a : ℝ)
    · exact Or.inl (Or.inl ⟨hx,hxA⟩)
    by_cases hxH : (b : ℝ) ≤ stripDepth s x
    · exact Or.inr ⟨hx,hxH⟩
    have ha : r/3 < stripDepth s x := lt_of_not_ge hxA
    have hb : stripDepth s x < 2*r/3 := lt_of_not_ge hxH
    have hdep : stripDepth s x ∈ Ioo (0 : ℝ) r := ⟨by linarith,by linarith⟩
    have hf : x ∈ frontier C :=
      hx.resolve_right (fun h => strip_boundary_free D.r_le hdep h.2)
    have hxF : x ∈ frontier C ∩ (stripDepth s) ⁻¹' Ioo 0 r := ⟨hf,hdep⟩
    rw [D.frontier_strip hC.isClosed hB.isClosed] at hxF
    obtain ⟨u,hu,rfl⟩ := hxF
    have ht := stripDepth_on (D.base_on (hB.isClosed.frontier_subset hu.1)) u.2
    rw [ht] at ha hb
    exact Or.inl (Or.inr ⟨u,⟨hu.1,⟨ha.le,hb.le⟩⟩,rfl⟩)
  have hlow (x : T.side) : x.val ∈ A ↔ x.val ∈ T.lower := by
    obtain ⟨u,hu,he⟩ := x.property
    have hdepth : stripDepth s x.val = (u.2 : ℝ) :=
      he ▸ stripDepth_on (D.base_on (hB.isClosed.frontier_subset hu.1)) u.2
    constructor
    · intro h
      have hh : stripDepth s x.val ≤ (a : ℝ) := h.2
      rw [hdepth] at hh
      have ha : u.2 = a := le_antisymm hh hu.2.1
      exact ⟨u,⟨hB.isClosed.frontier_subset hu.1,ha⟩,he⟩
    · rintro ⟨v,hv,hv'⟩
      have eq : v = u := (boundaryCollar U).embedding.injective (hv'.trans he.symm)
      have hq : u.2 = a := eq ▸ hv.2
      exact ⟨hsub x.property,by change stripDepth s x.val ≤ (a : ℝ); rw [hdepth,hq]⟩
  have hhigh (x : T.side) : x.val ∈ H ↔ x.val ∈ T.upper := by
    obtain ⟨u,hu,he⟩ := x.property
    have hdepth : stripDepth s x.val = (u.2 : ℝ) :=
      he ▸ stripDepth_on (D.base_on (hB.isClosed.frontier_subset hu.1)) u.2
    constructor
    · intro h
      have hh : (b : ℝ) ≤ stripDepth s x.val := h.2
      rw [hdepth] at hh
      have hb : u.2 = b := le_antisymm hu.2.2 hh
      exact ⟨u,⟨hB.isClosed.frontier_subset hu.1,hb⟩,he⟩
    · rintro ⟨v,hv,hv'⟩
      have eq : v = u := (boundaryCollar U).embedding.injective (hv'.trans he.symm)
      have hq : u.2 = b := eq ▸ hv.2
      exact ⟨hsub x.property,by change (b : ℝ) ≤ stripDepth s x.val; rw [hdepth,hq]⟩
  let X : RelTriad U :=
    { carrier := C
      lower := A
      upper := H
      side := T.side
      edge := T.edge
      boundary := F
      compact := hC
      lower_compact := (intrinsicBoundary_compact hC).inter_right
        (isClosed_Iic.preimage (continuous_stripDepth s))
      upper_compact := (intrinsicBoundary_compact hC).inter_right
        (isClosed_Ici.preimage (continuous_stripDepth s))
      side_compact := T.side_compact
      lower_in := inter_subset_left.trans (intrinsicBoundary_sub hC.isClosed)
      upper_in := inter_subset_left.trans (intrinsicBoundary_sub hC.isClosed)
      side_in := hsub.trans (intrinsicBoundary_sub hC.isClosed)
      boundary_eq := hcover
      edge_eq := by
        rw [T.edge_eq]
        ext x
        constructor
        · rintro ⟨hx,h⟩
          exact ⟨hx,(hlow ⟨x,hx⟩).2 h⟩
        · rintro ⟨hx,h⟩
          exact ⟨hx,(hlow ⟨x,hx⟩).1 h⟩
      side_chart := T.side_chart
      side_lower := fun x => (hlow x).trans (T.side_lower x)
      side_upper := fun x => (hhigh x).trans (T.side_upper x) }
  exact B2S.reversedTriad X

@[simp] theorem markExposedCarrier_carrier (hC : IsCompact C) (hB : IsCompact B)
    (hr : 0 < r) (D : ExposedBand C s r B) :
    (markExposedCarrier hC hB hr D).carrier = C := rfl

@[simp] theorem markExposedCarrier_boundary (hC : IsCompact C) (hB : IsCompact B)
    (hr : 0 < r) (D : ExposedBand C s r B) :
    (markExposedCarrier hC hB hr D).boundary = intrinsicBoundary C := rfl

theorem markExposedCarrier_side_nonempty (hC : IsCompact C) (hB : IsCompact B)
    (hr : 0 < r) (D : ExposedBand C s r B) (h : (frontier B).Nonempty) :
    (markExposedCarrier hC hB hr D).side.Nonempty := by
  obtain ⟨p,hp⟩ := h
  refine ⟨(boundaryCollar U).map (p,bandNear hr D.r_le),?_⟩
  exact ⟨(p,bandNear hr D.r_le),⟨hp,⟨le_rfl,(bandNear_lt_far hr D.r_le).le⟩⟩,rfl⟩

end Poincare4D.H2L
