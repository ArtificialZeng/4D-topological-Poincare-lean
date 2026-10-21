import NativeInactiveCutChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Only the strict height window is open in the original W. This actual
local inclusion keeps the carrier of the chart the WHOLE closed slab. -/
def slabStrictWindowInclusion (R : OriginalRealization U) (n m : ℕ)
    (x₀ : Slab R n m) : OpenPartialHomeomorph (Slab R n m) (CappedCylinder (U:Set P)) where
  toFun := Subtype.val
  invFun w := if h : w∈slabSet R n m then ⟨w,h⟩ else x₀
  source := {x | R.function x.val∈Ioo (R.inputs.level n) (R.inputs.level m)}
  target := {w | R.function w∈Ioo (R.inputs.level n) (R.inputs.level m)}
  map_source' := fun _ hx => hx
  map_target' := by
    intro w hw
    have hh : w∈slabSet R n m := ⟨hw.1.le,hw.2.le⟩
    change R.function (if h : w∈slabSet R n m then (⟨w,h⟩ : Slab R n m) else x₀).val∈Ioo _ _
    rw [dif_pos hh]
    exact hw
  left_inv' := by intro x _; simp only [dite_eq_left x.property]
  right_inv' := by
    intro w hw
    have hh : w∈slabSet R n m := ⟨hw.1.le,hw.2.le⟩
    simp only [dite_eq_left hh]
  open_source := isOpen_Ioo.preimage (R.data.smooth.continuous.comp continuous_subtype_val)
  open_target := isOpen_Ioo.preimage R.data.smooth.continuous
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.mpr
    apply continuous_subtype_val.congr
    intro w
    have hh : w.val∈slabSet R n m := ⟨w.property.1.le,w.property.2.le⟩
    change w.val=(if h : w.val∈slabSet R n m then (⟨w.val,h⟩ : Slab R n m) else x₀).val
    rw [dif_pos hh]

/-- Internal assembly for actual native charts at strict-window points.
The producer below supplies the chart and the physical normal laws from
the original native interval charts; no endpoint regularity is used here. -/
def markedStrictWindowChart (R : OriginalRealization U) (n m : ℕ)
    (x₀ : Slab R n m)
    (hx₀ : R.function x₀.val∈Ioo (R.inputs.level n) (R.inputs.level m))
    (e : PartialDiffeomorph nativeModel cornerModel5 (CappedCylinder (U:Set P)) Corner5 ∞)
    (he : x₀.val∈e.source) (side : PhysicalSide)
    (hcut : ∀w∈e.source,0<(e w).1.val 0)
    (hbot : ∀w∈e.source,w∈range (bottom (U:Set P)) ↔ side=PhysicalSide.bottom ∧ (e w).2.2.val 0=0)
    (htop : ∀w∈e.source,w∈range (top (U:Set P)) ↔ side=PhysicalSide.top ∧ (e w).2.2.val 0=0)
    (hint : side=PhysicalSide.interior → ∀w∈e.source,0<(e w).2.2.val 0) :
    MarkedSlabCornerChart R n m x₀ := by
  let I := slabStrictWindowInclusion R n m x₀
  let C := I.trans e.toOpenPartialHomeomorph
  have hInv (u : Corner5) (hu : u∈C.target) : (C.symm u).val=e.symm u := by
    change (I.symm (e.symm u)).val=e.symm u
    exact I.right_inv hu.2
  refine {
    chart := C
    center_mem := ⟨hx₀,he⟩
    cutSide := CutSide.interior
    physicalSide := side
    domain := e.source
    forward := e
    forward_smooth := e.contMDiffOn
    source_domain := fun _ hx => hx.2
    forward_eq := fun _ _ => rfl
    inverse_smooth := ?_
    lower_iff := ?_
    upper_iff := ?_
    bottom_iff := fun w hw => hbot w.val hw.2
    top_iff := fun w hw => htop w.val hw.2
    inactive_cut_pos := fun _ w hw => hcut w.val hw.2
    inactive_physical_pos := fun hs w hw => hint hs w.val hw.2 }
  · exact (e.symm.contMDiffOn.mono (fun _ hu => hu.1)).congr (fun u hu => hInv u hu)
  · intro w hw
    constructor
    · intro h
      exact False.elim (hw.1.1.ne' h)
    · rintro ⟨h,_⟩; cases h
  · intro w hw
    constructor
    · intro h
      exact False.elim (hw.1.2.ne h)
    · rintro ⟨h,_⟩; cases h

end Poincare4D.ActualCompactSlabCorners
