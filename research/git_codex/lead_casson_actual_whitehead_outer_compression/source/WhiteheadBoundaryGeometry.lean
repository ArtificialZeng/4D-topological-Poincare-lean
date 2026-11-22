import ActualWhiteheadOuterGroup
import ActualWhiteheadExteriorCoverDomain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

abbrev OuterPhases := Real.Angle × Real.Angle

def prototypeOuterFace (b : Bool) : Set (prototypeExterior b) :=
  {x | ‖(x.val.2 : ℂ)‖ = 2}

def prototypeInnerFace (b : Bool) : Set (prototypeExterior b) :=
  {x | x.val ∈ range (signedTubeParam₀ b)}

def prototypeBoundaryFaces (b : Bool) : Set (prototypeExterior b) :=
  prototypeOuterFace b ∪ prototypeInnerFace b

theorem actualOuterBoundary_injective (b : Bool) : Function.Injective (actualOuterBoundary b) := by
  intro s t h
  apply Prod.ext
  · exact congrArg (fun x : prototypeExterior b => x.val.1) h
  · apply originalMeridianNormalHomeomorph.injective
    exact Subtype.ext (congrArg (fun x : prototypeExterior b => (x.val.2 : ℂ)) h)

theorem range_actualOuterBoundary (b : Bool) :
    range (actualOuterBoundary b) = prototypeOuterFace b := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact mem_sphere_zero_iff_norm.mp (originalMeridianNormal q.2).property
  · intro hx
    let w : LongitudeNormal := ⟨x.val.2.val, mem_sphere_zero_iff_norm.mpr hx⟩
    let u := originalMeridianNormalHomeomorph.symm w
    refine ⟨(x.val.1, u), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
    exact congrArg (Subtype.val : LongitudeNormal → ℂ)
      (originalMeridianNormalHomeomorph.apply_symm_apply w)

def actualOuterFaceHomeomorph (b : Bool) : OuterPhases ≃ₜ prototypeOuterFace b :=
  let f : OuterPhases → prototypeOuterFace b := fun q =>
    ⟨actualOuterBoundary b q, (range_actualOuterBoundary b).subset (mem_range_self q)⟩
  ((actualOuterBoundary b).continuous.subtype_mk _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨fun _ _ h => actualOuterBoundary_injective b (congrArg Subtype.val h),
      fun x => by
        obtain ⟨q, hq⟩ := (range_actualOuterBoundary b).superset x.property
        exact ⟨q, Subtype.ext hq⟩⟩)

theorem actualOuterFaceHomeomorph_read (b : Bool) (q : OuterPhases) :
    (actualOuterFaceHomeomorph b q).val = actualOuterBoundary b q := rfl

theorem prototypeExterior_signedTube_iff (b : Bool) (p : Parameters) :
    signedTubeParam₀ b p ∈ prototypeExterior b ↔ ‖(p.2 : ℂ)‖ = 2 := by
  constructor
  · intro hp
    exact le_antisymm (mem_closedBall_zero_iff.mp p.2.property)
      (not_lt.mp (fun hn => hp (signedTube_strict_mem_interior b p hn)))
  · exact signedTube_mark_mem_exterior b p

/-- Exact inverse-coordinate test in the native open chart, including points
beyond the radius-two tube. -/
theorem prototypeExterior_chart_iff (b : Bool) (a : PrototypeAmbient) (x : Parameters)
    (ha : a ∈ (prototypeOpenChart b).source)
    (hx : prototypeOpenChart b a = toPair x) :
    x ∈ prototypeExterior b ↔ 2 ≤ ‖a.2‖ := by
  have hchild (h : ‖a.2‖ ≤ 2) : x =
      signedTubeParam₀ b (a.1, ⟨a.2, mem_closedBall_zero_iff.mpr h⟩) := by
    apply injective_toPair_parameter
    rw [← prototypeOpenChart_read]
    exact hx.symm
  constructor
  · intro h
    by_contra! hlt
    rw [hchild hlt.le] at h
    exact h (signedTube_strict_mem_interior b _ hlt)
  · intro hn hi
    obtain ⟨p, hp⟩ := interior_subset hi
    have he : toPair p = a := (prototypeOpenChart b).injOn
      (prototypeOpenChart_source b p) ha ((prototypeOpenChart_read b p).trans
        ((congrArg toPair hp).trans hx.symm))
    have hp' : ‖(p.2 : ℂ)‖ = 2 := le_antisymm
      (mem_closedBall_zero_iff.mp p.2.property)
      (by rw [← he] at hn; exact hn)
    exact signedTube_mark_mem_exterior b p hp' (hp ▸ hi)

/-- The full inner face in the native coordinates is the radius-two slice. -/
theorem prototypeInnerFace_chart_iff (b : Bool) (a : PrototypeAmbient) (x : prototypeExterior b)
    (ha : a ∈ (prototypeOpenChart b).source)
    (hx : prototypeOpenChart b a = toPair x.val) :
    x ∈ prototypeInnerFace b ↔ ‖a.2‖ = 2 := by
  constructor
  · rintro ⟨p, hp⟩
    have he : toPair p = a := (prototypeOpenChart b).injOn
      (prototypeOpenChart_source b p) ha ((prototypeOpenChart_read b p).trans
        ((congrArg toPair hp).trans hx.symm))
    rw [← he]
    exact (prototypeExterior_signedTube_iff b p).mp (hp ▸ x.property)
  · intro hn
    let p : Parameters := (a.1, ⟨a.2, mem_closedBall_zero_iff.mpr hn.le⟩)
    exact ⟨p, injective_toPair_parameter ((prototypeOpenChart_read b p).symm.trans hx)⟩

/-- The parent radial collar lies outside the entire closed signed child. -/
theorem prototypeOuterBand_disjoint_child (b : Bool) (x : Parameters)
    (hx : 1 < ‖(x.2 : ℂ)‖) : x ∉ range (signedTubeParam₀ b) := by
  rintro ⟨p, rfl⟩
  linarith [signedTube_parent_radius_bound b p]

theorem prototypeOuterBand_mem_exterior (b : Bool) (x : Parameters)
    (hx : 1 < ‖(x.2 : ℂ)‖) : x ∈ prototypeExterior b :=
  fun h => prototypeOuterBand_disjoint_child b x hx (interior_subset h)

theorem prototypeOuterFace_isConnected (b : Bool) : IsConnected (prototypeOuterFace b) := by
  rw [← range_actualOuterBoundary]
  exact isConnected_range (actualOuterBoundary b).continuous

theorem prototypeOuterFace_component (b : Bool) :
    connectedComponentIn (prototypeBoundaryFaces b) (actualOuterBase b) = prototypeOuterFace b := by
  let U : Set (prototypeExterior b) := {x | 1 < ‖(x.val.2 : ℂ)‖}
  let V : Set (prototypeExterior b) := {x | ‖(x.val.2 : ℂ)‖ < 1}
  have hc : Continuous (fun x : prototypeExterior b => ‖(x.val.2 : ℂ)‖) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
  have hU : IsOpen U := isOpen_lt continuous_const hc
  have hV : IsOpen V := isOpen_lt hc continuous_const
  have hOU : prototypeOuterFace b ⊆ U := fun x hx => by
    change 1 < ‖(x.val.2 : ℂ)‖
    rw [show ‖(x.val.2 : ℂ)‖ = 2 from hx]
    norm_num
  have hIV : prototypeInnerFace b ⊆ V := by
    rintro x ⟨p, hp⟩
    change ‖(x.val.2 : ℂ)‖ < 1
    rw [← hp]
    linarith [signedTube_parent_radius_bound b p]
  have hbase : actualOuterBase b ∈ prototypeOuterFace b :=
    (range_actualOuterBoundary b).subset (mem_range_self _)
  apply Subset.antisymm
  · have hC := connectedComponentIn_subset (prototypeBoundaryFaces b) (actualOuterBase b)
    have hsub : connectedComponentIn (prototypeBoundaryFaces b) (actualOuterBase b) ⊆ U ∪ V :=
      hC.trans (union_subset_union hOU hIV)
    have hd : Disjoint U V := Set.disjoint_left.mpr (fun x (hx : 1 < ‖(x.val.2 : ℂ)‖)
      (hy : ‖(x.val.2 : ℂ)‖ < 1) => (not_lt_of_gt hx hy))
    have hm : actualOuterBase b ∈ connectedComponentIn (prototypeBoundaryFaces b) (actualOuterBase b) :=
      mem_connectedComponentIn (Or.inl hbase)
    have hD := isPreconnected_connectedComponentIn.subset_or_subset hU hV hd hsub
    intro x hx
    rcases hC hx with ho | hi
    · exact ho
    · rcases hD with hu | hv
      · exact (Set.disjoint_left.mp hd (hu hx) (hIV hi)).elim
      · exact (Set.disjoint_left.mp hd (hOU hbase) (hv hm)).elim
  · exact (prototypeOuterFace_isConnected b).isPreconnected.subset_connectedComponentIn
      hbase subset_union_left

end Poincare4D.ActualDesignDatum
