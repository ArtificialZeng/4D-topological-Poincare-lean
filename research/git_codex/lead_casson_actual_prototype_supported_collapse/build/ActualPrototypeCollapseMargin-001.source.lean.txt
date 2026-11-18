import ActualPrototypeRadialClamp

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum

open Set Metric Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open ActualFrontier (rawRadialClosedDisk rawRadialOpenDisk rawRadialOpenDisk_open
  rawRadialClosedDisk_compact strictParametersOfRaw continuous_strictParametersOfRaw
  closedParametersOfRaw signedTubeParam₀_strict_ambient exists_larger_rawRadialClosedDisk_subset)

theorem toPair_prototypeClamp_of_norm_le {p : PrototypeAmbient} (hp : ‖p.2‖ ≤ 2) :
    toPair (prototypeClamp p) = p := by
  let q := closedParametersOfRaw ⟨p,hp⟩
  change toPair (prototypeClamp (toPair q)) = toPair q
  rw [prototypeClamp_toPair]

/-- Raw target points of the given open set that have strict parent radius. -/
def prototypeRawTargets (U : Set Parameters) : Set PrototypeAmbient :=
  Subtype.val '' (strictParametersOfRaw ⁻¹' U)

theorem prototypeRawTargets_open {U : Set Parameters} (hU : IsOpen U) :
    IsOpen (prototypeRawTargets U) :=
  (rawRadialOpenDisk_open 2).isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage continuous_strictParametersOfRaw)

theorem mem_prototypeRawTargets_iff {U : Set Parameters} {z : PrototypeAmbient} :
    z ∈ prototypeRawTargets U ↔ ‖z.2‖ < 2 ∧ prototypeClamp z ∈ U := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hn : ‖a.val.2‖ < 2 := a.property
    exact ⟨hn, (prototypeClamp_toPair (strictParametersOfRaw a)).symm ▸ ha⟩
  · rintro ⟨hn,ha⟩
    let a : rawRadialOpenDisk 2 := ⟨z,hn⟩
    refine ⟨a, ?_,rfl⟩
    change strictParametersOfRaw a ∈ U
    have he := prototypeClamp_toPair (strictParametersOfRaw a)
    change prototypeClamp z = strictParametersOfRaw a at he
    exact he ▸ ha

/-- A common closed radius enlargement in the original prototype chart.
Its image is in the specified open set and has strict parent radius. -/
structure PrototypeCollapseMargin (b : Bool) (U : Set Parameters) where
  δ : ℝ
  positive : 0 < δ
  admitted : rawRadialClosedDisk (2 + δ) ⊆
    (prototypeOpenChart b).source ∩ prototypeOpenChart b ⁻¹' prototypeRawTargets U

theorem exists_prototypeCollapseMargin (b : Bool) {U : Set Parameters}
    (hU : IsOpen U) (hTube : range (signedTubeParam₀ b) ⊆ U) :
    Nonempty (PrototypeCollapseMargin b U) := by
  let e := prototypeOpenChart b
  let O := e.source ∩ e ⁻¹' prototypeRawTargets U
  have hO : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source
    (prototypeRawTargets_open hU)
  have htwo : rawRadialClosedDisk 2 ⊆ O := by
    intro p hp
    let q := closedParametersOfRaw ⟨p,hp⟩
    change toPair q ∈ e.source ∧ e (toPair q) ∈ prototypeRawTargets U
    refine ⟨prototypeOpenChart_source b q,?_⟩
    change prototypeOpenChart b (toPair q) ∈ prototypeRawTargets U
    rw [prototypeOpenChart_read]
    exact mem_prototypeRawTargets_iff.mpr ⟨signedTubeParam₀_strict_ambient b q,
      (prototypeClamp_toPair (signedTubeParam₀ b q)).symm ▸ hTube (mem_range_self q)⟩
  obtain ⟨r,hr,hrO⟩ := exists_larger_rawRadialClosedDisk_subset hO htwo
  refine ⟨⟨r-2, sub_pos.mpr hr,?_⟩⟩
  rw [show 2 + (r - 2) = r by ring]
  exact hrO

namespace PrototypeCollapseMargin

variable {b : Bool} {U : Set Parameters} (M : PrototypeCollapseMargin b U)

abbrev e (_M : PrototypeCollapseMargin b U) : OpenPartialHomeomorph PrototypeAmbient PrototypeAmbient := prototypeOpenChart b

def closedImage : Set Parameters :=
  toPair ⁻¹' (M.e '' rawRadialClosedDisk (2 + M.δ))

def openImage : Set Parameters :=
  toPair ⁻¹' (M.e '' rawRadialOpenDisk (2 + M.δ))

def chartRead (x : Parameters) : PrototypeAmbient := M.e.symm (toPair x)

theorem image_strict {p : PrototypeAmbient} (hp : p ∈ rawRadialClosedDisk (2 + M.δ)) :
    ‖(M.e p).2‖ < 2 :=
  (mem_prototypeRawTargets_iff.mp (M.admitted hp).2).1

theorem closedImage_in {x : Parameters} (hx : x ∈ M.closedImage) :
    x ∈ U ∧ ‖(x.2 : ℂ)‖ < 2 := by
  obtain ⟨p,hp,hxp⟩ := hx
  have hi := mem_prototypeRawTargets_iff.mp (M.admitted hp).2
  rw [hxp,prototypeClamp_toPair] at hi
  exact ⟨hi.2,hi.1⟩

theorem raw_image_of_pair {p : PrototypeAmbient} (hp : p ∈ rawRadialClosedDisk (2 + M.δ)) :
    toPair (prototypeClamp (M.e p)) = M.e p :=
  toPair_prototypeClamp_of_norm_le (M.image_strict hp).le

theorem compact_closedImage : IsCompact M.closedImage := by
  have he : M.closedImage = (prototypeClamp ∘ M.e) '' rawRadialClosedDisk (2 + M.δ) := by
    ext x
    constructor
    · rintro ⟨p,hp,hxp⟩
      exact ⟨p,hp,injective_toPair_parameter ((M.raw_image_of_pair hp).trans hxp)⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,(M.raw_image_of_pair hp).symm⟩
  rw [he]
  exact (rawRadialClosedDisk_compact _).image_of_continuousOn
    (continuous_prototypeClamp.comp_continuousOn (M.e.continuousOn.mono
      fun _ hp => (M.admitted hp).1))

theorem open_openImage : IsOpen M.openImage :=
  (M.e.isOpen_image_of_subset_source (rawRadialOpenDisk_open _) (fun p hp =>
    (M.admitted (show ‖p.2‖ ≤ 2 + M.δ from le_of_lt (show ‖p.2‖ < 2 + M.δ from hp))).1)).preimage continuous_toPair_parameter

theorem openImage_subset_closedImage : M.openImage ⊆ M.closedImage :=
  preimage_mono (image_mono fun p hp =>
    show ‖p.2‖ ≤ 2 + M.δ from le_of_lt (show ‖p.2‖ < 2 + M.δ from hp))

theorem signedTube_in_closedImage (p : Parameters) : signedTubeParam₀ b p ∈ M.closedImage := by
  refine ⟨toPair p,?_,prototypeOpenChart_read b p⟩
  change ‖(p.2 : ℂ)‖ ≤ 2 + M.δ
  linarith [mem_closedBall_zero_iff.mp p.2.property, M.positive]

theorem chartRead_eq {p : PrototypeAmbient} {x : Parameters}
    (hp : p ∈ rawRadialClosedDisk (2 + M.δ)) (hx : M.e p = toPair x) :
    M.chartRead x = p := by
  change M.e.symm (toPair x) = p
  rw [← hx, M.e.left_inv (M.admitted hp).1]

theorem chartRead_mem {x : Parameters} (hx : x ∈ M.closedImage) :
    M.chartRead x ∈ rawRadialClosedDisk (2 + M.δ) := by
  obtain ⟨p,hp,he⟩ := hx
  rwa [M.chartRead_eq hp he]

theorem chartRead_roundtrip {x : Parameters} (hx : x ∈ M.closedImage) :
    M.e (M.chartRead x) = toPair x := by
  obtain ⟨p,hp,he⟩ := hx
  rwa [M.chartRead_eq hp he]

theorem continuousOn_chartRead : ContinuousOn M.chartRead M.closedImage := by
  apply M.e.symm.continuousOn.comp continuous_toPair_parameter.continuousOn
  rintro x ⟨p,hp,he⟩
  rw [← he]
  exact M.e.map_source (M.admitted hp).1

theorem chartRead_wall {x : Parameters} (hx : x ∈ M.closedImage) (ho : x ∉ M.openImage) :
    ‖(M.chartRead x).2‖ = 2 + M.δ := by
  obtain ⟨p,hp,hxp⟩ := hx
  rw [M.chartRead_eq hp hxp]
  exact le_antisymm hp (le_of_not_gt (fun hi => ho ⟨p,hi,hxp⟩))

end PrototypeCollapseMargin
end Poincare4D.ActualDesignDatum
