import ActualUnaryShellRadialGuard

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignDatum (PrototypeAmbient prototypeOpenChart prototypeOpenChart_read
  continuous_toPair_parameter injective_toPair_parameter)
open ActualDesignOpenCharts (toPair)

private abbrev ShellRawGuard (T : LevelTree) (b : End T) (n : ℕ) :=
  unaryRawRadialGuard T b n

private def shellPrototype (T : LevelTree) (b : End T) (n : ℕ) :=
  prototypeOpenChart (xor (signedBranchPortSign T b n) true)

private def shellPrototypeTarget (T : LevelTree) (b : End T) (n : ℕ) (p : ShellRawGuard T b n) :
    rawRadialOpenDisk 2 := by
  refine ⟨shellPrototype T b n p.val,?_⟩
  obtain ⟨q,_,hq⟩ := p.property.2
  change prototypeOpenChart (xor (signedBranchPortSign T b n) true) p.val ∈ rawRadialOpenDisk 2
  rw [← hq]
  exact q.property

private def shellNormalizedRead (T : LevelTree) (b : End T) (n : ℕ) (p : ShellRawGuard T b n) :
    Parameters :=
  strictParametersOfRaw (shellPrototypeTarget T b n p)

theorem shellNormalizedRead_coordinates (T : LevelTree) (b : End T) (n : ℕ) (p : ShellRawGuard T b n) :
    toPair (shellNormalizedRead T b n p) = shellPrototype T b n p.val := rfl

private theorem continuous_shellNormalizedRead (T : LevelTree) (b : End T) (n : ℕ) :
    Continuous (shellNormalizedRead T b n) :=
  continuous_strictParametersOfRaw.comp
    (((shellPrototype T b n).continuousOn.comp_continuous continuous_subtype_val
      (fun p => p.property.1)).subtype_mk _)

private theorem shellNormalizedRead_open (T : LevelTree) (b : End T) (n : ℕ) :
    IsOpenMap (shellNormalizedRead T b n) := by
  intro U hU
  let e := shellPrototype T b n
  let V : Set PrototypeAmbient := Subtype.val '' U
  have hV : IsOpen V := (unaryRawRadialGuard_open T b n).isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hVs : V ⊆ e.source := by
    rintro _ ⟨p,_,rfl⟩
    exact p.property.1
  have ho : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVs
  have he : (shellNormalizedRead T b n) '' U = toPair ⁻¹' (e '' V) := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,⟨p,hp,rfl⟩,(shellNormalizedRead_coordinates T b n p).symm⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,heq⟩
      exact ⟨p,hp,injective_toPair_parameter ((shellNormalizedRead_coordinates T b n p).trans heq)⟩
  rw [he]
  exact ho.preimage continuous_toPair_parameter

/-- The actual open Whitehead chart in the actual physical shell parent.
It preserves the same normalized chart and the same ambient tube. -/
def unaryShellRadialChart (T : LevelTree) (b : End T) (n : ℕ) :
    C(unaryRawRadialGuard T b n,Parameters) :=
  ⟨fun p => (signedParentCoordinates T b n (shellNormalizedRead T b n p)).val,
    continuous_subtype_val.comp
      ((signedParentCoordinates T b n).continuous.comp (continuous_shellNormalizedRead T b n))⟩

theorem unaryShellRadialChart_inside_parent (T : LevelTree) (b : End T) (n : ℕ)
    (p : unaryRawRadialGuard T b n) :
    unaryShellRadialChart T b n p ∈ interior (signedTube T b n) := by
  obtain ⟨q,hq,he⟩ := p.property.2
  have hparam : strictParametersOfRaw q = shellNormalizedRead T b n p := injective_toPair_parameter he
  change (signedParentCoordinates T b n (strictParametersOfRaw q)).val ∈ interior (signedTube T b n) at hq
  rw [hparam] at hq
  exact hq

private theorem image_open_of_inside_interior {X : Type*} [TopologicalSpace X]
    {A : Set X} {U : Set A} (hU : IsOpen U) (hsub : ∀ z ∈ U, z.val ∈ interior A) :
    IsOpen ((Subtype.val : A → X) '' U) := by
  obtain ⟨O,hO,hOe⟩ := isOpen_induced_iff.mp hU
  have he : (Subtype.val : A → X) '' U = O ∩ interior A := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨show x ∈ Subtype.val ⁻¹' O by rw [hOe]; exact hx,hsub x hx⟩
    · intro hx
      let x : A := ⟨z,interior_subset hx.2⟩
      have hx' : x ∈ (Subtype.val : A → X) ⁻¹' O := hx.1
      rw [hOe] at hx'
      exact ⟨x,hx',rfl⟩
  rw [he]
  exact hO.inter isOpen_interior

theorem unaryShellRadialChart_openEmbedding (T : LevelTree) (b : End T) (n : ℕ) :
    IsOpenEmbedding (unaryShellRadialChart T b n) := by
  let e := signedParentCoordinates T b n
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (unaryShellRadialChart T b n).continuous
  · intro p q hp
    have hparam : shellNormalizedRead T b n p = shellNormalizedRead T b n q :=
      e.injective (Subtype.ext hp)
    have he := congrArg toPair hparam
    rw [shellNormalizedRead_coordinates,shellNormalizedRead_coordinates] at he
    exact Subtype.ext ((shellPrototype T b n).injOn p.property.1 q.property.1 he)
  · intro U hU
    let V : Set (signedTube T b n) := e '' ((shellNormalizedRead T b n) '' U)
    have hV : IsOpen V := e.isOpenMap _ (shellNormalizedRead_open T b n _ hU)
    have hVi (z : signedTube T b n) (hz : z ∈ V) : z.val ∈ interior (signedTube T b n) := by
      obtain ⟨_,⟨p,_,rfl⟩,rfl⟩ := hz
      exact unaryShellRadialChart_inside_parent T b n p
    have he : (unaryShellRadialChart T b n) '' U = Subtype.val '' V := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
      · rintro ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
        exact ⟨p,hp,rfl⟩
    rw [he]
    exact image_open_of_inside_interior hV hVi

theorem unaryShellRadialChart_read_original (T : LevelTree) (b : End T) (n : ℕ)
    (p : unaryRawRadialGuard T b n) (q : Parameters) (h : p.val = toPair q) :
    unaryShellRadialChart T b n p =
      (signedParentCoordinates T b n (signedTubeParam₀ (xor (signedBranchPortSign T b n) true) q)).val := by
  apply congrArg (fun z : Parameters => (signedParentCoordinates T b n z).val)
  apply injective_toPair_parameter
  rw [shellNormalizedRead_coordinates,h]
  exact prototypeOpenChart_read _ _

/-- The genuine closed child is exactly the original radius-two disk in
the extended open chart. No continuation of a child mark is postulated. -/
theorem unaryShellRadialChart_child_iff (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : unaryRawRadialGuard T b n) :
    unaryShellRadialChart T b n p ∈ signedTube T b (n+1) ↔ ‖p.val.2‖ ≤ 2 := by
  let G := unaryShellRadialChart T b n
  let s := xor (signedBranchPortSign T b n) true
  have hguard := rawRadialClosedDisk_two_subset_unaryRawRadialGuard T b n hu
  have hc := signedParentCoordinates_preimage_child T b n hu
  constructor
  · intro hp
    have hr : shellNormalizedRead T b n p ∈ range (signedTubeParam₀ s) := by
      rw [← hc]
      exact hp
    obtain ⟨q,hq⟩ := hr
    let w : unaryRawRadialGuard T b n := ⟨toPair q,hguard (show ‖(q.2 : ℂ)‖ ≤ 2 from
      mem_closedBall_zero_iff.mp q.2.property)⟩
    have hw : G w = G p := by
      change unaryShellRadialChart T b n w = unaryShellRadialChart T b n p
      rw [unaryShellRadialChart_read_original T b n w q rfl,hq]
      rfl
    have hwp := congrArg Subtype.val ((unaryShellRadialChart_openEmbedding T b n).injective hw)
    rw [← hwp]
    exact mem_closedBall_zero_iff.mp q.2.property
  · intro h
    let q := closedParametersOfRaw ⟨p.val,h⟩
    rw [unaryShellRadialChart_read_original T b n p q rfl]
    change signedTubeParam₀ s q ∈ (fun y => (signedParentCoordinates T b n y).val) ⁻¹' signedTube T b (n+1)
    rw [hc]
    exact ⟨q,rfl⟩

/-- Its strict inner radius is exactly the ambient interior of that
actual closed child. -/
theorem unaryShellRadialChart_childInterior_iff (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : unaryRawRadialGuard T b n) :
    unaryShellRadialChart T b n p ∈ interior (signedTube T b (n+1)) ↔ ‖p.val.2‖ < 2 := by
  let e := unaryShellRadialChart T b n
  have hE := (unaryShellRadialChart_openEmbedding T b n).isOpenMap.preimage_interior_eq_interior_preimage
    e.continuous (signedTube T b (n+1))
  have he : e ⁻¹' signedTube T b (n+1) =
      (Subtype.val : unaryRawRadialGuard T b n → PrototypeAmbient) ⁻¹' rawRadialClosedDisk 2 := by
    ext q
    exact unaryShellRadialChart_child_iff T b n hu q
  rw [he,← (unaryRawRadialGuard_open T b n).isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage
    continuous_subtype_val] at hE
  have hR : interior (rawRadialClosedDisk 2) = rawRadialOpenDisk 2 := by
    have hc : rawRadialClosedDisk 2 = (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) 2 := by
      ext q
      simp [rawRadialClosedDisk]
    rw [hc,interior_prod_eq,interior_univ,interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)]
    ext q
    simp [rawRadialOpenDisk]
  rw [hR] at hE
  exact (Iff.of_eq (congrArg (fun R : Set (unaryRawRadialGuard T b n) => p ∈ R) hE))

end Poincare4D.ActualFrontier
