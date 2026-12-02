import ActualUnaryTailShellCoordinates
import ActualWhiteheadInnerPeripheralInjective

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDesignDatum
  (prototypeExterior signedTube_mark_mem_exterior signedTube_strict_mem_interior actualInnerBoundary InnerBoundaryParameters innerPeripheralBase
    actualInnerBoundary_pi1_injective wholeInnerBoundaryParameter parameterGauge_involutive
    fundamentalGroup_map_comp_apply signedCore_not_in_simplyConnected_region zeroTubeParam)
open ActualDepthDesign (stdPath injective_stdPath)

private theorem subtype_preimage_interior_eq_of_subset_interior {X : Type*}
    [TopologicalSpace X] {A B : Set X} (h : B ⊆ interior A) :
    (Subtype.val : A → X) ⁻¹' interior B = interior ((Subtype.val : A → X) ⁻¹' B) := by
  apply le_antisymm (preimage_interior_subset_interior_preimage continuous_subtype_val)
  intro z hz
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := (Subtype.val : A → X) ⁻¹' B))
  have hzB : z.val ∈ B :=
    show z ∈ (Subtype.val : A → X) ⁻¹' B from interior_subset hz
  have hzO : z.val ∈ O := by
    change z ∈ (Subtype.val : A → X) ⁻¹' O
    rw [hEq]
    exact hz
  have hSub : O ∩ interior A ⊆ B := by
    intro x hx
    let y : A := ⟨x,interior_subset hx.2⟩
    have hy : y ∈ (Subtype.val : A → X) ⁻¹' O := hx.1
    rw [hEq] at hy
    exact show y ∈ (Subtype.val : A → X) ⁻¹' B from interior_subset hy
  exact interior_maximal hSub (hO.inter isOpen_interior) ⟨hzO,h hzB⟩

theorem signedParentCoordinates_preimage_child (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    (fun p => (signedParentCoordinates T b n p).val) ⁻¹' signedTube T b (n+1) =
      range (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)) := by
  rw [signedBranchChild_range_read T b n hu]
  have hi : Injective (stdPath T n (b.val n) ∘ unaryRadialCoordinates) :=
    (injective_stdPath T n _).comp unaryRadialCoordinates.injective
  change (stdPath T n (b.val n) ∘ unaryRadialCoordinates) ⁻¹' _ = _
  exact preimage_image_eq _ hi

theorem signedParentCoordinates_preimage_child_interior (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    (fun p => (signedParentCoordinates T b n p).val) ⁻¹' interior (signedTube T b (n+1)) =
      interior (range (signedTubeParam₀ (xor (signedBranchPortSign T b n) true))) := by
  let e := signedParentCoordinates T b n
  let v : signedTube T b n → Parameters := Subtype.val
  change e ⁻¹' (v ⁻¹' interior (signedTube T b (n+1))) = _
  rw [subtype_preimage_interior_eq_of_subset_interior (signedTube_succ_interior T b n),
    e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous]
  exact congrArg interior (signedParentCoordinates_preimage_child T b n hu)

private def subtypeDiffHomeomorph {X : Type*} [TopologicalSpace X] (A B : Set X) :
    {p : A // p.val ∉ B} ≃ₜ (A \ B : Set X) where
  toFun x := ⟨x.val.val,x.val.property,x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The literal one-step shell is exactly the original signed prototype
exterior in full closed parent coordinates, including both marked rims. -/
def signedClosedShellHomeomorph (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    prototypeExterior (xor (signedBranchPortSign T b n) true) ≃ₜ signedClosedShell T b n :=
  ((signedParentCoordinates T b n).subtype (fun p => by
    change (p ∉ interior (range (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)))) ↔
      (p ∉ (fun a => (signedParentCoordinates T b n a).val) ⁻¹' interior (signedTube T b (n+1)))
    rw [signedParentCoordinates_preimage_child_interior T b n hu])).trans
    (subtypeDiffHomeomorph _ _)

theorem signedClosedShellHomeomorph_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : prototypeExterior (xor (signedBranchPortSign T b n) true)) :
    (signedClosedShellHomeomorph T b n hu p).val = (signedParentCoordinates T b n p.val).val :=
  rfl

theorem signedFiniteShell_inter_next_eq_frontier (T : LevelTree) (b : End T) (d e : ℕ) :
    signedFiniteShell T b d e ∩ signedClosedShell T b (d+e+1) =
      frontier (signedTube T b (d+e+1)) := by
  rw [frontier,(signedTube_compact T b _).isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₂.1,h₁.2⟩
  · rintro ⟨hx,hnot⟩
    exact ⟨⟨signedTube_antitone T b (by omega) hx,hnot⟩,
      ⟨hx,fun h => hnot (signedTube_succ_interior T b _ (interior_subset h))⟩⟩

theorem signedClosedShell_inter_next_eq_frontier (T : LevelTree) (b : End T) (n : ℕ) :
    signedClosedShell T b n ∩ signedClosedShell T b (n+1) =
      frontier (signedTube T b (n+1)) :=
  signedFiniteShell_inter_next_eq_frontier T b n 0

/-- The actual original inner torus in the literal shell. -/
def signedClosedShellInnerMark (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    C(InnerBoundaryParameters,signedClosedShell T b n) :=
  ⟨fun p => signedClosedShellHomeomorph T b n hu
      (actualInnerBoundary (xor (signedBranchPortSign T b n) true) p),
    (signedClosedShellHomeomorph T b n hu).continuous.comp
      (actualInnerBoundary (xor (signedBranchPortSign T b n) true)).continuous⟩

theorem signedClosedShellInnerMark_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : InnerBoundaryParameters) :
    (signedClosedShellInnerMark T b n hu p).val =
      stdPath T (n+1) (b.val (n+1))
        (parameterGauge true (signedBranchPortSign T b n) (wholeInnerBoundaryParameter p)) := by
  change (signedParentCoordinates T b n (signedTubeParam₀
    (xor (signedBranchPortSign T b n) true) (wholeInnerBoundaryParameter p))).val = _
  rw [signedBranchChild_read T b n hu,parameterGauge_involutive,signedParentCoordinates_read]

theorem range_signedClosedShellInnerMark (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    range (fun p => (signedClosedShellInnerMark T b n hu p).val) =
      frontier (signedTube T b (n+1)) := by
  let e := signedParentCoordinates T b n
  let s := xor (signedBranchPortSign T b n) true
  have hc := signedParentCoordinates_preimage_child T b n hu
  have hi := signedParentCoordinates_preimage_child_interior T b n hu
  rw [frontier,(signedTube_compact T b _).isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change ((e (signedTubeParam₀ s (wholeInnerBoundaryParameter p))).val ∈ signedTube T b (n+1) ∧
      (e (signedTubeParam₀ s (wholeInnerBoundaryParameter p))).val ∉ interior (signedTube T b (n+1)))
    constructor
    · change signedTubeParam₀ s (wholeInnerBoundaryParameter p) ∈
        (fun q => (signedParentCoordinates T b n q).val) ⁻¹' signedTube T b (n+1)
      rw [hc]
      exact ⟨_,rfl⟩
    · change signedTubeParam₀ s (wholeInnerBoundaryParameter p) ∉
        (fun q => (signedParentCoordinates T b n q).val) ⁻¹' interior (signedTube T b (n+1))
      rw [hi]
      exact signedTube_mark_mem_exterior s _ (mem_sphere_zero_iff_norm.mp p.2.property)
  · rintro ⟨hx,hnot⟩
    have hp : x ∈ signedTube T b n := interior_subset (signedTube_succ_interior T b n hx)
    let a : Parameters := e.symm ⟨x,hp⟩
    have hEa : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hp⟩)
    have hR : a ∈ range (signedTubeParam₀ s) := by
      rw [← hc]
      change (e a).val ∈ signedTube T b (n+1)
      rwa [hEa]
    obtain ⟨w,hw⟩ := hR
    have hnorm : ‖(w.2 : ℂ)‖ = 2 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp w.2.property)
      by_contra h
      have hlt : ‖(w.2 : ℂ)‖ < 2 := lt_of_not_ge h
      have hm := signedTube_strict_mem_interior s w hlt
      rw [hw,← hi] at hm
      change (e a).val ∈ interior (signedTube T b (n+1)) at hm
      exact hnot (hEa ▸ hm)
    let p : InnerBoundaryParameters := (w.1,⟨w.2.val,mem_sphere_zero_iff_norm.mpr hnorm⟩)
    refine ⟨p,?_⟩
    change (e (signedTubeParam₀ s (wholeInnerBoundaryParameter p))).val = x
    rw [show wholeInnerBoundaryParameter p = w from rfl,hw,hEa]

end Poincare4D.ActualFrontier
