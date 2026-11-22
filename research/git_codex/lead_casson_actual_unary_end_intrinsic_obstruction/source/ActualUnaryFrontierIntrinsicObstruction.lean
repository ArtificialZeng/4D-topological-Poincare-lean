import ActualUnaryPuncturedInjection
import ActualUnaryShellVanKampen
import ActualEndPuncturedControl

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)
open HalfSpaceCollar (E3)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def originalInnerLongitude : Path innerPeripheralBase innerPeripheralBase :=
  innerLongitudeGenerator.map originalInnerPhaseHomeomorph.continuous

private theorem originalInnerLongitude_class_ne_one :
    FundamentalGroup.fromPath ⟦originalInnerLongitude⟧ ≠ 1 := by
  let R : C(InnerBoundaryParameters, Real.Angle) :=
    (oldCorePhaseDetector true).comp
      ⟨originalInnerPhaseHomeomorph.symm, originalInnerPhaseHomeomorph.symm.continuous⟩
  have hw : angularLoopWinding (originalInnerLongitude.map R.continuous) = 1 := by
    refine (angularLoopWinding_eq_of_pointwise
      (b := innerLongitudeGenerator.map (oldCorePhaseDetector true).continuous) ?_).trans
      (oldCore_longitude_winding true)
    intro t
    change oldCorePhaseDetector true
      (originalInnerPhaseHomeomorph.symm (originalInnerPhaseHomeomorph (innerLongitudeGenerator t))) =
      oldCorePhaseDetector true (innerLongitudeGenerator t)
    rw [Homeomorph.symm_apply_apply]
  intro h
  have hz := congrArg
    (fun g => angleWindingHom (R innerPeripheralBase) (FundamentalGroup.map R innerPeripheralBase g)) h
  rw [map_one, map_one] at hz
  change Multiplicative.ofAdd (angularLoopWinding (originalInnerLongitude.map R.continuous)) = 1 at hz
  rw [hw] at hz
  have he := congrArg (Multiplicative.toAdd : Multiplicative ℤ → ℤ) hz
  norm_num at he

/-- The actual marked longitude on the inner torus of a deeper closed shell,
read in the very same quotient frontier. -/
def signedPuncturedMarkedLongitude
    {T : LevelTree} {b : End T} {a : Parameters} {d k : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d) (hdk : d < k) :
    Path
      ((signedClosedShellToPuncturedNeighborhood ha hu hdk
        (signedClosedShellInnerMark T b k (hu k hdk.le) innerPeripheralBase)).val)
      ((signedClosedShellToPuncturedNeighborhood ha hu hdk
        (signedClosedShellInnerMark T b k (hu k hdk.le) innerPeripheralBase)).val) :=
  (((originalInnerLongitude.map (signedClosedShellInnerMark T b k (hu k hdk.le)).continuous).map
    (signedClosedShellToPuncturedNeighborhood ha hu hdk).continuous).map continuous_subtype_val)

/-- Every neighborhood of the original marked end contains a literal deeper
longitude that cannot contract in the fixed original punctured neighborhood. -/
theorem exists_persistent_markedLongitude_in_any_open
    {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    (hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0)
    {U : Set (StandardFrontier T)} (hU : IsOpen U) (hp : Quot.mk (componentRel (standardEnds T)) a ∈ U) :
    ∃ (k : ℕ) (hdk : d < k),
      (∀ t, signedPuncturedMarkedLongitude ha hu hdk t ∈
        U \ {Quot.mk (componentRel (standardEnds T)) a}) ∧
      ¬ ∃ H : (signedPuncturedMarkedLongitude ha hu hdk).Homotopy (.refl _),
        ∀ t, H t ∈ signedPuncturedNeighborhood T b d a := by
  obtain ⟨n, hn⟩ := signedFrontierNeighborhood_cofinal ha hU hp
  let k := max d n + 1
  have hdk : d < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hnk : n < k := Nat.lt_succ_of_le (le_max_right _ _)
  let mark := signedClosedShellInnerMark T b k (hu k hdk.le)
  let z := mark innerPeripheralBase
  let f := signedClosedShellToPuncturedNeighborhood ha hu hdk
  let p : Path z z := originalInnerLongitude.map mark.continuous
  let p₁ : Path (f z) (f z) := p.map f.continuous
  refine ⟨k, hdk, ?_, ?_⟩
  · intro t
    have hs := signedClosedShell_subset_signedPuncturedSource T b hnk (p t).property
    have hmem : (f (p t)).val ∈ signedPuncturedNeighborhood T b n a := by
      rw [signedClosedShellToPuncturedNeighborhood_read]
      change (p t).val ∈ Quot.mk (componentRel (standardEnds T)) ⁻¹' signedPuncturedNeighborhood T b n a
      rwa [signedPuncturedNeighborhood_preimage ha]
    exact ⟨hn hmem.1, hmem.2⟩
  · rintro ⟨H, hH⟩
    let J : p₁.Homotopy (.refl (f z)) :=
      { toFun := fun q => ⟨H q, hH q⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (H.apply_zero t)
        map_one_left := fun t => Subtype.ext (H.apply_one t)
        prop' := fun s t ht => Subtype.ext (H.eq_fst s ht) }
    have hnul : FundamentalGroup.map f z (FundamentalGroup.fromPath ⟦p⟧) = 1 :=
      congrArg FundamentalGroup.fromPath
        (Quotient.sound (show p₁.Homotopic (.refl (f z)) from ⟨J⟩))
    have hfinj := signedClosedShell_pi1_injective_in_puncturedNeighborhood ha hu hdk
      (signedFiniteShell_pathConnected T b d hu)
      (fun j hj => signedClosedShell_pathConnected T b j (hu j hj))
      (fun e => unaryClosedShellBasedPushout T b d e hu) hmer z
    have hpnull := hfinj (hnul.trans (map_one _).symm)
    exact originalInnerLongitude_class_ne_one
      (signedClosedShellInnerMark_pi1_injective T b k (hu k hdk.le)
        (hpnull.trans (map_one _).symm))

/-- The original quotient point on an eventual unary branch cannot lie in
the source of an intrinsic three-dimensional chart. -/
theorem not_mem_unaryFrontier_three_chart
    {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    (hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0)
    (c : OpenPartialHomeomorph (StandardFrontier T) E3) :
    Quot.mk (componentRel (standardEnds T)) a ∉ c.source := by
  intro hp
  obtain ⟨U, hU, hpU, hsub, hsc⟩ := exists_puncturedThreeChartNeighborhood c hp
    (isOpen_signedFrontierNeighborhood T b d) (mem_signedFrontierNeighborhood ha d)
  obtain ⟨k, hdk, hloop, hessential⟩ := exists_persistent_markedLongitude_in_any_open ha hu hmer hU hpU
  obtain ⟨H, hH⟩ := exists_homotopy_in_simplyConnected_set hsc
    (signedPuncturedMarkedLongitude ha hu hdk) hloop
  exact hessential ⟨H, fun t => ⟨hsub (hH t).1, (hH t).2⟩⟩

end Poincare4D.ActualFrontier
