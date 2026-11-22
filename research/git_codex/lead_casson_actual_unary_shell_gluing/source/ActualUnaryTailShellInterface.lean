import ActualUnaryTailShellExterior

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
  (prototypeExterior actualInnerBoundary InnerBoundaryParameters innerPeripheralBase
    actualInnerBoundary_pi1_injective wholeInnerBoundaryParameter parameterGauge_involutive
    fundamentalGroup_map_comp_apply signedCore_not_in_simplyConnected_region zeroTubeParam)
open ActualDepthDesign (stdPath)
open ActualBoundaryPsi (injective_signedTubeParam₀)

private theorem fundamentalGroup_homeomorph_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Injective (FundamentalGroup.map ⟨e,e.continuous⟩ x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  rw [← he] at ha ⊢
  have hq := congrArg FundamentalGroup.toPath ha
  change ⟦p.map e.continuous⟧ = ⟦Path.refl (e x)⟧ at hq
  obtain ⟨H⟩ := Quotient.exact hq
  let J : p.Homotopy (.refl x) :=
    { toFun := fun z => e.symm (H z)
      continuous_toFun := e.symm.continuous.comp H.continuous
      map_zero_left := fun t => (congrArg e.symm (H.apply_zero t)).trans (e.symm_apply_apply (p t))
      map_one_left := fun t => (congrArg e.symm (H.apply_one t)).trans (e.symm_apply_apply x)
      prop' := fun t u hu => (congrArg e.symm (H.eq_fst t hu)).trans (e.symm_apply_apply (p u)) }
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (show p.Homotopic (.refl x) from ⟨J⟩))

/-- The marked common torus injects on the actual shallower-shell side. -/
theorem signedClosedShellInnerMark_pi1_injective (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    Injective (FundamentalGroup.map (signedClosedShellInnerMark T b n hu) innerPeripheralBase) := by
  intro a c hac
  let s := xor (signedBranchPortSign T b n) true
  let e := signedClosedShellHomeomorph T b n hu
  let j : C(prototypeExterior s,signedClosedShell T b n) := ⟨e,e.continuous⟩
  have he : signedClosedShellInnerMark T b n hu = j.comp (actualInnerBoundary s) := rfl
  rw [he,fundamentalGroup_map_comp_apply,fundamentalGroup_map_comp_apply] at hac
  exact actualInnerBoundary_pi1_injective s
    (fundamentalGroup_homeomorph_injective e (actualInnerBoundary s innerPeripheralBase) hac)

/-- The other leg uses exactly the same common physical torus parameters
and the same basepoint. Its target is the actual next shell. -/
def adjacentSignedShellOuterMark (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    C(InnerBoundaryParameters,signedClosedShell T b (n+1)) :=
  ⟨fun p => ⟨(signedClosedShellInnerMark T b n hu p).val, by
    have hf : (signedClosedShellInnerMark T b n hu p).val ∈ frontier (signedTube T b (n+1)) := by
      rw [← range_signedClosedShellInnerMark T b n hu]
      exact ⟨p,rfl⟩
    rw [← signedClosedShell_inter_next_eq_frontier] at hf
    exact hf.2⟩,
    (continuous_subtype_val.comp (signedClosedShellInnerMark T b n hu).continuous).subtype_mk _⟩

theorem adjacentSignedShellOuterMark_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : InnerBoundaryParameters) :
    (adjacentSignedShellOuterMark T b n hu p).val =
      stdPath T (n+1) (b.val (n+1))
        (parameterGauge true (signedBranchPortSign T b n) (wholeInnerBoundaryParameter p)) :=
  signedClosedShellInnerMark_read T b n hu p

theorem range_adjacentSignedShellOuterMark_eq_overlap (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    range (fun p => (adjacentSignedShellOuterMark T b n hu p).val) =
      signedClosedShell T b n ∩ signedClosedShell T b (n+1) := by
  rw [signedClosedShell_inter_next_eq_frontier]
  exact range_signedClosedShellInnerMark T b n hu

/-- The exact common frontier, with the original port's pointwise marking. -/
def signedSharedTorusHomeomorph (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) :
    InnerBoundaryParameters ≃ₜ frontier (signedTube T b (n+1)) := by
  let f : InnerBoundaryParameters → frontier (signedTube T b (n+1)) :=
    fun p => ⟨(signedClosedShellInnerMark T b n hu p).val,by
      rw [← range_signedClosedShellInnerMark T b n hu]
      exact ⟨p,rfl⟩⟩
  have hi : Injective f := by
    intro p q h
    have hv := congrArg Subtype.val h
    change (signedParentCoordinates T b n
      (signedTubeParam₀ (xor (signedBranchPortSign T b n) true) (wholeInnerBoundaryParameter p))).val =
      (signedParentCoordinates T b n
        (signedTubeParam₀ (xor (signedBranchPortSign T b n) true) (wholeInnerBoundaryParameter q))).val at hv
    have hp := injective_signedTubeParam₀ _
      ((signedParentCoordinates T b n).injective (Subtype.ext hv))
    exact Prod.ext (congrArg (fun a : Parameters => a.1) hp)
      (Subtype.ext (congrArg (fun a : Parameters => (a.2 : ℂ)) hp))
  have hs : Surjective f := by
    intro x
    have hr := congrArg (fun s : Set Parameters => x.val ∈ s) (range_signedClosedShellInnerMark T b n hu)
    obtain ⟨p,hp⟩ := hr.mpr x.property
    exact ⟨p,Subtype.ext hp⟩
  have hc : Continuous f := (continuous_subtype_val.comp
    (signedClosedShellInnerMark T b n hu).continuous).subtype_mk _
  exact hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩)

theorem signedSharedTorusHomeomorph_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : InnerBoundaryParameters) :
    (signedSharedTorusHomeomorph T b n hu p).val =
      (signedClosedShellInnerMark T b n hu p).val := rfl

/-- Identify the normalized prototype core with the actual next child
core, with the original source gauge retained. -/
theorem signedUnaryChildCore_read (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (u : Real.Angle) :
    (signedParentCoordinates T b n (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)
      (zeroTubeParam u))).val =
      stdPath T (n+1) (b.val (n+1))
        (parameterGauge true (signedBranchPortSign T b n) (zeroTubeParam u)) := by
  rw [signedBranchChild_read T b n hu,parameterGauge_involutive,signedParentCoordinates_read]

/-- The actual signed core inside each unary shell's parent is still
geometrically essential after the precise original parent normalization. -/
theorem unaryChildCore_not_in_simplyConnected_region (T : LevelTree) (b : End T) (n : ℕ)
    {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (j : C(Z,signedTube T b n)) (hj : IsEmbedding j) :
    ¬ (∀ u : Real.Angle,
      signedParentCoordinates T b n (signedTubeParam₀ (xor (signedBranchPortSign T b n) true)
        (zeroTubeParam u)) ∈ range j) := by
  let e := signedParentCoordinates T b n
  let J : C(Z,Parameters) := ⟨fun z => e.symm (j z),e.symm.continuous.comp j.continuous⟩
  have hJ : IsEmbedding J := e.symm.isEmbedding.comp hj
  intro h
  apply signedCore_not_in_simplyConnected_region (xor (signedBranchPortSign T b n) true) J hJ
  intro u
  obtain ⟨z,hz⟩ := h u
  refine ⟨z,?_⟩
  change e.symm (j z) = _
  rw [hz,e.symm_apply_apply]

end Poincare4D.ActualFrontier
