import ActualUnaryTailShellInterface
import ActualWhiteheadOuterGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology Metric CategoryTheory
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open ActualBoundaryPsi (continuous_parameterGauge)
open ActualDesignDatum

private theorem gauge_preserves_radius (b : Bool) (x : Parameters) :
    ‖((parameterGauge true b x).2 : ℂ)‖ = ‖(x.2 : ℂ)‖ := by
  cases b <;> simp [parameterGauge]

private def gaugeBoundary (b : Bool) (p : InnerBoundaryParameters) : InnerBoundaryParameters :=
  let q := parameterGauge true b (wholeInnerBoundaryParameter p)
  (q.1,⟨q.2.val, mem_sphere_zero_iff_norm.mpr (by
    rw [gauge_preserves_radius]
    exact mem_sphere_zero_iff_norm.mp p.2.property)⟩)

private theorem gaugeBoundary_read (b : Bool) (p : InnerBoundaryParameters) :
    wholeInnerBoundaryParameter (gaugeBoundary b p) =
      parameterGauge true b (wholeInnerBoundaryParameter p) := rfl

private theorem injective_wholeInnerBoundaryParameter : Injective wholeInnerBoundaryParameter := by
  intro x y h
  exact Prod.ext (congrArg (fun p : Parameters => p.1) h)
    (Subtype.ext (congrArg (fun p : Parameters => p.2.val) h))

private theorem gaugeBoundary_involutive (b : Bool) : Involutive (gaugeBoundary b) := by
  intro p
  apply injective_wholeInnerBoundaryParameter
  rw [gaugeBoundary_read,gaugeBoundary_read,parameterGauge_involutive]

private theorem continuous_gaugeBoundary (b : Bool) : Continuous (gaugeBoundary b) := by
  let q := parameterGauge true b ∘ wholeInnerBoundaryParameter
  have hq : Continuous q := (continuous_parameterGauge _ _).comp continuous_wholeInnerBoundaryParameter
  exact (continuous_fst.comp hq).prodMk ((continuous_subtype_val.comp (continuous_snd.comp hq)).subtype_mk _)

def adjacentOuterPhaseChart (b : Bool) : InnerBoundaryParameters ≃ₜ Real.Angle × Real.Angle :=
  (show InnerBoundaryParameters ≃ₜ InnerBoundaryParameters from
    { toEquiv := (gaugeBoundary_involutive b).toPerm (gaugeBoundary b)
      continuous_toFun := continuous_gaugeBoundary b
      continuous_invFun := continuous_gaugeBoundary b }).trans originalInnerPhaseHomeomorph.symm

theorem actualOuterBoundary_phaseChart_read (s g : Bool) (p : InnerBoundaryParameters) :
    (actualOuterBoundary s (adjacentOuterPhaseChart g p)).val =
      parameterGauge true g (wholeInnerBoundaryParameter p) := by
  change wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph
    (originalInnerPhaseHomeomorph.symm (gaugeBoundary g p))) = _
  rw [Homeomorph.apply_symm_apply,gaugeBoundary_read]

/-- The original shared mark is carried to the original exterior's outside
by the actual parent coordinate normalization and the exact signed source gauge. -/
theorem adjacentSignedShellOuterMark_factors (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1) :
    adjacentSignedShellOuterMark T b n hn =
      (⟨signedClosedShellHomeomorph T b (n+1) hn',
        (signedClosedShellHomeomorph T b (n+1) hn').continuous⟩ : C(_, _)).comp
        ((actualOuterBoundary (xor (signedBranchPortSign T b (n+1)) true)).comp
          ⟨adjacentOuterPhaseChart (signedBranchPortSign T b n),
            (adjacentOuterPhaseChart (signedBranchPortSign T b n)).continuous⟩) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  rw [adjacentSignedShellOuterMark_read]
  change _ = (signedClosedShellHomeomorph T b (n+1) hn'
    (actualOuterBoundary _ (adjacentOuterPhaseChart _ p))).val
  rw [signedClosedShellHomeomorph_read,actualOuterBoundary_phaseChart_read,signedParentCoordinates_outer]
  rw [gauge_preserves_radius]
  exact mem_sphere_zero_iff_norm.mp p.2.property

private theorem homeo_pi1_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Bijective (FundamentalGroup.map ⟨e,e.continuous⟩ x) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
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
  · intro a
    obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
    have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
    let q := (p.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
    refine ⟨FundamentalGroup.fromPath ⟦q⟧,?_⟩
    rw [← he]
    change FundamentalGroup.fromPath ⟦q.map e.continuous⟧ = _
    apply congrArg (fun p => FundamentalGroup.fromPath ⟦p⟧)
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)

private def basedPathIso {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y := (Groupoid.isoEquivHom ..).symm ⟦p⟧

private theorem map_baseChange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x u) := by
  have he : (FundamentalGroupoid.map f).mapIso (basedPathIso p) = basedPathIso (p.map f.continuous) := by
    apply Iso.ext
    rfl
  change (FundamentalGroupoid.map f).mapEnd _ ((basedPathIso p).conj u) =
    (basedPathIso (p.map f.continuous)).conj ((FundamentalGroupoid.map f).mapEnd _ u)
  rw [← he]
  apply End.ext
  change (FundamentalGroupoid.map f).map ((basedPathIso p).inv ≫ u.asHom ≫ (basedPathIso p).hom) =
    (FundamentalGroupoid.map f).map (basedPathIso p).inv ≫
      (FundamentalGroupoid.map f).map u.asHom ≫ (FundamentalGroupoid.map f).map (basedPathIso p).hom
  simp only [Functor.map_comp]

private theorem map_baseChange_injective_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) :
    Injective (FundamentalGroup.map f x) ↔ Injective (FundamentalGroup.map f y) := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let r := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  have hmap (u : FundamentalGroup X x) : FundamentalGroup.map f y (e u) = r (FundamentalGroup.map f x u) :=
    map_baseChange f p u
  constructor
  · intro hi a b h
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [hmap,hmap] at h
    exact congrArg e (hi (r.injective h))
  · intro hi a b h
    apply e.injective
    apply hi
    rw [hmap,hmap,h]

/-- At the exact shared source mark, the later shell's boundary inclusion
is injective exactly when the explicit standard outer meridian has infinite order. -/
theorem adjacentSignedShellOuterMark_pi1_injective_iff (T : LevelTree) (b : End T) (n : ℕ)
    (hn : T.kinkCount n (b.val n) = 1) (hn' : T.kinkCount (n+1) (b.val (n+1)) = 1) :
    Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b n hn) innerPeripheralBase) ↔
      (∀ k : ℤ, actualOuterMeridian (xor (signedBranchPortSign T b (n+1)) true) ^ k = 1 → k = 0) := by
  rw [adjacentSignedShellOuterMark_factors T b n hn hn']
  let E := signedClosedShellHomeomorph T b (n+1) hn'
  let M := adjacentOuterPhaseChart (signedBranchPortSign T b n)
  let f := actualOuterBoundary (xor (signedBranchPortSign T b (n+1)) true)
  let M' : C(InnerBoundaryParameters,Real.Angle × Real.Angle) := ⟨M,M.continuous⟩
  let E' : C(_,signedClosedShell T b (n+1)) := ⟨E,E.continuous⟩
  let x := M innerPeripheralBase
  let path := PathConnectedSpace.somePath innerPeripheralPhaseBase x
  have h (u : FundamentalGroup InnerBoundaryParameters innerPeripheralBase) :
      FundamentalGroup.map (E'.comp (f.comp M')) innerPeripheralBase u =
        FundamentalGroup.map E' (f x) (FundamentalGroup.map f x (FundamentalGroup.map M' innerPeripheralBase u)) := by
    rw [fundamentalGroup_map_comp_apply,fundamentalGroup_map_comp_apply]
    rfl
  change Injective (FundamentalGroup.map (E'.comp (f.comp M')) innerPeripheralBase) ↔ _
  rw [← actualOuterBoundary_pi1_injective_iff, map_baseChange_injective_iff f path]
  constructor
  · intro hi a b hab
    obtain ⟨a,rfl⟩ := (homeo_pi1_bijective M innerPeripheralBase).2 a
    obtain ⟨b,rfl⟩ := (homeo_pi1_bijective M innerPeripheralBase).2 b
    apply congrArg (FundamentalGroup.map M' innerPeripheralBase)
    apply hi
    rw [h,h,hab]
  · intro hi a b hab
    rw [h,h] at hab
    exact (homeo_pi1_bijective M innerPeripheralBase).1
      (hi ((homeo_pi1_bijective E (f x)).1 hab))

end Poincare4D.ActualFrontier
