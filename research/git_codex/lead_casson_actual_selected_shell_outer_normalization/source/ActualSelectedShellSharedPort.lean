import ActualSelectedShellMarks

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Topology Function CategoryTheory
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (parameterGauge)
open ActualDepthDesign (stdPath)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase innerPeripheralPhaseBase
  wholeInnerBoundaryParameter originalInnerPhaseHomeomorph actualOuterMeridian
  fundamentalGroup_map_comp_apply)

def multiChildOuterMark (T : LevelTree) (n : ℕ) (v : Vertex T n) (g : Bool) :
    C(InnerBoundaryParameters,multiChildShell T n v) :=
  (multiChildOuterPhaseMark T n v).comp
    ⟨adjacentOuterPhaseChart g,(adjacentOuterPhaseChart g).continuous⟩

theorem multiChildOuterMark_read (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (g : Bool) (p : InnerBoundaryParameters) :
    (multiChildOuterMark T n v g p).val =
      stdPath T n v (parameterGauge true g (wholeInnerBoundaryParameter p)) := by
  change (multiChildOuterPhaseMark T n v (adjacentOuterPhaseChart g p)).val = _
  rw [multiChildOuterPhaseMark_read]
  exact congrArg (stdPath T n v) (actualOuterBoundary_phaseChart_read false g p)

/-- Both shell maps on a genuine next vertex read identically on every
parameter, including the common basepoint. -/
theorem adjacentMultiChildOuterMark_matches_inner (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (p : InnerBoundaryParameters) :
    (multiChildOuterMark T (n+1) (portChild T n v k) (T.sign n v k) p).val =
      (multiChildInnerMark T n v k p).val := by
  rw [multiChildOuterMark_read,multiChildInnerMark_read]

private def pathIsoForOuterMark {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  (Groupoid.isoEquivHom ..).symm ⟦p⟧

private theorem map_baseChange_outerMark {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x u) := by
  have he : (FundamentalGroupoid.map f).mapIso (pathIsoForOuterMark p) =
      pathIsoForOuterMark (p.map f.continuous) := by
    apply Iso.ext
    rfl
  change (FundamentalGroupoid.map f).mapEnd _ ((pathIsoForOuterMark p).conj u) =
    (pathIsoForOuterMark (p.map f.continuous)).conj ((FundamentalGroupoid.map f).mapEnd _ u)
  rw [← he]
  apply End.ext
  change (FundamentalGroupoid.map f).map
    ((pathIsoForOuterMark p).inv ≫ u.asHom ≫ (pathIsoForOuterMark p).hom) =
    (FundamentalGroupoid.map f).map (pathIsoForOuterMark p).inv ≫
      (FundamentalGroupoid.map f).map u.asHom ≫ (FundamentalGroupoid.map f).map (pathIsoForOuterMark p).hom
  simp only [Functor.map_comp]

private theorem injective_map_at_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (h : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map f y) := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let r := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  intro a b hab
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  have ha := map_baseChange_outerMark f p a
  have hb := map_baseChange_outerMark f p b
  rw [ha,hb] at hab
  exact congrArg e (h (r.injective hab))

private theorem injective_homeomorph_map_for_mark {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Injective (FundamentalGroup.map ⟨e,e.continuous⟩ x) := by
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

/-- The actual incoming mark on a finite exposed shell injects on π₁
under the exact selected prototype meridian condition. -/
theorem multiChildOuterMark_pi1_injective_of_meridian (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (g : Bool)
    (hmer : ∀ e : ℤ, actualOuterMeridian (xor (T.sign n v k) true) ^ e = 1 → e = 0) :
    Injective (FundamentalGroup.map (multiChildOuterMark T n v g) innerPeripheralBase) := by
  let E := adjacentOuterPhaseChart g
  let f := multiChildOuterPhaseMark T n v
  have h := multiChildOuterPhaseMark_pi1_injective_of_meridian T n v k hmer
  let p := PathConnectedSpace.somePath innerPeripheralPhaseBase (E innerPeripheralBase)
  have hf := injective_map_at_path f p h
  intro a b hab
  change FundamentalGroup.map (f.comp ⟨E,E.continuous⟩) _ a =
    FundamentalGroup.map (f.comp ⟨E,E.continuous⟩) _ b at hab
  rw [fundamentalGroup_map_comp_apply,fundamentalGroup_map_comp_apply] at hab
  exact injective_homeomorph_map_for_mark E innerPeripheralBase (hf hab)

end Poincare4D.ActualFrontier
