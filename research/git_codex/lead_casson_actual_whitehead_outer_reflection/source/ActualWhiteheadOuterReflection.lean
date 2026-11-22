import ActualUnaryFrontierIntrinsicObstruction
import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology CategoryTheory
open scoped ComplexConjugate
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open DifferentialGeometry.Topology (fundamentalGroupChangeBasepoint)

private def conjDisk (z : ↥(closedBall (0 : ℂ) 2)) : ↥(closedBall (0 : ℂ) 2) :=
  ⟨conj z.val, by simpa only [mem_closedBall_zero_iff, Complex.norm_conj] using z.property⟩

private theorem conjDisk_involutive : Function.Involutive conjDisk := fun z =>
  Subtype.ext (Complex.conj_conj z.val)

private theorem conjDisk_continuous : Continuous conjDisk :=
  (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _

/-- Complex normal reflection on the complete original parent solid torus. -/
def reflectPrototypeParent : Parameters ≃ₜ Parameters :=
  (Homeomorph.refl Real.Angle).prodCongr
    { toFun := conjDisk
      invFun := conjDisk
      left_inv := conjDisk_involutive
      right_inv := conjDisk_involutive
      continuous_toFun := conjDisk_continuous
      continuous_invFun := conjDisk_continuous }

theorem reflectPrototypeParent_signedTube (s : Bool) (p : Parameters) :
    reflectPrototypeParent (signedTubeParam₀ s p) = signedTubeParam₀ (!s) p := by
  cases s
  · rfl
  · exact Prod.ext rfl (Subtype.ext (Complex.conj_conj _))

/-- Reflection restricts to an actual homeomorphism of the two full closed
exteriors, including their original retained boundary faces. -/
def reflectPrototypeExterior (s : Bool) : prototypeExterior s ≃ₜ prototypeExterior (!s) := by
  have hRange : reflectPrototypeParent '' range (signedTubeParam₀ s) =
      range (signedTubeParam₀ (!s)) := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (reflectPrototypeParent_signedTube s x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, reflectPrototypeParent_signedTube s x⟩
  refine (reflectPrototypeParent.image _).trans (Homeomorph.setCongr ?_)
  rw [prototypeExterior, prototypeExterior, reflectPrototypeParent.image_compl,
    reflectPrototypeParent.image_interior, hRange]

theorem reflectPrototypeExterior_read (s : Bool) (p : prototypeExterior s) :
    (reflectPrototypeExterior s p).val = reflectPrototypeParent p.val := rfl

private def conjNormalSphere (z : LongitudeNormal) : LongitudeNormal :=
  ⟨conj z.val, by
    simpa only [mem_sphere_zero_iff_norm, Complex.norm_conj] using z.property⟩

private def conjNormalSphereHomeomorph : LongitudeNormal ≃ₜ LongitudeNormal where
  toFun := conjNormalSphere
  invFun := conjNormalSphere
  left_inv z := Subtype.ext (Complex.conj_conj z.val)
  right_inv z := Subtype.ext (Complex.conj_conj z.val)
  continuous_toFun := (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _

/-- The induced reflection in the original outer torus's phase coordinates. -/
def reflectOuterPhase : (Real.Angle × Real.Angle) ≃ₜ (Real.Angle × Real.Angle) :=
  (Homeomorph.refl Real.Angle).prodCongr
    (originalMeridianNormalHomeomorph.trans
      (conjNormalSphereHomeomorph.trans originalMeridianNormalHomeomorph.symm))

theorem reflectPrototypeExterior_outerMark (s : Bool) (q : Real.Angle × Real.Angle) :
    actualOuterBoundary (!s) (reflectOuterPhase q) =
      reflectPrototypeExterior s (actualOuterBoundary s q) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (originalMeridianNormalHomeomorph
        (originalMeridianNormalHomeomorph.symm
          (conjNormalSphere (originalMeridianNormalHomeomorph q.2)))).val =
      conj (originalMeridianNormal q.2).val
    rw [Homeomorph.apply_symm_apply]
    rfl

private theorem homeomorph_pi1_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Function.Injective (FundamentalGroup.map (e : C(X,Y)) x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  intro a b hab
  apply CategoryTheory.End.ext
  exact E.fullyFaithfulFunctor.map_injective
    (congrArg (fun z : FundamentalGroup Y (e x) => z.asHom) hab)

private theorem rebase_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (α : Path x y) :
    (FundamentalGroup.map f x).comp (fundamentalGroupChangeBasepoint α).toMonoidHom =
      (fundamentalGroupChangeBasepoint (α.map f.continuous)).toMonoidHom.comp
        (FundamentalGroup.map f y) := by
  apply MonoidHom.ext
  intro p
  apply CategoryTheory.End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦α⟧
  let F := FundamentalGroupoid.map f
  change F.map ((a ≫ p.asHom) ≫ CategoryTheory.Groupoid.inv a) =
    (F.map a ≫ F.map p.asHom) ≫ CategoryTheory.Groupoid.inv (F.map a)
  simp

private theorem reflect_outer_injective_at_original_base (s : Bool)
    (h : Function.Injective (FundamentalGroup.map (actualOuterBoundary s) innerPeripheralPhaseBase)) :
    Function.Injective (FundamentalGroup.map (actualOuterBoundary (!s)) innerPeripheralPhaseBase) := by
  let g := actualOuterBoundary (!s)
  let q := reflectOuterPhase innerPeripheralPhaseBase
  let u : C(Real.Angle × Real.Angle, Real.Angle × Real.Angle) := reflectOuterPhase.symm
  let v : C(prototypeExterior s, prototypeExterior (!s)) := reflectPrototypeExterior s
  have hu : u q = innerPeripheralPhaseBase := reflectOuterPhase.symm_apply_apply _
  have he : (v.comp (actualOuterBoundary s)).comp u = g := by
    apply ContinuousMap.ext
    intro x
    change reflectPrototypeExterior s (actualOuterBoundary s (reflectOuterPhase.symm x)) = g x
    rw [← reflectPrototypeExterior_outerMark, Homeomorph.apply_symm_apply]
  have hi : Function.Injective (FundamentalGroup.map (actualOuterBoundary s) (u q)) := hu ▸ h
  have hj := homeomorph_pi1_injective (reflectPrototypeExterior s) (actualOuterBoundary s (u q))
  have hk := homeomorph_pi1_injective reflectOuterPhase.symm q
  have hq : Function.Injective (FundamentalGroup.map g q) := by
    rw [← he]
    intro x y hxy
    rw [fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply,
      fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply] at hxy
    exact hk (hi (hj hxy))
  let α := PathConnectedSpace.somePath q innerPeripheralPhaseBase
  intro x y hxy
  apply (fundamentalGroupChangeBasepoint α).injective
  apply hq
  have hn := rebase_natural g α
  change ((FundamentalGroup.map g q).comp (fundamentalGroupChangeBasepoint α).toMonoidHom) x =
    ((FundamentalGroup.map g q).comp (fundamentalGroupChangeBasepoint α).toMonoidHom) y
  rw [hn]
  exact congrArg (fundamentalGroupChangeBasepoint (α.map g.continuous)) hxy

/-- The original two marked outer meridians have the same infinite-order
condition, even though reflection can move the specified torus basepoint. -/
theorem actualOuterMeridian_infiniteOrder_iff_reflection (s : Bool) :
    (∀ n : ℤ, actualOuterMeridian s ^ n = 1 → n = 0) ↔
      (∀ n : ℤ, actualOuterMeridian (!s) ^ n = 1 → n = 0) := by
  constructor
  · intro h
    exact (actualOuterBoundary_pi1_injective_iff (!s)).mp
      (reflect_outer_injective_at_original_base s ((actualOuterBoundary_pi1_injective_iff s).mpr h))
  · intro h
    have hr := reflect_outer_injective_at_original_base (!s)
      ((actualOuterBoundary_pi1_injective_iff (!s)).mpr h)
    cases s
    · exact (actualOuterBoundary_pi1_injective_iff false).mp hr
    · exact (actualOuterBoundary_pi1_injective_iff true).mp hr

/-- A proof for the positive signed prototype supplies both exact signed
meridian conditions of the branch obstruction. -/
theorem actualOuterMeridian_all_of_true_infiniteOrder
    (h : ∀ n : ℤ, actualOuterMeridian true ^ n = 1 → n = 0) :
    ∀ (s : Bool) (n : ℤ), actualOuterMeridian s ^ n = 1 → n = 0 := by
  intro s
  cases s
  · exact (actualOuterMeridian_infiniteOrder_iff_reflection true).mp h
  · exact h

end Poincare4D.ActualDesignDatum

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)
open ActualDesignDatum
open HalfSpaceCollar (E3)

/-- The actual unary-end chart obstruction from a single prototype group.
All tube addresses and the original representative stay fixed. -/
theorem not_mem_unaryFrontier_three_chart_of_positive_meridian
    {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    (h : ∀ n : ℤ, actualOuterMeridian true ^ n = 1 → n = 0)
    (c : OpenPartialHomeomorph (StandardFrontier T) E3) :
    Quot.mk (componentRel (standardEnds T)) a ∉ c.source :=
  not_mem_unaryFrontier_three_chart ha hu (actualOuterMeridian_all_of_true_infiniteOrder h) c

end Poincare4D.ActualFrontier
