import PushoutPi1Replacement
import FiniteNormalChartKernel

/-! Actual inclusion-induced fundamental-group maps for an open cover.
No simply-connected ambient space or desired target isomorphism is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology CategoryTheory

namespace Poincare4D.OpenCoverPi1Replacement
open DifferentialGeometry.Topology.VanKampen
open ComplementMeridians.FiniteNormalChartSurjectivity
open ComplementMeridians.FiniteNormalChartKernel
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The existing based van Kampen pushout, at one literal point of U ∩ V.
Bijectivity of the ACTUAL overlap-to-right inclusion implies bijectivity
of the ACTUAL left-to-ambient inclusion. -/
theorem openCover_based_left_bijective
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hinter : Function.Bijective (fundamentalGroupInterToRight U V x hx)) :
    Function.Bijective (fundamentalGroupLeftToAmbient U x hx.1) := by
  exact pushout_left_bijective_of_right_bijective _ _ _ _
    (fundamentalGroup_isPushout U V hU hV hcover x hx) hinter

/-- The based theorem with literal ContinuousMap inclusions and no
basepoint casts in its input or output. -/
theorem openCover_left_bijective_at_overlap
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (y : ↑(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient U)
      (⟨y.val, y.property.1⟩ : U)) := by
  have hright : Function.Bijective
      (fundamentalGroupInterToRight U V y.val y.property) := by
    change Function.Bijective (FundamentalGroup.mapOfEq (interToRight U V) rfl)
    rwa [mapOfEq_rfl]
  have hleft := openCover_based_left_bijective U V hU hV hcover
    y.val y.property hright
  change Function.Bijective (FundamentalGroup.mapOfEq (subsetToAmbient U) rfl) at hleft
  rwa [mapOfEq_rfl] at hleft

/-- The chosen basepoint of U may be anywhere in U. Only the right
inclusion at ONE point of the intersection is required to be bijective. -/
theorem openCover_left_bijective
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (y : ↑(U ∩ V))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y))
    (x : U) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient U) x) := by
  have hb := openCover_left_bijective_at_overlap U V hU hV hcover y hinter
  let p := PathConnectedSpace.somePath (⟨y.val, y.property.1⟩ : U) x
  exact ⟨injective_at_other_basepoint _ p hb.injective,
    surjective_at_other_basepoint _ p hb.surjective⟩

/-- Project the fundamental groupoid to its actual path components. -/
private def pathComponentFunctor (Y : Type u) [TopologicalSpace Y] :
    FundamentalGroupoid Y ⥤ Discrete (ZerothHomotopy Y) where
  obj z := Discrete.mk (ZerothHomotopy.mk z.as)
  map p := Discrete.eqToHom (ZerothHomotopy.sound p.out)

/-- An open cover with nonempty path-connected intersection cannot make
previously distinct path components of U join. This uses the existing full
fundamental-groupoid van Kampen extension, not simple connectivity. In fact
no path connectedness of V is needed for this topological conclusion. -/
theorem pathConnectedSpace_left_of_open_cover
    [PathConnectedSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hover : IsPathConnected (U ∩ V)) : PathConnectedSpace U := by
  classical
  obtain ⟨y, hy⟩ := hover.nonempty
  let yU : U := ⟨y, hy.1⟩
  -- The standard discrete groupoid structure is local: its optional mathlib
  -- object is absent from the inherited bank, so no reference is rebuilt.
  let : Groupoid (Discrete (ZerothHomotopy U)) := {
    inv := fun h => ⟨h.1.symm⟩ }
  let L := pathComponentFunctor U
  let R : FundamentalGroupoid V ⥤ Discrete (ZerothHomotopy U) :=
    (Functor.const _).obj (Discrete.mk (ZerothHomotopy.mk yU))
  have hcompat : FundamentalGroupoid.map (interToLeft U V) ⋙ L =
      FundamentalGroupoid.map (interToRight U V) ⋙ R := by
    apply CategoryTheory.Functor.ext
    · intro a b p
      apply Subsingleton.elim
    · intro z
      apply Discrete.ext
      change ZerothHomotopy.mk (⟨z.as.val, z.as.property.1⟩ : U) =
        ZerothHomotopy.mk yU
      have hj := (hover.joinedIn _ z.as.property _ hy).mono inter_subset_left
      exact Quotient.sound hj.joined_subtype
  let F : LocalFunctorData U V (Discrete (ZerothHomotopy U)) :=
    ⟨L, R, hcompat⟩
  let E := F.extension hU hV hcover
  refine ⟨⟨yU⟩, ?_⟩
  intro a b
  let p := PathConnectedSpace.somePath a.val b.val
  let m : E.obj (FundamentalGroupoid.mk a.val) ⟶
      E.obj (FundamentalGroupoid.mk b.val) :=
    E.map (Path.Homotopic.Quotient.mk p)
  have he := Discrete.eq_of_hom m
  change (F.gluedObj hcover a.val).as = (F.gluedObj hcover b.val).as at he
  rw [F.gluedObj_eq_left hcover a.property,
    F.gluedObj_eq_left hcover b.property] at he
  exact Quotient.exact he

/-- The left path-connectedness needed by the based group theorem is
produced internally from the ambient space and the actual overlap. -/
theorem openCover_left_bijective_of_pathConnected_ambient
    [PathConnectedSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (y : ↑(U ∩ V))
    (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y))
    (x : U) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient U) x) := by
  let : PathConnectedSpace U := pathConnectedSpace_left_of_open_cover U V hU hV hcover
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  exact openCover_left_bijective U V hU hV hcover y hinter x

/-- Genuine simply-connectedness propagation. Ambient simple connectivity
is used only in this corollary; the preceding bijection works for arbitrary
fundamental groups. Left path connectedness is proved, not assumed. -/
theorem simplyConnectedSpace_left_of_open_cover_right_bijective
    [SimplyConnectedSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (y : ↑(U ∩ V))
    (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y)) :
    SimplyConnectedSpace U := by
  let : PathConnectedSpace U := pathConnectedSpace_left_of_open_cover U V hU hV hcover
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x γ
  have hi := (openCover_left_bijective U V hU hV hcover y hinter x).injective
  have he : (End.of (Path.Homotopic.Quotient.mk γ) : FundamentalGroup U x) = 1 :=
    hi (Subsingleton.elim _ _)
  exact Quotient.exact (congrArg End.asHom he)

end Poincare4D.OpenCoverPi1Replacement
