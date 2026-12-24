import Submission.P4D.Port436
import Submission.P4D.Poincare4D.MappingCylinderFreeEndHEP
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

/-!
Immediate consumer: boundary-relative core inverse homotopy after transporting
through an actual collar-absorption homeomorphism. On a mapping cylinder this
file constructs the relative homotopy, rather than assuming a relative HEP.
The actual chart-core absorption is a separate geometric obligation.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreRelativeHomotopy
open Set Topology ContinuousMap unitInterval DifferentialGeometry.Topology
open MappingCylinderFreeEndHEP
universe u v w

/-- The explicit target contraction acts pointwise on the entire mapping
space, with the compact-open topology. -/
theorem contractible_continuousMap {A : Type u} {Y : Type v}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace Y]
    [ContractibleSpace Y] : ContractibleSpace C(A, Y) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic Y
  let K : C((I × C(A, Y)) × A, Y) :=
    ⟨fun p => H (p.1.1, p.1.2 p.2), by fun_prop⟩
  apply (contractible_iff_id_nullhomotopic C(A, Y)).mpr
  refine ⟨ContinuousMap.const A c, ⟨{
    toContinuousMap := K.curry
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro f
    ext a
    exact H.apply_zero (f a)
  · intro f
    ext a
    exact H.apply_one (f a)

/-- Any two maps from the actual mapping cylinder to a contractible space
which agree on its free end are homotopic relative to that entire free end.
The correction first contracts the boundary loop in the mapping space, then
uses the proved free-end HEP with target C(I,Y), and concatenates its three
remaining sides. Thus endpoint preservation is proved, not assumed. -/
theorem homotopicRel_mappingCylinder_freeEnd
    {A : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (j : C(A, X)) (hj : IsClosedEmbedding j)
    (f g : C(MappingCylinder j, Y))
    (hfg : ∀ a, f (freeEnd j a) = g (freeEnd j a)) :
    f.HomotopicRel g (range (freeEnd j)) := by
  obtain ⟨c, hc⟩ := id_nullhomotopic Y
  have hf : f.Homotopic (ContinuousMap.const _ c) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      hc.comp (Homotopic.refl f)
  have hg : g.Homotopic (ContinuousMap.const _ c) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      hc.comp (Homotopic.refl g)
  obtain ⟨F⟩ := hf.trans hg.symm
  let b : C(A, Y) := f.comp (freeEnd j)
  let B : b.Homotopy b := {
    toFun := fun p => F (p.1, freeEnd j p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun a => F.apply_zero _
    map_one_left := fun a => (F.apply_one _).trans (hfg a).symm }
  let bp : Path b b := ⟨B.curry, B.curry_zero, B.curry_one⟩
  let : ContractibleSpace C(A, Y) := contractible_continuousMap
  obtain ⟨Q⟩ := SimplyConnectedSpace.paths_homotopic bp (Path.refl b)
  let k : C(MappingCylinder j, C(I, Y)) :=
    (⟨fun p : MappingCylinder j × I => F (p.2, p.1), by fun_prop⟩ :
      C(MappingCylinder j × I, Y)).curry
  let K : C((I × A) × I, Y) :=
    ⟨fun p => Q (p.1.1, p.2) p.1.2, by fun_prop⟩
  let H : C(I × A, C(I, Y)) := K.curry
  have hH : ∀ a, H (0, a) = k (freeEnd j a) := by
    intro a
    ext t
    exact congrArg (fun q : C(A, Y) => q a) (Q.apply_zero t)
  obtain ⟨E, hE0, hEA⟩ := exists_homotopy_extension j hj k H hH
  have hzero (s : I) (a : A) : E (s, freeEnd j a) 0 = f (freeEnd j a) := by
    rw [hEA]
    exact (congrArg (fun q : C(A, Y) => q a)
      (Q.eq_fst s (by simp : (0 : I) ∈ ({0, 1} : Set I)))).trans (F.apply_zero _)
  have hone (s : I) (a : A) : E (s, freeEnd j a) 1 = f (freeEnd j a) := by
    rw [hEA]
    exact ((congrArg (fun q : C(A, Y) => q a)
      (Q.eq_fst s (by simp : (1 : I) ∈ ({0, 1} : Set I)))).trans
        (F.apply_one _)).trans (hfg a).symm
  have hfinal (t : I) (a : A) : E (1, freeEnd j a) t = f (freeEnd j a) := by
    rw [hEA]
    exact congrArg (fun q : C(A, Y) => q a) (Q.apply_one t)
  let f' : C(MappingCylinder j, Y) := ⟨fun x => E (1, x) 0, by fun_prop⟩
  let g' : C(MappingCylinder j, Y) := ⟨fun x => E (1, x) 1, by fun_prop⟩
  let L : f.HomotopyRel f' (range (freeEnd j)) := {
    toFun := fun p => E p 0
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      rw [hE0]
      exact F.apply_zero x
    map_one_left := fun _ => rfl
    prop' := by rintro s _ ⟨a, rfl⟩; exact hzero s a }
  let R : g.HomotopyRel g' (range (freeEnd j)) := {
    toFun := fun p => E p 1
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      rw [hE0]
      exact F.apply_one x
    map_one_left := fun _ => rfl
    prop' := by rintro s _ ⟨a, rfl⟩; exact (hone s a).trans (hfg a) }
  let C : f'.HomotopyRel g' (range (freeEnd j)) := {
    toFun := fun p => E (1, p.2) p.1
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := by
      rintro t _ ⟨a, rfl⟩
      exact (hfinal t a).trans (hzero 1 a).symm }
  exact ⟨(L.trans C).trans R.symm⟩

/-- Transport the constructed relative homotopy through an actual free-end
absorption. The absorption must be proved geometrically for each application;
it is not inferred from contractibility. -/
theorem homotopicRel_of_freeEnd_absorption
    {A : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (j : C(A, X)) (hj : IsClosedEmbedding j)
    (e : MappingCylinder j ≃ₜ X) (he : ∀ a, e (freeEnd j a) = j a)
    (f g : C(X, Y)) (hfg : ∀ a, f (j a) = g (j a)) :
    f.HomotopicRel g (range j) := by
  let ec : C(MappingCylinder j, X) := ⟨e, e.continuous⟩
  obtain ⟨H⟩ := homotopicRel_mappingCylinder_freeEnd j hj
    (f.comp ec) (g.comp ec) (by intro a; change f (e _) = g (e _); rw [he]; exact hfg a)
  refine ⟨{
    toFun := fun p => H (p.1, e.symm p.2)
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro x
    exact (H.apply_zero _).trans (congrArg f (e.apply_symm_apply x))
  · intro x
    exact (H.apply_one _).trans (congrArg g (e.apply_symm_apply x))
  · rintro t _ ⟨a, rfl⟩
    have ha : e.symm (j a) = freeEnd j a := by
      apply e.injective
      rw [e.apply_symm_apply, he]
    change H (t, e.symm (j a)) = f (j a)
    rw [ha]
    exact (H.eq_fst t (mem_range_self a)).trans (congrArg f (he a))

end Poincare4D.CoreRelativeHomotopy
