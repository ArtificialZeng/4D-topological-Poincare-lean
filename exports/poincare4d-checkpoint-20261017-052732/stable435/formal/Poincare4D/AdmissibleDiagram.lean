import Poincare4D.LocalReplacementCommonGraph
import Poincare4D.SingularFiltration

/-!
# Primitive admissible sphere diagrams and their actual initialization

The structure records actual spaces, maps, a closed full relation, intrinsic
singular parts, and the exact graph on their common part. It contains no
shrinking-step, replacement-existence, or limit-existence field.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D

open LocalReplacementAdmissibility

/-- The standard four-sphere used by the diagram interface. -/
abbrev DiagramSphere := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- Primitive data and properties of an admissible sphere diagram. The three
singular parts are intrinsic expressions in `r` and `s`, rather than extra
sets with an assumed future shrinking property. -/
structure AdmissibleDiagram (X Y Z : Type*)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] where
  sourceSphere : X ≃ₜ DiagramSphere
  targetSphere : Y ≃ₜ DiagramSphere
  baseSphere : Z ≃ₜ DiagramSphere
  r : X → Z
  s : Y → Z
  r_continuous : Continuous r
  s_continuous : Continuous s
  r_surjective : Function.Surjective r
  s_surjective : Function.Surjective s
  relation : Relation X Y
  relation_closed : IsClosed relation
  relation_left_full : ∀ x, ∃ y, (x, y) ∈ relation
  relation_right_full : ∀ y, ∃ x, (x, y) ∈ relation
  relation_base : ∀ p ∈ relation, r p.1 = s p.2
  left_regular : RegularPart (SingularValues r \ SingularValues s)
  right_regular : RegularPart (SingularValues s \ SingularValues r)
  common_regular : RegularPart (SingularValues r ∩ SingularValues s)
  left_right_separated : MutuallySeparated
    (SingularValues r \ SingularValues s) (SingularValues s \ SingularValues r)
  left_common_separated : MutuallySeparated
    (SingularValues r \ SingularValues s) (SingularValues r ∩ SingularValues s)
  right_common_separated : MutuallySeparated
    (SingularValues s \ SingularValues r) (SingularValues r ∩ SingularValues s)
  commonHomeomorph :
    (r ⁻¹' (SingularValues r ∩ SingularValues s)) ≃ₜ
      (s ⁻¹' (SingularValues r ∩ SingularValues s))
  common_graph :
    ∀ x : r ⁻¹' (SingularValues r ∩ SingularValues s),
    ∀ y : s ⁻¹' (SingularValues r ∩ SingularValues s),
      (x.1, y.1) ∈ relation ↔ (commonHomeomorph x).1 = y.1

namespace AdmissibleDiagram

/-- The identity has no singular values, proved from injectivity. -/
theorem singularValues_id {T : Type*} : SingularValues (id : T → T) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro a ⟨x, x', hne, hx, hx'⟩
  exact hne (hx.trans hx'.symm)

/-- The empty part satisfies each individual regularity property. -/
theorem regularPart_empty {Z : Type*} [TopologicalSpace Z] : RegularPart (∅ : Set Z) :=
  ⟨isSigmaCompact_empty, fun _ hp => False.elim hp, isNowhereDense_empty⟩

/-- The initial common inverse-image spaces are actually empty, so their
unique homeomorphism is constructed rather than assumed. -/
def initialCommonHomeomorph (f : DiagramSphere → DiagramSphere) :
    (f ⁻¹' (SingularValues f ∩ SingularValues (id : DiagramSphere → DiagramSphere))) ≃ₜ
      (id ⁻¹' (SingularValues f ∩ SingularValues (id : DiagramSphere → DiagramSphere))) := by
  let : IsEmpty
      (f ⁻¹' (SingularValues f ∩ SingularValues (id : DiagramSphere → DiagramSphere))) :=
    ⟨fun x => by simpa only [singularValues_id, inter_empty, mem_preimage,
      mem_empty_iff_false] using x.2⟩
  let : IsEmpty
      (id ⁻¹' (SingularValues f ∩ SingularValues (id : DiagramSphere → DiagramSphere))) :=
    ⟨fun x => by simpa only [singularValues_id, inter_empty, mem_preimage,
      mem_empty_iff_false] using x.2⟩
  exact Homeomorph.empty

/-- An actual continuous sphere surjection initializes the diagram by
`r = f`, `s = id`, and the graph of `f`. Sigma-compactness of its singular
values is proved from compactness, not supplied as an extra field. -/
def initial (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f)
    (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hN : IsNowhereDense (SingularValues f)) :
    AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere where
  sourceSphere := Homeomorph.refl _
  targetSphere := Homeomorph.refl _
  baseSphere := Homeomorph.refl _
  r := f
  s := id
  r_continuous := hf
  s_continuous := continuous_id
  r_surjective := hfsurj
  s_surjective := Function.surjective_id
  relation := {p | f p.1 = p.2}
  relation_closed := isClosed_eq (hf.comp continuous_fst) continuous_snd
  relation_left_full x := ⟨f x, rfl⟩
  relation_right_full y := hfsurj y
  relation_base _ hp := hp
  left_regular := by
    simpa only [singularValues_id, sdiff_empty] using
      (show RegularPart (SingularValues f) from ⟨isSigmaCompact_singularValues hf, hflat, hN⟩)
  right_regular := by
    simpa only [singularValues_id, empty_sdiff] using
      (regularPart_empty (Z := DiagramSphere))
  common_regular := by
    simpa only [singularValues_id, inter_empty] using
      (regularPart_empty (Z := DiagramSphere))
  left_right_separated := by simp [MutuallySeparated, singularValues_id]
  left_common_separated := by simp [MutuallySeparated, singularValues_id]
  right_common_separated := by simp [MutuallySeparated, singularValues_id]
  commonHomeomorph := initialCommonHomeomorph f
  common_graph x := by
    have hfalse : False := by
      simpa only [singularValues_id, inter_empty, mem_preimage, mem_empty_iff_false] using x.2
    exact False.elim hfalse

@[simp] theorem initial_r (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f) (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hN : IsNowhereDense (SingularValues f)) : (initial f hf hfsurj hflat hN).r = f := rfl

@[simp] theorem initial_s (f : DiagramSphere → DiagramSphere) (hf : Continuous f)
    (hfsurj : Function.Surjective f) (hflat : HasFlatCellNeighborhoods (SingularValues f))
    (hN : IsNowhereDense (SingularValues f)) : (initial f hf hfsurj hflat hN).s = id := rfl

end AdmissibleDiagram

end Poincare4D
