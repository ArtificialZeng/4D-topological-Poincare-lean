import Submission.P4D.Port436
import Submission.P4D.FormalSpatialGerms
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionSeed

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual global formal seed, with the original physical tangent data.
This changes parameter/source bookkeeping only: it does not realize a formal
map by a regular map or assert the global open-immersion theorem. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalRebase LashofFormalSpatialGerms

namespace LashofActualGlobalFormalSeed

variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]

/-- Add an arbitrary constant parameter to the same original tangent map.
The source is the inverse image of its original source, not a new formal
map selected from a trivialization. -/
def ofOriginalBundleMap (f : C(M,Q))
    (F : BundleMapRepresentative (tangentMicrobundle (E := E) (M := M))
      (tangentMicrobundle (E := E) (M := Q)) f) :
    FormalRepresentative (E := E) P M Q univ where
  domain := ⊤
  contains := subset_rfl
  base := f.comp (spatialProjection P ⊤)
  map := rebaseRepresentative _ _ (ContinuousMap.id M) (spatialProjection P ⊤)
    (spatialProjection P ⊤) (fun _ => rfl) f
    (F.comp (pullbackIdentityGermEquiv _).toBundleMapRepresentative)

@[simp] theorem ofOriginalBundleMap_domain (f : C(M,Q))
    (F : BundleMapRepresentative (tangentMicrobundle (E := E) (M := M))
      (tangentMicrobundle (E := E) (M := Q)) f) :
    (ofOriginalBundleMap (P := P) f F).domain = ⊤ := rfl

@[simp] theorem ofOriginalBundleMap_base (f : C(M,Q))
    (F : BundleMapRepresentative (tangentMicrobundle (E := E) (M := M))
      (tangentMicrobundle (E := E) (M := Q)) f) (z : P × (⊤ : TopologicalSpace.Opens M)) :
    (ofOriginalBundleMap f F).base z = f z.2.val := rfl

theorem ofOriginalBundleMap_source (f : C(M,Q))
    (F : BundleMapRepresentative (tangentMicrobundle (E := E) (M := M))
      (tangentMicrobundle (E := E) (M := Q)) f) :
    (ofOriginalBundleMap (P := P) f F).map.source =
      {z | z.val.2 ∈ F.source} := by
  ext z
  change (z.val.2 ∈ (univ : Set (M × M)) ∧ z.val.2 ∈ F.source) ↔ _
  simp only [Set.mem_univ, Set.mem_ofPred_eq, true_and]

theorem ofOriginalBundleMap_apply (f : C(M,Q))
    (F : BundleMapRepresentative (tangentMicrobundle (E := E) (M := M))
      (tangentMicrobundle (E := E) (M := Q)) f)
    (z : FamilyTotal (E := E) P M (⊤ : TopologicalSpace.Opens M)) :
    (ofOriginalBundleMap f F).map.toFun z = F.toFun z.val.2 := rfl

/-- The original puncture has a genuine global spatial formal representative,
over the prescribed base map, with no regular-map premise. The topology and
the induced puncture charted-space instance are the original ones. -/
theorem exists_actual_puncture_global_formal_seed
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (h : N ≃ₕ Sphere4) (p : N) (f : C(({p}ᶜ : Set N), Euclidean4))
    (A : Type*) [TopologicalSpace A] :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
    ∃ Φ : FormalRepresentative (E := Euclidean4) A ({p}ᶜ : Set N) Euclidean4 univ,
      Φ.domain = ⊤ ∧ ∀ z : A × Φ.domain, Φ.base z = f z.2.val := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  obtain ⟨F⟩ := nonempty_actual_puncture_formal_immersion h p f
  exact ⟨ofOriginalBundleMap (P := A) f F, rfl, fun _ => rfl⟩

#print axioms ofOriginalBundleMap
#print axioms ofOriginalBundleMap_domain
#print axioms ofOriginalBundleMap_base
#print axioms ofOriginalBundleMap_source
#print axioms ofOriginalBundleMap_apply
#print axioms exists_actual_puncture_global_formal_seed
end LashofActualGlobalFormalSeed
