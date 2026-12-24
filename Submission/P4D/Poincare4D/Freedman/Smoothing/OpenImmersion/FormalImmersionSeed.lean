import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.ActualMilnorConsumer

noncomputable section

/-! Actual formal immersion data from a trivial tangent germ.

This produces a representative on a genuine open neighbourhood of the entire
section, covering any specified continuous base map into the model space. It
does not produce a local homeomorphism of the base. Realizing this formal data
by a topological immersion is the substantive remaining open-manifold input.
-/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open Set Topology
open scoped ContinuousMap

variable {E B T : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace B] [TopologicalSpace T]

/-- Translation identifies each trivial fibre with a neighbourhood in the
target's actual tangent microbundle, over the prescribed base map. -/
def trivialToModelTangent (f : C(B, E)) :
    BundleMapRepresentative (trivial E B) (tangentMicrobundle (E := E) (M := E)) f where
  source := univ
  open_source := isOpen_univ
  section_mem_source _ := mem_univ _
  toFun z := (f z.1, f z.1 + z.2)
  continuousOn_toFun :=
    ((f.continuous.comp continuous_fst).prodMk
      ((f.continuous.comp continuous_fst).add continuous_snd)).continuousOn
  map_section b := by simp [trivial, tangentMicrobundle]
  projection_eq _ _ := rfl
  fibre_injective b := by
    intro x hx y hy hxy
    have hxB : x.1 = b := hx.2
    have hyB : y.1 = b := hy.2
    apply Prod.ext (hxB.trans hyB.symm)
    have hv := congrArg Prod.snd hxy
    change f x.1 + x.2 = f y.1 + y.2 at hv
    rw [hxB, hyB] at hv
    exact add_left_cancel hv

/-- A genuine germ trivialization supplies formal model-valued immersion data;
the representative domain is produced by actual bundle-map composition. -/
def GermEquiv.toModelTangentRepresentative {ξ : Microbundle E B T}
    (g : GermEquiv ξ (trivial E B)) (f : C(B, E)) :
    BundleMapRepresentative ξ (tangentMicrobundle (E := E) (M := E)) f :=
  (trivialToModelTangent f).comp g.toBundleMapRepresentative

@[simp] theorem GermEquiv.toModelTangentRepresentative_source
    {ξ : Microbundle E B T} (g : GermEquiv ξ (trivial E B)) (f : C(B, E)) :
    (g.toModelTangentRepresentative f).source = g.chart.source := by
  simp [GermEquiv.toModelTangentRepresentative, BundleMapRepresentative.comp,
    trivialToModelTangent, GermEquiv.toBundleMapRepresentative]

theorem nonempty_modelTangentRepresentative_of_isTrivial
    (ξ : Microbundle E B T) (hξ : ξ.IsTrivial) (f : C(B, E)) :
    Nonempty (BundleMapRepresentative ξ (tangentMicrobundle (E := E) (M := E)) f) := by
  obtain ⟨g⟩ := hξ
  exact ⟨g.toModelTangentRepresentative f⟩

end PunctureSmoothing.Microbundle

namespace PunctureSmoothing
open Set Poincare4D DifferentialGeometry.Topology
open scoped ContinuousMap

/-- The original puncture supplies actual formal immersion data into Euclidean
four-space over every continuous base map. No smoothing is assumed. -/
theorem nonempty_actual_puncture_formal_immersion
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) (f : C(({p}ᶜ : Set M), Euclidean4)) :
    Nonempty (Microbundle.BundleMapRepresentative (actualPunctureTangent p)
      (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f) :=
  Microbundle.nonempty_modelTangentRepresentative_of_isTrivial _
    (actualPunctureTangent_isTrivial h p) f

end PunctureSmoothing
