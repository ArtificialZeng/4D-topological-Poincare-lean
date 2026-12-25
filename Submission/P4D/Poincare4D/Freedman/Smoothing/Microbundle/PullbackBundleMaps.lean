import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.MicrobundlePullback
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives

noncomputable section

/-! Actual pullbacks of fibrewise map representatives along commuting base squares. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle.BundleMapRepresentative

open Set Topology
open scoped ContinuousMap

variable {E A B B' T T' : Type*}
  [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace T] [TopologicalSpace T']
  {ξ : Microbundle E B T} {η : Microbundle E B' T'} {f : C(B, B')}

private def pullbackMap (F : BundleMapRepresentative ξ η f)
    (g : C(A, B)) (h : C(A, B')) (square : ∀ a, f (g a) = h a) :
    PullbackTotal ξ g → PullbackTotal η h := fun z ↦ by
  classical
  exact if hz : z.val.2 ∈ F.source then
    ⟨(z.val.1, F.toFun z.val.2), (square z.val.1).symm.trans
      ((congrArg f z.property).trans (F.projection_eq _ hz).symm)⟩
  else ⟨(z.val.1, η.sectionMap (h z.val.1)), (η.projection_section _).symm⟩

private theorem pullbackMap_value (F : BundleMapRepresentative ξ η f)
    (g : C(A, B)) (h : C(A, B')) (square : ∀ a, f (g a) = h a)
    (z : PullbackTotal ξ g) (hz : z.val.2 ∈ F.source) :
    (pullbackMap F g h square z).val = (z.val.1, F.toFun z.val.2) := by
  classical
  simp only [pullbackMap, dite_eq_left hz]

/-- Pull back a genuine representative along a commuting square. The map covers the
identity of `A`, even when neither of the two maps from `A` is injective. -/
def pullback (F : BundleMapRepresentative ξ η f)
    (g : C(A, B)) (h : C(A, B')) (square : ∀ a, f (g a) = h a) :
    BundleMapRepresentative (Microbundle.pullback ξ g) (Microbundle.pullback η h)
      (ContinuousMap.id A) where
  source := {z | z.val.2 ∈ F.source}
  open_source := F.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  section_mem_source a := F.section_mem_source (g a)
  toFun := pullbackMap F g h square
  continuousOn_toFun := by
    rw [IsInducing.subtypeVal'.continuousOn_iff]
    have hc : ContinuousOn (fun z : PullbackTotal ξ g ↦ (z.val.1, F.toFun z.val.2))
        {z | z.val.2 ∈ F.source} :=
      (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
        (F.continuousOn_toFun.comp (continuous_snd.comp continuous_subtype_val).continuousOn
          (fun _ hz ↦ hz))
    exact hc.congr (fun z hz ↦ pullbackMap_value F g h square z hz)
  map_section a := by
    apply Subtype.ext
    rw [pullbackMap_value F g h square _ (F.section_mem_source (g a))]
    change (a, F.toFun (ξ.sectionMap (g a))) = (a, η.sectionMap (h a))
    rw [F.map_section, square]
  projection_eq z hz := by
    change (pullbackMap F g h square z).val.1 = z.val.1
    exact congrArg Prod.fst (pullbackMap_value F g h square z hz)
  fibre_injective a := by
    intro z hz w hw hzw
    have hz0 : z.val.2 ∈ F.source := hz.1
    have hw0 : w.val.2 ∈ F.source := hw.1
    have hza : z.val.1 = a := hz.2
    have hwa : w.val.1 = a := hw.2
    have hbz : ξ.projection z.val.2 = g a :=
      z.property.symm.trans (congrArg g hza)
    have hbw : ξ.projection w.val.2 = g a :=
      w.property.symm.trans (congrArg g hwa)
    have hval := congrArg (fun p : PullbackTotal η h ↦ p.val.2) hzw
    change (pullbackMap F g h square z).val.2 = (pullbackMap F g h square w).val.2 at hval
    rw [show (pullbackMap F g h square z).val.2 = F.toFun z.val.2 from
      congrArg Prod.snd (pullbackMap_value F g h square z hz0),
      show (pullbackMap F g h square w).val.2 = F.toFun w.val.2 from
        congrArg Prod.snd (pullbackMap_value F g h square w hw0)] at hval
    apply Subtype.ext
    exact Prod.ext (hza.trans hwa.symm)
      (F.fibre_injective (g a) ⟨hz0, hbz⟩ ⟨hw0, hbw⟩ hval)

@[simp] theorem pullback_source (F : BundleMapRepresentative ξ η f)
    (g : C(A, B)) (h : C(A, B')) (square : ∀ a, f (g a) = h a) :
    (F.pullback g h square).source = {z | z.val.2 ∈ F.source} := rfl

/-- The entire representative domain has the original pointwise formula. -/
theorem pullback_apply (F : BundleMapRepresentative ξ η f)
    (g : C(A, B)) (h : C(A, B')) (square : ∀ a, f (g a) = h a)
    (z : PullbackTotal ξ g) (hz : z.val.2 ∈ F.source) :
    ((F.pullback g h square).toFun z).val = (z.val.1, F.toFun z.val.2) :=
  pullbackMap_value F g h square z hz

end PunctureSmoothing.Microbundle.BundleMapRepresentative
