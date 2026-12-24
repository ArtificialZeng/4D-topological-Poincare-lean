import Submission.P4D.Port436
import Submission.P4D.FormalReparam
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LashofFormalHornRestriction

variable {E B Q T T' S A V M : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace T]
  [TopologicalSpace T'] [TopologicalSpace S] [TopologicalSpace A]
  [TopologicalSpace V] [TopologicalSpace M]

/-- Transport the source of a representative through an actual total-space
homeomorphism which preserves the same base and section. -/
def transportRepresentative (ξ : Microbundle E B T) (ξ' : Microbundle E B S)
    (η : Microbundle E Q T') (e : S ≃ₜ T)
    (hp : ∀ z, ξ.projection (e z) = ξ'.projection z)
    (hs : ∀ b, e (ξ'.sectionMap b) = ξ.sectionMap b)
    (f : C(B,Q)) (F : BundleMapRepresentative ξ η f) :
    BundleMapRepresentative ξ' η f where
  source := e ⁻¹' F.source
  open_source := F.open_source.preimage e.continuous
  section_mem_source b := by change e (ξ'.sectionMap b) ∈ F.source; rw [hs]; exact F.section_mem_source b
  toFun := F.toFun ∘ e
  continuousOn_toFun := F.continuousOn_toFun.comp e.continuous.continuousOn (fun _ hz => hz)
  map_section b := by change F.toFun (e (ξ'.sectionMap b)) = _; rw [hs,F.map_section]
  projection_eq z hz := (F.projection_eq (e z) hz).trans (congrArg f (hp z))
  fibre_injective b := by
    intro z hz w hw he
    apply e.injective
    apply F.fibre_injective b ⟨hz.1,(hp z).trans hz.2⟩ ⟨hw.1,(hp w).trans hw.2⟩ he

/-- Insert only the redundant intermediate pullback tag. Physical points
remain in the original ξ, never in a tangent microbundle of an open subtype. -/
def toNested (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback ξ (v.comp q)) η f) :
    BundleMapRepresentative (pullback (pullback ξ v) q) η f :=
  transportRepresentative _ _ η (pullbackCompositionHomeomorph ξ v q)
    (fun _ => rfl) (fun _ => rfl) f F

/-- Remove the redundant intermediate pullback tag. -/
def toFlat (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback (pullback ξ v) q) η f) :
    BundleMapRepresentative (pullback ξ (v.comp q)) η f :=
  transportRepresentative _ _ η (pullbackCompositionHomeomorph ξ v q).symm
    (fun _ => rfl) (fun _ => rfl) f F

@[simp] theorem toNested_source (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback ξ (v.comp q)) η f) :
    (toNested ξ η v q f F).source = (pullbackCompositionHomeomorph ξ v q) ⁻¹' F.source := rfl

@[simp] theorem toNested_apply (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback ξ (v.comp q)) η f)
    (z : PullbackTotal (pullback ξ v) q) :
    (toNested ξ η v q f F).toFun z = F.toFun (pullbackCompositionHomeomorph ξ v q z) := rfl

@[simp] theorem toFlat_source (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback (pullback ξ v) q) η f) :
    (toFlat ξ η v q f F).source = (pullbackCompositionHomeomorph ξ v q).symm ⁻¹' F.source := rfl

@[simp] theorem toFlat_apply (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (v : C(V,M)) (q : C(A,V)) (f : C(A,Q))
    (F : BundleMapRepresentative (pullback (pullback ξ v) q) η f)
    (z : PullbackTotal ξ (v.comp q)) :
    (toFlat ξ η v q f F).toFun z = F.toFun ((pullbackCompositionHomeomorph ξ v q).symm z) := rfl

end LashofFormalHornRestriction
