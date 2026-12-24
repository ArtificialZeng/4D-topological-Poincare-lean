import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.MicrobundlePullback

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Public commuting-base pullback of actual bundle-map representatives.
This exposes the real source/value construction used privately in
HornRepresentativeExtension; no extension or realization is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LashofFormalRebase

variable {E M Q T T' A B C : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace T]
  [TopologicalSpace T'] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Change only the base tag and keep the original physical fibre point. -/
def rebasePoint (ξ : Microbundle E M T) (q : C(A,M)) (q' : C(B,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b) :
    C(PullbackTotal ξ q', PullbackTotal ξ q) :=
  ⟨fun z => ⟨(j z.val.1,z.val.2),(hj z.val.1).trans z.property⟩,
    ((j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

@[simp]
theorem rebasePoint_val (ξ : Microbundle E M T) (q : C(A,M)) (q' : C(B,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b) (z : PullbackTotal ξ q') :
    (rebasePoint ξ q q' j hj z).val = (j z.val.1,z.val.2) := rfl

@[simp]
theorem rebasePoint_section (ξ : Microbundle E M T) (q : C(A,M)) (q' : C(B,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b) (b : B) :
    rebasePoint ξ q q' j hj ((pullback ξ q').sectionMap b) =
      (pullback ξ q).sectionMap (j b) := by
  apply Subtype.ext
  exact Prod.ext rfl (congrArg ξ.sectionMap (hj b).symm)

/-- An actual representative on the commuting pullback, with the original
target and the exact inverse-image source. No base-map injectivity is needed. -/
def rebaseRepresentative (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) :
    BundleMapRepresentative (pullback ξ q') η (f.comp j) := by
  let L := rebasePoint ξ q q' j hj
  refine
    { source := L ⁻¹' F.source
      open_source := F.open_source.preimage L.continuous
      section_mem_source := ?_
      toFun := F.toFun ∘ L
      continuousOn_toFun := F.continuousOn_toFun.comp L.continuous.continuousOn (fun _ hz => hz)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro b
    change L ((pullback ξ q').sectionMap b) ∈ F.source
    rw [rebasePoint_section]
    exact F.section_mem_source _
  · intro b
    change F.toFun (L ((pullback ξ q').sectionMap b)) = η.sectionMap (f (j b))
    rw [rebasePoint_section,F.map_section]
  · intro z hz
    exact F.projection_eq (L z) hz
  · intro b x hx y hy heq
    have hxy := F.fibre_injective (j b) ⟨hx.1,congrArg j hx.2⟩
      ⟨hy.1,congrArg j hy.2⟩ heq
    apply Subtype.ext
    exact Prod.ext (hx.2.trans hy.2.symm)
      (congrArg (fun z : PullbackTotal ξ q => z.val.2) hxy)

@[simp]
theorem rebaseRepresentative_source (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) :
    (rebaseRepresentative ξ η q q' j hj f F).source =
      rebasePoint ξ q q' j hj ⁻¹' F.source := rfl

@[simp]
theorem rebaseRepresentative_apply (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f)
    (z : PullbackTotal ξ q') :
    (rebaseRepresentative ξ η q q' j hj f F).toFun z =
      F.toFun (rebasePoint ξ q q' j hj z) := rfl

@[simp]
theorem rebaseRepresentative_section (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) (b : B) :
    (rebaseRepresentative ξ η q q' j hj f F).toFun ((pullback ξ q').sectionMap b) =
      η.sectionMap (f (j b)) := by
  rw [rebaseRepresentative_apply,rebasePoint_section,F.map_section]

@[simp]
theorem rebasePoint_id (ξ : Microbundle E M T) (q : C(A,M))
    (z : PullbackTotal ξ q) :
    rebasePoint ξ q q (ContinuousMap.id A) (fun _ => rfl) z = z := by
  apply Subtype.ext
  rfl

@[simp]
theorem rebaseRepresentative_id_apply (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f)
    (z : PullbackTotal ξ q) :
    (rebaseRepresentative ξ η q q (ContinuousMap.id A) (fun _ => rfl) f F).toFun z =
      F.toFun z := by
  change F.toFun (rebasePoint ξ q q (ContinuousMap.id A) (fun _ => rfl) z) = F.toFun z
  exact congrArg F.toFun (rebasePoint_id ξ q z)

@[simp]
theorem rebaseRepresentative_id_source (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) :
    (rebaseRepresentative ξ η q q (ContinuousMap.id A) (fun _ => rfl) f F).source =
      F.source := by
  ext z
  change rebasePoint ξ q q (ContinuousMap.id A) (fun _ => rfl) z ∈ F.source ↔ z ∈ F.source
  rw [rebasePoint_id]

/-- Two successive commuting-base changes retain exactly the same point. -/
theorem rebasePoint_comp (ξ : Microbundle E M T)
    (q : C(A,M)) (q' : C(B,M)) (q'' : C(C,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (k : C(C,B)) (hk : ∀ c, q' (k c) = q'' c) (z : PullbackTotal ξ q'') :
    rebasePoint ξ q q' j hj (rebasePoint ξ q' q'' k hk z) =
      rebasePoint ξ q q'' (j.comp k) (fun c => (hj (k c)).trans (hk c)) z := by
  apply Subtype.ext
  rfl

/-- Values are equal on the entire actual pullback, hence in particular on
the common applicable source; no equality of dependent representative types. -/
theorem rebaseRepresentative_comp_apply (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (q'' : C(C,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (k : C(C,B)) (hk : ∀ c, q' (k c) = q'' c)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f)
    (z : PullbackTotal ξ q'') :
    (rebaseRepresentative ξ η q' q'' k hk (f.comp j)
      (rebaseRepresentative ξ η q q' j hj f F)).toFun z =
    (rebaseRepresentative ξ η q q'' (j.comp k)
      (fun c => (hj (k c)).trans (hk c)) f F).toFun z := by
  simp only [rebaseRepresentative_apply,rebasePoint_comp]

/-- Composition also preserves the exact applicable source. -/
theorem rebaseRepresentative_comp_source (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (q'' : C(C,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (k : C(C,B)) (hk : ∀ c, q' (k c) = q'' c)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) :
    (rebaseRepresentative ξ η q' q'' k hk (f.comp j)
      (rebaseRepresentative ξ η q q' j hj f F)).source =
    (rebaseRepresentative ξ η q q'' (j.comp k)
      (fun c => (hj (k c)).trans (hk c)) f F).source := by
  ext z
  simp only [rebaseRepresentative_source,Set.mem_preimage,rebasePoint_comp]

end LashofFormalRebase
