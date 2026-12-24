import Submission.P4D.Port436
import Submission.P4D.AllLocalHandles
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleSourceReparametrization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual five local constructions are consumed by the already accepted
image-constancy/joint-inverse theorem, with one canonical module identity. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
open scoped ContinuousMap

private def diskFamily (k : Index) : C((actualLocalData k).neighborhood × unitInterval ×
    closedBall (0 : E4) 1,E4) :=
  ⟨fun q => (((actualLocalData k).map (q.1,q.2.1)).val ((sourceDiskHomeomorph k).symm q.2.2)).val,
    continuous_subtype_val.comp (continuous_eval.comp
      ((continuous_subtype_val.comp ((actualLocalData k).map.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        ((sourceDiskHomeomorph k).symm.continuous.comp (continuous_snd.comp continuous_snd))))⟩

private theorem diskFamily_injective (k : Index) (p : (actualLocalData k).neighborhood)
    (t : unitInterval) : Injective (fun x => diskFamily k (p,t,x)) :=
  Subtype.val_injective.comp (((actualLocalData k).map (p,t)).property.1.comp
    (sourceDiskHomeomorph k).symm.injective)

private theorem diskFamily_boundary (k : Index) (p : (actualLocalData k).neighborhood)
    (t : unitInterval) (x : closedBall (0 : E4) 1)
    (hx : x ∈ EdwardsKirbyFiniteGluing.diskBoundary) :
    diskFamily k (p,t,x) = diskFamily k (p,0,x) := by
  change ‖x.val‖ = 1 at hx
  have hb : (sourceDiskHomeomorph k).symm x ∈ sourceBoundary k :=
    (normalize_source_boundary k _).mp (by simpa only [(sourceDiskHomeomorph k).apply_symm_apply] using hx)
  change (((actualLocalData k).map (p,t)).val ((sourceDiskHomeomorph k).symm x)).val =
    (((actualLocalData k).map (p,0)).val ((sourceDiskHomeomorph k).symm x)).val
  rw [(actualLocalData k).zero,(actualLocalData k).boundary p t hb]

/-- A source homeomorphism of the SAME physical handle, not just its image. -/
def sourceReparametrization (k : Index) (p : (actualLocalData k).neighborhood) (t : unitInterval) :
    Source k ≃ₜ Source k :=
  ((sourceDiskHomeomorph k).trans (EdwardsKirbyFiniteGluing.diskSourceReparametrization
    (diskFamily k) (diskFamily_injective k) (diskFamily_boundary k) p t)).trans
      (sourceDiskHomeomorph k).symm

theorem sourceReparametrization_formula (k : Index) (p : (actualLocalData k).neighborhood)
    (t : unitInterval) (x : Source k) :
    p.val.val (sourceReparametrization k p t x) = ((actualLocalData k).map (p,t)).val x := by
  apply Subtype.ext
  have he := EdwardsKirbyFiniteGluing.diskSourceReparametrization_formula
    (diskFamily k) (diskFamily_injective k) (diskFamily_boundary k) p t (sourceDiskHomeomorph k x)
  change (((actualLocalData k).map (p,0)).val
    ((sourceDiskHomeomorph k).symm
      ((EdwardsKirbyFiniteGluing.diskSourceReparametrization (diskFamily k)
        (diskFamily_injective k) (diskFamily_boundary k) p t) (sourceDiskHomeomorph k x)))).val =
      (((actualLocalData k).map (p,t)).val
        ((sourceDiskHomeomorph k).symm (sourceDiskHomeomorph k x))).val at he
  simpa only [sourceReparametrization,Homeomorph.trans_apply,(actualLocalData k).zero,
    (sourceDiskHomeomorph k).symm_apply_apply] using he

theorem continuous_sourceReparametrization (k : Index) : Continuous
    (fun q : (actualLocalData k).neighborhood × unitInterval × Source k =>
      sourceReparametrization k q.1 q.2.1 q.2.2) :=
  (sourceDiskHomeomorph k).symm.continuous.comp
    ((EdwardsKirbyFiniteGluing.continuous_diskSourceReparametrization
      (diskFamily k) (diskFamily_injective k) (diskFamily_boundary k)).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((sourceDiskHomeomorph k).continuous.comp (continuous_snd.comp continuous_snd)))))

theorem continuous_sourceReparametrization_symm (k : Index) : Continuous
    (fun q : (actualLocalData k).neighborhood × unitInterval × Source k =>
      (sourceReparametrization k q.1 q.2.1).symm q.2.2) :=
  (sourceDiskHomeomorph k).symm.continuous.comp
    ((EdwardsKirbyFiniteGluing.continuous_diskSourceReparametrization_symm
      (diskFamily k) (diskFamily_injective k) (diskFamily_boundary k)).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((sourceDiskHomeomorph k).continuous.comp (continuous_snd.comp continuous_snd)))))

theorem sourceReparametrization_zero (k : Index) (p : (actualLocalData k).neighborhood) :
    sourceReparametrization k p 0 = Homeomorph.refl (Source k) := by
  apply Homeomorph.ext
  intro x
  change sourceReparametrization k p 0 x = x
  apply p.val.property.1
  simpa only [(actualLocalData k).zero] using sourceReparametrization_formula k p 0 x

theorem sourceReparametrization_boundary (k : Index) (p : (actualLocalData k).neighborhood)
    (t : unitInterval) (x : Source k) (hx : x ∈ sourceBoundary k) :
    sourceReparametrization k p t x = x :=
  p.val.property.1 ((sourceReparametrization_formula k p t x).trans
    ((actualLocalData k).boundary p t hx))

theorem sourceReparametrization_inclusion (k : Index) (t : unitInterval) :
    sourceReparametrization k ⟨inclusionEmbedding k,(actualLocalData k).inclusion_mem⟩ t =
      Homeomorph.refl (Source k) := by
  apply Homeomorph.ext
  intro x
  change sourceReparametrization k ⟨inclusionEmbedding k,(actualLocalData k).inclusion_mem⟩ t x = x
  apply (inclusionEmbedding k).property.1
  simpa only [(actualLocalData k).inclusion] using sourceReparametrization_formula k
    ⟨inclusionEmbedding k,(actualLocalData k).inclusion_mem⟩ t x

end EdwardsKirbyUniformHandle
