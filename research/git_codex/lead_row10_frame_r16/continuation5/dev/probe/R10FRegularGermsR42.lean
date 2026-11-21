import R10FSourceControlR42
import ActualOffLimitChartTransport

/-! The actual off-limit atlas supplies topological finite-stage germs at
the required six-layer depths. The remaining regular chart test is smoothness
and full rank of the map from those germs into the placed host. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Topology Filter Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open ActualOffLimitStage
open R41

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

theorem regular_eq_offLimit : I.geometry.regular = offLimit I.infinite :=
  I.geometry.regular_eq

theorem regular_chunk_cover (x : offLimit I.infinite) :
    ∃ n, x ∈ range (offLimitPoint I.infinite (chunkDepth n)) := by
  have hx : x.val ∈ ⋃ n, I.defining.q '' CorrectedPresentation.outsideLevel I.defining n :=
    (iUnion_q_outsideLevel I.infinite).symm ▸ x.property
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  have hmem : x ∈ range (offLimitPoint I.infinite n) := by
    rw [offLimitPoint_range]
    exact hn
  obtain ⟨k,rfl⟩ := hmem
  have hn' : n ≤ chunkDepth n := by dsimp [chunkDepth]; omega
  let j : offStageDomain I.infinite (chunkDepth n) (chunkDepth n) :=
    ⟨stageMap I.tree hn' k.val,
     offStageDomain_mono I.infinite _ hn' ((mem_offStageDomain_stageMap I.infinite hn').mpr k.property)⟩
  exact ⟨n,j,offLimitPoint_stageMap I.infinite hn' k⟩

theorem regular_chunk_germ (x : I.geometry.regular) :
    ∃ (n : ℕ) (lift : I.geometry.regular → Stage I.tree (chunkDepth n)),
      ContinuousAt lift x ∧
      (fun z => finiteInKR4 I.defining (chunkDepth n) (lift z)) =ᶠ[𝓝 x] Subtype.val := by
  let r : I.geometry.regular ≃ₜ offLimit I.infinite :=
    Homeomorph.setCongr (regular_eq_offLimit I)
  obtain ⟨n,k,hk⟩ := regular_chunk_cover I (r x)
  let U := offStageDomain I.infinite (chunkDepth n) (chunkDepth n)
  let f : U → I.geometry.regular := r.symm ∘ offLimitPoint I.infinite (chunkDepth n)
  have hF : IsOpenEmbedding f := r.symm.isOpenEmbedding.comp
    (offLimitPoint_openEmbedding I.infinite (chunkDepth n))
  letI : Nonempty U := ⟨k⟩
  let p := hF.toOpenPartialHomeomorph f
  have hxt : x ∈ p.target := by
    rw [show p.target = range f from IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨k,(congrArg r.symm hk).trans (r.symm_apply_apply x)⟩
  have hLocal := p.symm.continuousOn.continuousAt (p.open_target.mem_nhds hxt)
  refine ⟨n, fun z => (p.symm z).val, continuous_subtype_val.continuousAt.comp hLocal,?_⟩
  filter_upwards [p.open_target.mem_nhds hxt] with z hz
  exact congrArg Subtype.val (p.right_inv hz)

end Poincare4D.R10F.R42
