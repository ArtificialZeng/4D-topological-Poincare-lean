import B7RimActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

open Set Topology Function
namespace Poincare4D.B7RimGerm
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingSrc crossingPatch)

private theorem embedding_codRestrict {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Z) (hf : IsEmbedding f) {V : Set Z} (h : ∀ x, f x ∈ V) :
    IsEmbedding (fun x => (⟨f x,h x⟩ : V)) :=
  (IsEmbedding.subtypeVal (p := (· ∈ V))).of_comp_iff.mp hf

private theorem embedding_chart_restrict {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph X Z) (U : Set X) (hU : U ⊆ e.source) :
    IsEmbedding (fun x : U => e x) :=
  e.isEmbedding_restrict.comp (IsEmbedding.inclusion hU)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

theorem localMap_embedding (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (hc : c ≠ 0) : IsEmbedding (localMap C' C τ θ r c) := by
  let U := sourceDomain C' C τ θ r c
  let e := rimChart C' τ θ
  have hU : U ⊆ e.source := fun _ hx => hx.1
  have he : IsEmbedding (fun x : U => e x) := embedding_chart_restrict e U hU
  let f : U → E4 := fun x => (e x).val
  have hf : IsEmbedding f := (IsEmbedding.subtypeVal : IsEmbedding (fun x : H4 => x.val)).comp he
  have hpolar (x : U) : f x ∈ polarSource r c θ := x.property.2.1
  have hForward : IsEmbedding (fun w : polarSource r c θ => forward r c w) :=
    (polarChart r c θ hc).isEmbedding_restrict
  have hModel : IsEmbedding (targetModel C' C τ θ r c) :=
    hForward.comp (embedding_codRestrict f hf hpolar)
  have hCross (x : U) : targetModel C' C τ θ r c x ∈ crossingSrc C τ := x.property.2.2
  have hΓ : IsEmbedding (fun q : crossingSrc C τ => C.Γ q) := (crossingPatch C τ).emb.isEmbedding
  exact hΓ.comp (embedding_codRestrict (targetModel C' C τ θ r c) hModel hCross)

end Poincare4D.B7RimGerm
