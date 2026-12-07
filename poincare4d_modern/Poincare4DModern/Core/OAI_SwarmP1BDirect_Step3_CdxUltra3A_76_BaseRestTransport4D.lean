import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_75_BaseRestGraftSource4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Reindex the independently compiled source split through the actual
canonical decomposition equation. No dependent transport is needed in
the inner geometric argument. -/
theorem cdxUltra3A_rebuilt_baseRest_source_transport
    {T T' : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (hGerm : ∀ j, SameBoundaryGerm (new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (hTow : T' = dec.rebuildTower (dec.replaceMinusStage6 new))
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new))
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i, dec'.r₂ i = dec.r₂ (hr1 ▸ i))
    (i : dec'.r₁.Outlet) (o : (dec'.r₂ i).Outlet) (hp : dec'.isPlus2 o = true)
    (x : complexTwoSpace)
    (hx : x ∈ cdxUltra3A_baseRestModel dec' i o) :
    let i₀ := hr1 ▸ i
    let o₀ := hr2 i ▸ o
    (x ∈ cdxUltra3A_baseRestModel dec i₀ o₀ ∧ x ∈ cdxUltra3A_keepBodyModel dec) ∨
      ∃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨j.1.1,j.1.2.1⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠
          ⟨i₀,p1bStep3_dualStage2Outlet dec o₀⟩ ∧
        x ∈ (new j).interiorSupport := by
  subst hTow
  subst hDec
  exact cdxUltra3A_rebuilt_baseRest_source_cases dec ha new hGerm i o hp x hx

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- Ambient base-rest transport inside the actual handle room. Only
points in a *foreign* graft interior enter the new base-rest support,
and the pairwise private-room clearances exclude those points. -/
theorem cdxUltra3A_ambient_baseRest_in_room
    {k : OG.κ}
    (G : CdxS1GraftInput P0 k) (B : CdxS1GraftedBase P0 k)
    (hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new))
    (hDec : B.dec = hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new))
    (hBody : EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k))
    (hNew : ∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support)
    (i : B.dec.r₁.Outlet) (o : (B.dec.r₂ i).Outlet) (hp : B.dec.isPlus2 o = true)
    {U : Set M}
    (hForeign : ∀ j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false},
      (⟨j.1.1,j.1.2.1⟩ : Σ a : (S0.dec k).r₁.Outlet, ((S0.dec k).r₂ a).Outlet) ≠
        ⟨B.hr1_eq ▸ i,p1bStep3_dualStage2Outlet (S0.dec k) (B.hr2_eq i ▸ o)⟩ →
      Disjoint U (G.V_priv j)) :
    U ∩ uniDual_baseRest B.T6 B.dec i o ⊆
      uniDual_baseRest (C1.T6 k) (S0.dec k) (B.hr1_eq ▸ i) (B.hr2_eq i ▸ o) := by
  let dec := S0.dec k
  let i₀ := B.hr1_eq ▸ i
  let o₀ := B.hr2_eq i ▸ o
  have hKeep : cdxUltra3A_keepBodyModel dec ⊆ S0.K_keep k :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  intro y hy
  rcases hy.2 with (hL | hC) | ⟨x,hx,rfl⟩
  · exact Or.inl (Or.inl (B.hL_img_sub hL))
  · exact Or.inl (Or.inr (B.hCol_eq ▸ hC))
  · have hSplit := cdxUltra3A_rebuilt_baseRest_source_transport dec (C1.T6 k).admissible
      G.stage_new G.hStage_germ hTow B.dec hDec B.hr1_eq B.hr2_eq i o hp x hx
    rcases hSplit with ⟨hOld,hK⟩ | ⟨j,hne,hInt⟩
    · have hEq : B.T6.Φ x = (C1.T6 k).Φ x := hBody (hKeep hK)
      exact Or.inr ⟨x,hOld,hEq.symm⟩
    · have hxV : B.T6.Φ x ∈ G.V_priv j := by
        rw [hNew j ((G.stage_new j).nostrict hInt)]
        exact G.hΦ_int j ⟨x,hInt,rfl⟩
      exact (disjoint_left.mp (hForeign j hne) hy.1 hxV).elim

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_baseRest_source_transport
#print axioms Poincare4DModern.Core.cdxUltra3A_ambient_baseRest_in_room
