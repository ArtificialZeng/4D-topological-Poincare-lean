import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D

/-! Transfer the native pair data onto the actual Stage-0 B caps. Unlike
the A-side comparison, for B the full framing and its extension agree,
with no inner-half restriction. Hence every native loop and derivative
sign is preserved on the actual Stage-0 B/B intersections. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}

omit [SecondCountableTopology M] in
private theorem cdxUltra25B_cast_coreMap
    {Z : Set M} {b b' : FramedDiskBoundary M Z}
    (h : b = b') (C : SmoothCap4D b) :
    discCoreMap4D (SwarmV5.swarmGuideCapCastBoundary h C).disc =
    discCoreMap4D C.disc := by
  subst h
  rfl

/-- Actual Stage-0 parallel B caps differ from the corresponding native
family only by the boundary cast. The comparison includes every
parameter, not merely the center or the fixed outer collar. -/
theorem cdxUltra25B_stage0_B_maps_eq_native
    (outCaps : Sub24OutwardCaps Qv hLift)
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (x : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    let F := extra05E_combinedCapFamily hε S1 hOff
    let C := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x,true)
    let D := F.cap (Sum.inl (x,true))
    C.disc.framing = D.disc.framing ∧ C.disc.core = D.disc.core ∧
      discCoreMap4D C.disc = discCoreMap4D D.disc := by
  dsimp only
  constructor
  · rw [sub24_parCap0_framing_eq]
    dsimp only [sub24_parCap0Raw,sub24_baseCap0,extra05E_combinedCapFamily,
      SwarmV5.SwarmSelectedParSubcapFamily.cap]
    simp only [Sum.elim_inl, outCaps.toF3S2.capB_eq_orig]
    rfl
  constructor
  · ext u
    rw [sub24_parCap0_core_eq]
    dsimp only [sub24_parCap0Raw,sub24_baseCap0,extra05E_combinedCapFamily,
      SwarmV5.SwarmSelectedParSubcapFamily.cap]
    simp only [Sum.elim_inl, outCaps.toF3S2.capB_eq_orig]
    rfl
  · unfold sub24_parCap0
    rw [cdxUltra25B_cast_coreMap]
    dsimp only [sub24_parCap0Raw,sub24_baseCap0,extra05E_combinedCapFamily,
      SwarmV5.SwarmSelectedParSubcapFamily.cap]
    simp only [Sum.elim_inl, outCaps.toF3S2.capB_eq_orig]
    rfl

/-- Pairing together with the original common controlled filling carrier. -/
def CdxUltra25BPairingInSlab
    (f g : C(ClosedD2,M)) (S : Set (ClosedD2 × ClosedD2))
    (sgn : ClosedD2 × ClosedD2 → ℤ) (Z : Set M) : Prop :=
  ∃ pair : SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill)
    Qv.Q.bodyObstacle_v4 f g S sgn,
    ∀ p : S, ∃ D : C(ClosedD2,M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
          (pair.hit p) (pair.hit (pair.inv p)) z) ∧
      Set.range D ⊆ Z ∧ HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D)

/-- Export the previously internal B/B transfer at the actual Stage-0
input: all ordered hits (including self hits) have controlled fillings
in the one slab-clear carrier from the initial family. No B/B
transversality, pairing, or carrier premise on Stage-0 is added. -/
theorem cdxUltra25B_stage0_BB_pair_of_native
    (outCaps : Sub24OutwardCaps Qv hLift)
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (Z : Set M) (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    let F := extra05E_combinedCapFamily hε S1 hOff
    let a : F.Idx := Sum.inl (x,true)
    let b : F.Idx := Sum.inl (y,true)
    let C := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x,true)
    let D := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y,true)
    CdxUltra25BPairingInSlab (Qv := Qv) (F.cap a).disc.core (F.cap b).disc.core
      (cdxUltra25B_nativeHits F a b) (cdxUltra25B_nativeSign F a b) Z →
    CdxUltra25BPairingInSlab (Qv := Qv) C.disc.core D.disc.core
      {p | (x,p.1) ≠ (y,p.2) ∧ C.disc.core p.1 = D.disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D C.disc)
        (discCoreMap4D D.disc) p.1.1 p.2.1) Z := by
  dsimp only
  intro hNative
  have hx := cdxUltra25B_stage0_B_maps_eq_native outCaps hε S1 hOff hG_eq hB_A hB_B x
  have hy := cdxUltra25B_stage0_B_maps_eq_native outCaps hε S1 hOff hG_eq hB_A hB_B y
  dsimp only at hx hy
  rw [hx.2.1,hy.2.1,hx.2.2,hy.2.2]
  let F := extra05E_combinedCapFamily hε S1 hOff
  have hS : {p : ClosedD2 × ClosedD2 | (x,p.1) ≠ (y,p.2) ∧
      (F.cap (Sum.inl (x,true))).disc.core p.1 = (F.cap (Sum.inl (y,true))).disc.core p.2} =
      cdxUltra25B_nativeHits F (Sum.inl (x,true)) (Sum.inl (y,true)) := by
    ext p
    exact and_congr_left' (cdxUltra25B_native_B_key_iff hε S1 hOff x y p.1 p.2).symm
  rw [hS]
  exact hNative

/-- The actual initial parallel B family always admits simultaneously
chosen opposite pairs with one common closed slab-clear carrier, after
the native offset threshold has been chosen. This does not use any
post-separation B injectivity or assume a smooth Whitney cancellation. -/
theorem cdxUltra25B_exists_stage0_BB_pairing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      ∃ _hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4,
      ∀ (outCaps : Sub24OutwardCaps Qv hLift)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (_hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
        (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
        (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
          ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
            (S1.t k).torusMap j (torusBasisAMap p))
        (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
          ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
            (S1.t k).torusMap j (torusBasisBMap p)),
        ∃ Z : Set M, IsClosed Z ∧ Disjoint Z (extra05_bodyAndNeckSlabObs Qv) ∧
          ∀ x y : SwarmV5.SwarmStage1ParPunctureIdx S1,
            let C := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x,true)
            let D := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y,true)
            CdxUltra25BPairingInSlab (Qv := Qv) C.disc.core D.disc.core
              {p | (x,p.1) ≠ (y,p.2) ∧ C.disc.core p.1 = D.disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D C.disc)
                (discCoreMap4D D.disc) p.1.1 p.2.1) Z := by
  obtain ⟨ε,hε,hPair⟩ := cdxUltra25B_exists_native_geometric_BB_pairs hFull
  refine ⟨ε,hε,?_⟩
  intro outCaps S1 hOff hG_eq hB_A hB_B
  obtain ⟨Z,hCl,hDisj,hNative⟩ := hPair S1 hOff
  refine ⟨Z,hCl,hDisj,?_⟩
  intro x y
  obtain ⟨pair,_,_,hFill⟩ := hNative x y
  exact cdxUltra25B_stage0_BB_pair_of_native outCaps hε S1 hOff hG_eq hB_A hB_B Z x y
    ⟨pair,hFill⟩

end Pointwise
#print axioms cdxUltra25B_stage0_B_maps_eq_native
#print axioms CdxUltra25BPairingInSlab
#print axioms cdxUltra25B_stage0_BB_pair_of_native
#print axioms cdxUltra25B_exists_stage0_BB_pairing
end Poincare4DModern.Core
