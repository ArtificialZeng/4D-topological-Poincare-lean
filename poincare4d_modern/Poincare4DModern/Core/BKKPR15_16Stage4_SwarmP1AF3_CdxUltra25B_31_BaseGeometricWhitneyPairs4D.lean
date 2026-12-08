import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

/-! Extract geometric, rather than ordered, self-intersection pairs from
the actual filled-pairing data of separated base B meridians. A chosen
edge retains its supplied continuous Whitney filling. This does not
supply an embedded or framed Whitney disk. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

abbrev cdxUltra25B_baseSelfHits
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) (k : Qv.Q.S.κ) :=
  {p : ClosedD2 × ClosedD2 | ((k,true),p.1) ≠ ((k,true),p.2) ∧
    (sep.M_B1 k).disc.core p.1 = (sep.M_B1 k).disc.core p.2}

def cdxUltra25B_swapBaseSelfHit
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) (k : Qv.Q.S.κ)
    (p : cdxUltra25B_baseSelfHits sep k) : cdxUltra25B_baseSelfHits sep k :=
  ⟨(p.1.2,p.1.1),p.2.1.symm,p.2.2.symm⟩

abbrev cdxUltra25B_baseSelfSign
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) (k : Qv.Q.S.κ)
    (p : ClosedD2 × ClosedD2) : ℤ :=
  manifoldTransverseSign4D P.orient (discCoreMap4D (sep.M_B1 k).disc)
    (discCoreMap4D (sep.M_B1 k).disc) p.1.1 p.2.1

abbrev CdxUltra25BBaseSelfPairing
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) (k : Qv.Q.S.κ) :=
  SwarmV5.SwarmFilledPairing r (extra05_r1WhitRadius η_fill) (v0Stage4Obs Qv)
    (sep.M_B1 k).disc.core (sep.M_B1 k).disc.core (cdxUltra25B_baseSelfHits sep k)
    (cdxUltra25B_baseSelfSign sep k)

/-- The ordered pairing preserved in Sub2.4 can be restricted to a
matching of unoriented parameter-pair orbits, without replacing the
given filling loops. Every positive and every negative orbit is used
once, including when the original pairing does not commute with swap. -/
theorem cdxUltra25B_base_geometric_whitney_pairs
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) (k : Qv.Q.S.κ) :
    ∃ (pair : CdxUltra25BBaseSelfPairing sep k)
      (A : Set (cdxUltra25B_baseSelfHits sep k)),
      (∀ p ∈ A, cdxUltra25B_baseSelfSign sep k p.1 = 1) ∧
      (∀ p : cdxUltra25B_baseSelfHits sep k, cdxUltra25B_baseSelfSign sep k p.1 = 1 →
        ∃! q : A, p = q.1 ∨ p = cdxUltra25B_swapBaseSelfHit sep k q.1) ∧
      (∀ p : cdxUltra25B_baseSelfHits sep k, cdxUltra25B_baseSelfSign sep k p.1 = -1 →
        ∃! q : A, p = pair.inv q.1 ∨ p = cdxUltra25B_swapBaseSelfHit sep k (pair.inv q.1)) ∧
      (∀ p : cdxUltra25B_baseSelfHits sep k, |cdxUltra25B_baseSelfSign sep k p.1| = 1) ∧
      (∀ p : A, ∃ D : C(ClosedD2,M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (sep.M_B1 k).disc.core (sep.M_B1 k).disc.core
            p.1.1.1 (pair.inv p.1).1.1 p.1.1.2 (pair.inv p.1).1.2
            (pair.hit p.1) (pair.hit (pair.inv p.1)) z) ∧
        Set.range D ⊆ sep.Z_fill_sep ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range D)) := by
  classical
  let S := cdxUltra25B_baseSelfHits sep k
  let sg := fun p : S => cdxUltra25B_baseSelfSign sep k p.1
  obtain ⟨pair,hFill⟩ := sep.hM1_pair k k true
  let pp : CdxUltra25BBaseSelfPairing sep k := pair
  let : Fintype S := pp.finite.fintype
  let s := cdxUltra25B_swapBaseSelfHit sep k
  have hs : Involutive s := fun p => Subtype.ext (Prod.ext rfl rfl)
  have hsn : ∀ p : S, s p ≠ p := fun p h => p.2.1 (congrArg (fun q : S => ((k,true),q.1.2)) h)
  have hss : ∀ p : S, sg (s p) = sg p := by
    intro p
    have hEq : discCoreMap4D (sep.M_B1 k).disc p.1.1.1 =
        discCoreMap4D (sep.M_B1 k).disc p.1.2.1 := by
      rw [discCoreMap4D_eq_core _ p.1.1,discCoreMap4D_eq_core _ p.1.2]
      exact p.2.2
    exact manifoldTransverseSign4D_symm P.orient _ _ _ _ hEq
  obtain ⟨A,hA,hPos,hNeg⟩ := cdxUltra25B_select_orbit_pairs sg s pp.inv hs hsn hss
    pp.involutive pp.opposite
  exact ⟨pp,A,hA,hPos,hNeg,pp.sign_abs,fun p => hFill p.1⟩

#print axioms cdxUltra25B_swapBaseSelfHit
#print axioms cdxUltra25B_base_geometric_whitney_pairs
end Poincare4DModern.Core
