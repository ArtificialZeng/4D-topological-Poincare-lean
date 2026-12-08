import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

/-! The actual native parallel B disks carry opposite-sign pairs before
Sub2.4 moves them. Extract one representative per unoriented self hit,
and use the supplied Whitney-loop fills without changing their carriers.
This is pairing data before separation, not a smooth cancellation move. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Native
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}

abbrev cdxUltra25B_nativeHits (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a b : F.Idx) : Set (ClosedD2 × ClosedD2) :=
  {p | (F.label a,p.1,F.offset a) ≠ (F.label b,p.2,F.offset b) ∧
    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}

abbrev cdxUltra25B_nativeSign (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a b : F.Idx) (p : ClosedD2 × ClosedD2) : ℤ :=
  manifoldTransverseSign4D P.orient (discCoreMap4D (F.cap a).disc)
    (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1

abbrev CdxUltra25BNativePairing (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a b : F.Idx) :=
  SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill)
    Qv.Q.bodyObstacle_v4 (F.cap a).disc.core (F.cap b).disc.core
    (cdxUltra25B_nativeHits F a b) (cdxUltra25B_nativeSign F a b)

def cdxUltra25B_nativeSwap (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a : F.Idx) (p : cdxUltra25B_nativeHits F a a) :
    cdxUltra25B_nativeHits F a a :=
  ⟨(p.1.2,p.1.1),p.2.1.symm,p.2.2.symm⟩

/-- Distinct stage-one parallel B labels are not identified by the native
parameter key, even when their torus target corners coincide. -/
theorem cdxUltra25B_native_B_key_iff
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
    (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2) :
    let F := extra05E_combinedCapFamily hε S1 hOff
    let a : F.Idx := Sum.inl (x,true)
    let b : F.Idx := Sum.inl (y,true)
    (F.label a,u,F.offset a) ≠ (F.label b,v,F.offset b) ↔ (x,u) ≠ (y,v) := by
  dsimp only
  constructor
  · intro hne he
    have hx : x = y := congrArg Prod.fst he
    have hu : u = v := congrArg Prod.snd he
    subst y; subst v
    exact hne rfl
  · intro hne he
    have hu : u = v := congrArg (fun p => p.2.1) he
    have hl : S1.parTorusLabel x.1 x.2.1 x.2.2 = S1.parTorusLabel y.1 y.2.1 y.2.2 :=
      congrArg (fun p => p.1.1) he
    have ho := congrArg (fun p => p.2.2) he
    change -(8 * S1.parTorusAlpha x.1 x.2.1 x.2.2) =
      -(8 * S1.parTorusAlpha y.1 y.2.1 y.2.2) at ho
    have hx : x = y := by
      by_contra hxy
      exact sub24_stage1_parTorus_alpha_ne S1 hxy hl (by linarith)
    exact hne (Prod.ext hx hu)

/-- A positive representative for each geometrically distinct native
pairing orbit. For a self pair the representatives are counted modulo
parameter swap; for distinct caps the order is fixed. -/
def CdxUltra25BNativeOrbitPairs
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a b : F.Idx) (pair : CdxUltra25BNativePairing F a b) : Prop :=
  ∃ A : Set (cdxUltra25B_nativeHits F a b),
    (∀ p ∈ A, cdxUltra25B_nativeSign F a b p.1 = 1) ∧
    (∀ p : cdxUltra25B_nativeHits F a b, cdxUltra25B_nativeSign F a b p.1 = 1 →
      ∃! q : A, p.1 = q.1.1 ∨ (a = b ∧ p.1 = (q.1.1.2,q.1.1.1))) ∧
    (∀ p : cdxUltra25B_nativeHits F a b, cdxUltra25B_nativeSign F a b p.1 = -1 →
      ∃! q : A, p.1 = (pair.inv q.1).1 ∨
        (a = b ∧ p.1 = ((pair.inv q.1).1.2,(pair.inv q.1).1.1))) ∧
    (∀ p : cdxUltra25B_nativeHits F a b, |cdxUltra25B_nativeSign F a b p.1| = 1)

theorem cdxUltra25B_native_orbit_pairs
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a b : F.Idx) (pair : CdxUltra25BNativePairing F a b) :
    CdxUltra25BNativeOrbitPairs F a b pair := by
  classical
  by_cases hab : a = b
  · subst b
    let S := cdxUltra25B_nativeHits F a a
    let sg := fun p : S => cdxUltra25B_nativeSign F a a p.1
    let s := cdxUltra25B_nativeSwap F a
    let : Fintype S := pair.finite.fintype
    have hs : Involutive s := fun p => Subtype.ext (Prod.ext rfl rfl)
    have hn : ∀ p : S, s p ≠ p := by
      intro p he
      have hp : p.1.2 = p.1.1 := congrArg (fun q : S => q.1.1) he
      exact p.2.1 (by rw [hp])
    have hss : ∀ p : S, sg (s p) = sg p := by
      intro p
      have he : discCoreMap4D (F.cap a).disc p.1.1.1 =
          discCoreMap4D (F.cap a).disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core _ p.1.1,discCoreMap4D_eq_core _ p.1.2]
        exact p.2.2
      exact manifoldTransverseSign4D_symm P.orient _ _ _ _ he
    obtain ⟨A,hA,hPos,hNeg⟩ := cdxUltra25B_select_orbit_pairs sg s pair.inv hs hn hss
      pair.involutive pair.opposite
    refine ⟨A,hA,?_,?_,pair.sign_abs⟩
    · intro p hp
      obtain ⟨q,hq,huniq⟩ := hPos p hp
      refine ⟨q,?_,?_⟩
      · rcases hq with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr ⟨rfl,congrArg Subtype.val h⟩
      · intro q' hq'
        apply huniq
        rcases hq' with h | ⟨_,h⟩
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
    · intro p hp
      obtain ⟨q,hq,huniq⟩ := hNeg p hp
      refine ⟨q,?_,?_⟩
      · rcases hq with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr ⟨rfl,congrArg Subtype.val h⟩
      · intro q' hq'
        apply huniq
        rcases hq' with h | ⟨_,h⟩
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
  · let A : Set (cdxUltra25B_nativeHits F a b) :=
      {p | cdxUltra25B_nativeSign F a b p.1 = 1}
    refine ⟨A,fun _ h => h,?_,?_,pair.sign_abs⟩
    · intro p hp
      refine ⟨⟨p,hp⟩,Or.inl rfl,?_⟩
      rintro q (he | ⟨h,_⟩)
      · exact Subtype.ext (Subtype.ext he.symm)
      · exact (hab h).elim
    · intro p hp
      have hpos : pair.inv p ∈ A := by
        change cdxUltra25B_nativeSign F a b (pair.inv p).1 = 1
        rw [pair.opposite,hp]
        decide
      refine ⟨⟨pair.inv p,hpos⟩,Or.inl (congrArg Subtype.val (pair.involutive p).symm),?_⟩
      rintro q (he | ⟨h,_⟩)
      · apply Subtype.ext
        exact pair.involutive.injective ((Subtype.ext he).symm.trans (pair.involutive p).symm)
      · exact (hab h).elim

/-- The original threshold already supplies continuous fillings for
every actual B/B native hit, including a geometric matching of self
hits. The same closed slab-clear carrier works for the entire family. -/
theorem cdxUltra25B_exists_native_geometric_BB_pairs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      ∃ hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4,
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩),
        let F := extra05E_combinedCapFamily hε S1 hOff
        ∃ Z : Set M, IsClosed Z ∧ Disjoint Z (extra05_bodyAndNeckSlabObs Qv) ∧
          ∀ x y : SwarmV5.SwarmStage1ParPunctureIdx S1,
            let a : F.Idx := Sum.inl (x,true)
            let b : F.Idx := Sum.inl (y,true)
            ∃ pair : CdxUltra25BNativePairing F a b,
              CdxUltra25BNativeOrbitPairs F a b pair ∧
              (∀ p : cdxUltra25B_nativeHits F a b,
                ‖p.1.1.1‖ < 1/2 ∧ ‖p.1.2.1‖ < 1/2) ∧
              (∀ p : cdxUltra25B_nativeHits F a b, ∃ D : C(ClosedD2,M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
                    (pair.hit p) (pair.hit (pair.inv p)) z) ∧
                  Set.range D ⊆ Z ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D)) := by
  obtain ⟨ε,hε,hFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  refine ⟨ε,hε,?_⟩
  intro S1 hOff
  let F := extra05E_combinedCapFamily hε S1 hOff
  obtain ⟨pair,Z,hZ,hDisj,hD⟩ := hFill F
  refine ⟨Z,hZ,hDisj,?_⟩
  intro x y
  dsimp only
  let a : F.Idx := Sum.inl (x,true)
  let b : F.Idx := Sum.inl (y,true)
  refine ⟨pair a b,cdxUltra25B_native_orbit_pairs F a b (pair a b),?_,hD a b⟩
  intro p
  exact ⟨f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F p.2.1 p.2.2,
    f3s2_selectedParSubcap_hit_lt_half hFull.toV6AttackExtra F (Ne.symm p.2.1) p.2.2.symm⟩

end Native
#print axioms cdxUltra25B_nativeSwap
#print axioms cdxUltra25B_native_B_key_iff
#print axioms CdxUltra25BNativeOrbitPairs
#print axioms cdxUltra25B_native_orbit_pairs
#print axioms cdxUltra25B_exists_native_geometric_BB_pairs
end Poincare4DModern.Core
