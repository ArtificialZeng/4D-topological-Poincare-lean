import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_15_RegularSphereParam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport of the two localized polar sheets through an injective
puncture parametrization. The entire inner-double-point statement and
the smooth germ agreement follow from the raw sphere data. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Finiteness survives restriction to an injectively parametrized spherical
region, including every ordered double point, not just generic intersections. -/
theorem cdx25B2_puncture_finDP
    (G : CInfFramedSphere M K) (D : SmoothCap4D b)
    (σ : ClosedD2 → SphereS2) (hσ : Injective σ)
    (hCore : ∀ u, D.disc.core u = G.core (σ u))
    (hFin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}.Finite) :
    D.disc.doublePoints.Finite := by
  let f : ClosedD2 × ClosedD2 → SphereS2 × SphereS2 := fun p => (σ p.1,σ p.2)
  apply Set.Finite.of_injOn (f := f) _ _ hFin
  · intro p hp
    change p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2 at hp
    exact ⟨fun he => hp.1 (hσ he),(hCore _).symm.trans (hp.2.trans (hCore _))⟩
  · intro p _ q _ he
    exact Prod.ext (hσ (congrArg Prod.fst he)) (hσ (congrArg Prod.snd he))

/-- The punctured core has its double points strictly in the two
sheet balls as soon as the unpunctured core does. -/
theorem cdx25B2_puncture_dp_in_balls
    (G : CInfFramedSphere M K) (D : SmoothCap4D b)
    (σ : ClosedD2 → SphereS2) (hσ : Injective σ)
    (hCore : ∀ u, D.disc.core u = G.core (σ u))
    {r₀ : ℝ} {c : Bool → Euc 2} {R : Bool → ℝ}
    (hRaw : ∀ p q : SphereS2, p ≠ q → G.core p = G.core q →
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1/2-r₀ ∧ p = swarmContractionCapParam s u) ∧
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1/2-r₀ ∧ q = swarmContractionCapParam s u))
    (hMem : ∀ (s : Bool) (u v : ClosedD2), σ u = swarmContractionCapParam s v →
      ‖(v : Euc 2)‖ < 1/2-r₀ → u.1 ∈ Metric.ball (c s) (R s))
    (hHalf : ∀ s, Metric.ball (c s) (R s) ⊆ Metric.ball (0 : Euc 2) (1/2)) :
    ∀ p ∈ D.disc.doublePoints, ‖(p.1 : Euc 2)‖ < 1/2 ∧ ‖(p.2 : Euc 2)‖ < 1/2 := by
  intro p hp
  change p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2 at hp
  obtain ⟨⟨s,u,hu,hp₁⟩,⟨t,v,hv,hp₂⟩⟩ := hRaw (σ p.1) (σ p.2)
    (fun he => hp.1 (hσ he)) ((hCore _).symm.trans (hp.2.trans (hCore _)))
  exact ⟨mem_ball_zero_iff.mp (hHalf s (hMem s _ _ hp₁ hu)),
    mem_ball_zero_iff.mp (hHalf t (hMem t _ _ hp₂ hv))⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {k : Qv.Q.S.κ}
  {Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k}
  {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}

/-- Exact sheet agreement after puncturing produces the literal frozen S32
two-ball certificate, including the germ needed by the derivative-based
pairing engine. No transversality or pairing is required of the new cap. -/
theorem cdx25B2_puncture_twoBall
    (G : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (D : SmoothCap4D b) (σ : ClosedD2 → SphereS2)
    (hCore : ∀ u, D.disc.core u = G.core (σ u))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀le : r₀ ≤ Th.r_hit)
    (o : Bool → ClosedD2) (ho₀ : ∀ s, 0 < ‖(o s : Euc 2)‖)
    (ho₁ : ∀ s, ‖(o s : Euc 2)‖ < Th.ε_sheet)
    (hSheet : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1/2-r₀ →
      G.core (swarmContractionCapParam s u) =
        (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1,(o s).1)))
    (hHits : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2), G.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1/2-r₀ ∧ q = swarmContractionCapParam s u)
    (c : Bool → Euc 2) (R δ : Bool → ℝ) (φ : Bool → Euc 2 → Euc 2)
    (hR : ∀ s, 0 < R s) (hδ : ∀ s, 0 < δ s)
    (hHalf : ∀ s, Metric.closedBall (c s) (R s) ⊆ Metric.ball (0 : Euc 2) (1/2))
    (hDisj : Disjoint (Metric.closedBall (c true) (R true)) (Metric.closedBall (c false) (R false)))
    (hφcd : ∀ s, ContDiffOn ℝ ∞ (φ s) (Metric.ball (c s) (R s+δ s)))
    (hφbij : ∀ s z, z ∈ Metric.closedBall (c s) (R s) → Bijective (fderiv ℝ (φ s) z))
    (hφinj : ∀ s, InjOn (φ s) (Metric.closedBall (c s) (R s)))
    (hφimg : ∀ s, φ s '' Metric.closedBall (c s) (R s) = Metric.closedBall (0 : Euc 2) (1/2-r₀))
    (hφimgO : ∀ s, φ s '' Metric.ball (c s) (R s) = Metric.ball (0 : Euc 2) (1/2-r₀))
    (hParam : ∀ (s : Bool) (u v : ClosedD2), u.1 ∈ Metric.closedBall (c s) (R s) →
      v.1 = φ s u.1 → σ u = swarmContractionCapParam s v)
    (hMem : ∀ (s : Bool) (u v : ClosedD2), σ u = swarmContractionCapParam s v →
      ‖(v : Euc 2)‖ < 1/2-r₀ → u.1 ∈ Metric.ball (c s) (R s)) :
    Nonempty (S32CSub25TwoBallSheetData Qv hLift S1 sep k Th D) := by
  have hagree (s : Bool) (u : ClosedD2) (hu : u.1 ∈ Metric.closedBall (c s) (R s)) :
      D.disc.core u = (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (φ s u.1,(o s).1)) := by
    have hv : ‖φ s u.1‖ ≤ 1/2-r₀ := by
      apply mem_closedBall_zero_iff.mp
      rw [← hφimg s]
      exact ⟨_,hu,rfl⟩
    let v : ClosedD2 := ⟨φ s u.1,mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [hCore u,hParam s u v hu rfl]
    exact hSheet s v hv
  refine ⟨{
    r₀ := r₀, hr₀_pos := hr₀, hr₀_le := hr₀le
    o_s := o, ho_pos := ho₀, ho_lt := ho₁
    c_s := c, R_s := R, hR_pos := hR, hBall_half := hHalf, hBalls_disj := hDisj
    φ_s := φ, δ_s := δ, hδ_pos := hδ, hφ_cd := hφcd, hφ_bij := hφbij
    hφ_inj := hφinj, hφ_image := hφimg, hφ_image_open := hφimgO
    hAgree_ball := fun s z hz => hagree s _ hz
    hAgree_germ := ?_, hHits_in_balls := ?_ }⟩
  · intro s z hz
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    have hxc := Metric.ball_subset_closedBall hx
    let u : ClosedD2 := ⟨x,Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) (hHalf s hxc))⟩
    change discCoreMap4D D.disc u.1 = _
    rw [discCoreMap4D_eq_core]
    exact hagree s u hxc
  · intro m z v he
    obtain ⟨s,u,hu,hp⟩ := hHits m (σ z) v ((hCore z).symm.trans he)
    have hm := hMem s z u hp hu
    cases s
    · exact Or.inr hm
    · exact Or.inl hm

end

#print axioms cdx25B2_puncture_finDP
#print axioms cdx25B2_puncture_dp_in_balls
#print axioms cdx25B2_puncture_twoBall
end Poincare4DModern.Core
