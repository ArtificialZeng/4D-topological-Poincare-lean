import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_34_FibreSeparationThinning4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A selected base fibre which hits the contraction sphere cannot also meet
the exact narrow shell. This is stronger than mere disjointness of the
sphere core and the shell themselves. -/
def Cdx24P2SphereFibreClear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (S : Qv.Q.S.κ → Set M) : Prop :=
  ∀ k (p q : StandardHandle), p.1 = q.1 →
    (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ sub24NarrowClosedShellUnion Qv →
    (S1.B.base k).F (S1.ρ k) (handleToEuc4 q) ∉ S k

/-- Native selected ClosedLoc with the exact compact convex narrow-shell
projection and simultaneous fibrewise separation from preselected closed
contraction-sphere cores. All original Stage-1 conditions and the original
extra-obstacle quantifier order are retained. -/
theorem cdx24P2_exists_selected_convexProtectedHandoff
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ D : Qv.Q.S.κ → EmbeddedDisc2D,
      (∀ k, (D k).openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k (x : ClosedD2),
        (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
          x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard) ∧
      (∀ k u, u ∈ Metric.ball (0 : Euc 2) 2 →
        discCoreMap4D (Qv.Q.S.whitney k) ((D k).φ u) =
          (Qv.Q.cornerChart k).chart.scaledEmbed (cdx24P2QuarterModel u)) ∧
      ∀ U : Qv.Q.S.κ → Set (Euc 2),
        (∀ k, IsOpen (U k)) → (∀ k, (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k) →
        ∀ S : Qv.Q.S.κ → Set M, (∀ k, IsClosed (S k)) →
          (∀ k, Disjoint (sub24NarrowClosedShellUnion Qv) (S k)) →
        ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i) →
        ∀ Z_extra : Set M, IsClosed Z_extra →
          (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) →
          (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) →
          ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
            V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
            Cdx24P2NarrowProjection S1 U ∧ Cdx24P2SphereFibreClear S1 S := by
  classical
  choose D hDsmall _hDzero hDcover hDmap using hEx.body_quarter_chart
  have hChart (k : Qv.Q.S.κ) (u : Euc 2) (hu : u ∈ Metric.ball (0 : Euc 2) 2) :
      discCoreMap4D (Qv.Q.S.whitney k) ((D k).φ u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (cdx24P2QuarterModel u) := hDmap k u hu
  have hContact (k : Qv.Q.S.κ) (x : ClosedD2) :
      (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift k (D k)
      (fun x hx => (hDcover k x hx).1) (hChart k) x
  refine ⟨D,hDsmall,hContact,hChart,?_⟩
  intro U hU hDU S hS hGS ε hε Z hZ hZw hZc
  have hGcl := sub24_narrowClosedShellUnion_isClosed Qv hEx.toFull.cornerChart_lf
  have hGcol (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (sub24NarrowClosedShellUnion Qv) := by
    refine ((disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  have hGcore (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.S.whitney k).core '' (Subtype.val ⁻¹' (U k)ᶜ))
        (sub24NarrowClosedShellUnion Qv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hg
    exact hu (hDU k ((hContact k u).1 hg))
  have hProjBounds (k : Qv.Q.S.κ) :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
      ((hU k).isClosed_compl.preimage continuous_subtype_val) hGcl (hGcore k) (hGcol k)
  have hFibreBounds (k : Qv.Q.S.κ) :=
    cdx24P2_exists_thinning_separating_fibre_contacts Qv k hGcl (hS k) (hGS k) (hGcol k)
  choose aP ρP haP hρP hAvoid using hProjBounds
  choose aF ρF haF hρF hFibre using hFibreBounds
  obtain ⟨S1,hClear,ha,hρ⟩ :=
    cdx24P2_stage1_closedLoc_withBounds η_fill Qv hLift ε hε
      (fun k => max (aP k) (aF k)) (fun k => min (ρP k) (ρF k))
      (fun k => max_lt (haP k) (haF k)) (fun k => lt_min (hρP k) (hρF k)) Z hZ hZw hZc
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 :=
    (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  refine ⟨S1,hClear,?_,?_⟩
  · intro k p hp
    by_contra hnot
    exact Set.disjoint_left.mp
      (hAvoid k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha k))
        (S1.B.a_room k).2 (S1.ρ k).2.1 ((hρ k).trans (min_le_left _ _)) (hρ1 k))
      ⟨_,⟨p,hnot,rfl⟩,rfl⟩ hp
  · intro k p q he hp
    exact hFibre k (S1.B.a k) (S1.ρ k).1 ((le_max_right _ _).trans (ha k))
      (S1.B.a_room k).2 (S1.ρ k).2.1 ((hρ k).trans (min_le_right _ _)) (hρ1 k) p q he hp

end
#print axioms cdx24P2_exists_selected_convexProtectedHandoff
end Poincare4DModern.Core
