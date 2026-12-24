import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D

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

/-- Simultaneous native choice of the pre-Stage-1 sphere family,
the exact convex guard and a closed-local-fill handoff.
Every maximum puncture fibre clears all sphere cores, foreign base
charts clear each sphere, and a shell-contact fibre clears every sphere.
The only remaining sphere-versus-torus contacts can be on the actual
strict neck pieces, not on local fills or full parallel tori. -/
theorem cdx24P2_exists_sphereGuard_selection_of_preSpheres
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ)
      (U : Qv.Q.S.κ → Set (Euc 2)),
      (∀ k, 0 < d k) ∧
      (∀ k, U k = (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard) ∧
      (∀ k, IsOpen (U k)) ∧
      (∀ k, U k ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k, (sph k).x_hit.1 ∉ U k) ∧
      (∀ k, (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard) ∧
      ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
        Cdx24P2NarrowProjection S1 U ∧
        Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
        (∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core)) ∧
        (∀ k m, m ≠ k →
          Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
            (Set.range (sph m).sphere.core)) := by
  classical
  choose D hDsmall _hDzero hDcover hDmap using hEx.body_quarter_chart
  have hContact (k : Qv.Q.S.κ) (x : ClosedD2) :
      (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift k (D k)
      (fun x hx => (hDcover k x hx).1) (hDmap k) x
  let V (k : Qv.Q.S.κ) : Set (Euc 2) :=
    Metric.ball 0 1 ∩ (D k).φ ⁻¹' {(sph k).x_hit.1}ᶜ
  have hV (k : Qv.Q.S.κ) : IsOpen (V k) :=
    ((D k).cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num))).isOpen_inter_preimage
      Metric.isOpen_ball isClosed_singleton.isOpen_compl
  have hDV (k : Qv.Q.S.κ) : cdx24P2ConvexQuarterGuard ⊆ V k := by
    intro u hu
    have hu1 : ‖u‖ < 1 := by nlinarith [hu.1,norm_nonneg u]
    refine ⟨mem_ball_zero_iff.mpr hu1,?_⟩
    intro he
    have he' : (D k).φ u = (sph k).x_hit.1 := Set.mem_singleton_iff.mp he
    exact (sph k).x_hit_not_mem_narrowShell ((hContact k (sph k).x_hit).2 ⟨u,hu,he'⟩)
  have hE (k : Qv.Q.S.κ) :=
    cdx24P2_convexQuarterGuard_compact.exists_thickening_subset_open (hV k) (hDV k)
  choose d hd hdV using hE
  let U (k : Qv.Q.S.κ) : Set (Euc 2) :=
    (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard
  have hTh (k : Qv.Q.S.κ) : Metric.thickening (d k) cdx24P2ConvexQuarterGuard ⊆
      Metric.ball (0 : Euc 2) 2 := fun _ hx =>
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) ((hdV k hx).1)
  have hU (k : Qv.Q.S.κ) : IsOpen (U k) := by
    have he : U k = (D k).openImg ∩ (D k).φ_inv ⁻¹' Metric.thickening (d k) cdx24P2ConvexQuarterGuard := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨?_,?_⟩
        · rw [← (D k).maps_to]
          exact ⟨u,hTh k hu,rfl⟩
        · rw [Set.mem_preimage,(D k).left_inv u (hTh k hu)]
          exact hu
      · rintro ⟨hy,hy'⟩
        exact ⟨(D k).φ_inv y,hy',(D k).right_inv y hy⟩
    rw [he]
    exact (D k).cd_inv.continuousOn.isOpen_inter_preimage (D k).isOpen_img Metric.isOpen_thickening
  have hUsmall (k : Qv.Q.S.κ) : U k ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    apply (Set.image_mono (hTh k)).trans
    rw [(D k).maps_to]
    exact hDsmall k
  have hUhit (k : Qv.Q.S.κ) : (sph k).x_hit.1 ∉ U k := by
    rintro ⟨u,hu,he⟩
    exact (hdV k hu).2 (Set.mem_singleton_iff.mpr he)
  have hDU (k : Qv.Q.S.κ) : (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k :=
    Set.image_mono (Metric.self_subset_thickening (hd k) _)
  let G : Set M := sub24NarrowClosedShellUnion Qv
  let S : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hGcl : IsClosed G := sub24_narrowClosedShellUnion_isClosed Qv hEx.toFull.cornerChart_lf
  have hScl : IsClosed S :=
    sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull oc sph
  have hGS : Disjoint G S := by
    rw [Set.disjoint_left]
    rintro y hy hs
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hs
    obtain ⟨k,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp ((sph m).clear_parTorusShell k)
      hm ⟨z,hz.1,rfl⟩
  have hGcol (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) G := by
    refine ((disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  have hGcore (k : Qv.Q.S.κ) :
      Disjoint ((Qv.Q.S.whitney k).core '' (Subtype.val ⁻¹' (U k)ᶜ)) G := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hg
    exact hx (hDU k ((hContact k x).1 hg))
  have hP (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    ((hU k).isClosed_compl.preimage continuous_subtype_val) hGcl (hGcore k) (hGcol k)
  have hF (k : Qv.Q.S.κ) :=
    cdx24P2_exists_thinning_separating_fibre_contacts Qv k hGcl hScl hGS (hGcol k)
  have hB (k : Qv.Q.S.κ) := cdx24P2_preSphere_selected_base_bounds hEx.toFull sph k
  choose aP ρP haP hρP hAvoid using hP
  choose aF ρF haF hρF hFibre using hF
  choose aB ρB haB hρB hBase using hB
  obtain ⟨S1,hClear,ha,hρ⟩ := cdx24P2_stage1_closedLoc_withBounds η_fill Qv hLift ε hε
    (fun k => max (max (aP k) (aF k)) (aB k))
    (fun k => min (min (ρP k) (ρF k)) (ρB k))
    (fun k => max_lt (max_lt (haP k) (haF k)) (haB k))
    (fun k => lt_min (lt_min (hρP k) (hρF k)) (hρB k)) Z hZ hZw hZc
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 :=
    (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  have hBases (k : Qv.Q.S.κ) := hBase k (S1.B.a k) (S1.ρ k).1
    ((le_max_right _ _).trans (ha k)) (S1.B.a_room k).2 (S1.ρ k).2.1
    ((hρ k).trans (min_le_right _ _)) (hρ1 k)
  refine ⟨D,d,U,hd,fun _ => rfl,hU,hUsmall,hUhit,
    hDU,hContact,S1,hClear,?_,?_,?_,?_⟩
  · intro k p hp
    by_contra hnot
    exact Set.disjoint_left.mp
      (hAvoid k (S1.B.a k) (S1.ρ k).1
        ((le_max_left _ _).trans ((le_max_left _ _).trans (ha k)))
        (S1.B.a_room k).2 (S1.ρ k).2.1
        ((hρ k).trans ((min_le_left _ _).trans (min_le_left _ _))) (hρ1 k))
      ⟨_,⟨p,hnot,rfl⟩,rfl⟩ hp
  · intro k p q he hp
    exact hFibre k (S1.B.a k) (S1.ρ k).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ha k)))
      (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ k).trans ((min_le_left _ _).trans (min_le_right _ _))) (hρ1 k) p q he hp
  · intro k j m
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hm
    exact (hBases k).1 p ⟨j,hp.trans ((S1.δ k).2 j).2⟩ (Set.mem_iUnion.mpr ⟨m,hm⟩)
  · intro k m hmk
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩ hm
    exact (hBases k).2 p m hmk hm

/-- Select all data from the native Stage-3 export. -/
theorem cdx24P2_exists_actual_sphereGuard_selection
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
      (D : Qv.Q.S.κ → EmbeddedDisc2D) (d : Qv.Q.S.κ → ℝ)
      (U : Qv.Q.S.κ → Set (Euc 2)),
      (∀ k, 0 < d k) ∧
      (∀ k, U k = (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard) ∧
      (∀ k, IsOpen (U k)) ∧
      (∀ k, U k ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k, (sph k).x_hit.1 ∉ U k) ∧
      (∀ k, (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ U k) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard) ∧
      ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
        Cdx24P2NarrowProjection S1 U ∧
        Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
        (∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core)) ∧
        (∀ k m, m ≠ k →
          Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
            (Set.range (sph m).sphere.core)) := by
  obtain ⟨sph⟩ := sub24Prot_exists_preSpheres_all Qv hLift hEx.toFull oc
  exact ⟨sph,cdx24P2_exists_sphereGuard_selection_of_preSpheres hEx oc sph ε hε Z hZ hZw hZc⟩

end
#print axioms cdx24P2_exists_sphereGuard_selection_of_preSpheres
#print axioms cdx24P2_exists_actual_sphereGuard_selection
end Poincare4DModern.Core
