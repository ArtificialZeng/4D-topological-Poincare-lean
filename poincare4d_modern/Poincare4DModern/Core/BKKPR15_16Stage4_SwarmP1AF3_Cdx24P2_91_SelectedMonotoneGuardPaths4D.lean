import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_64_MonotoneStage1Band4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02D_Pass2BFamilySep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_76_SelectedCompactGuardHandoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_63_SelectedPass1SafePaths4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Same actual compact-guard construction, additionally thinning
every retained fibre off the entire exact-neck/slab union outside
the parameter guard. This is a stronger strict-meridian path input. -/
theorem cdx24P2_exists_monotone_guardPaths_handoff
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (a_req ρ_req : Qv.Q.S.κ → ℝ)
    (ha_req : ∀ k, a_req k < 1/2) (hρ_req : ∀ k, 0 < ρ_req k)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z : Set M) (hZ : IsClosed Z)
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z)
    (hCr : extra05E_crescentUnion Qv ⊆ Z)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZc : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (boxSpec : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv oc.toF3S2.clean.carrierUnion k)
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
      (∀ k, IsCompact ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard)) ∧
      (∀ k, (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ⊆ Metric.ball (0 : Euc 2) (7/16)) ∧
      (∀ k, (sph k).x_hit.1 ∉ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard) ∧
      ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
        Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
        Cdx24P2NarrowProjection S1 U ∧
        (∀ k (p : StandardHandle),
          (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈
            (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) → (p.1 : Euc 2) ∈ U k) ∧
        Cdx24P2SphereFibreClear S1 (fun _ => ⋃ m, Set.range (sph m).sphere.core) ∧
        (∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core)) ∧
        (∀ k m, m ≠ k →
          Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
            (Set.range (sph m).sphere.core)) ∧
        (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
        (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
        (∀ k j, Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) ⊆
            (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ∨
          Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j))
            ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard)) ∧
        (∀ k (u : Euc 2), ‖u‖ < 1 →
          (∀ j, (S1.δ k).1 j < ‖u - (S1.C k).u j‖) →
          u ∉ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard →
          ∃ γ : C(unitInterval,Euc 2), γ 0 = u ∧ γ 1 = (sph k).x_hit.1 ∧
            ∀ t : unitInterval, ‖γ t‖ < 1 ∧
              (∀ j, (S1.δ k).1 j < ‖γ t - (S1.C k).u j‖) ∧
              γ t ∉ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ∧
              (∀ v : ClosedD2, (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (γ t,v.1)) ∉
                (sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))) ∧
        (∀ k j, ¬ S1.isParTorus k j → Cdx24P2LocalGuardRadialClass S1 boxSpec k j) ∧
        (∀ k m, m ≠ k → Disjoint
          ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ)) (boxSpec m).B_out) ∧
        (∀ k u, u ∈ (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard →
          ∀ v : Euc 2, ‖v‖ ≤ 2 →
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∈
              Qv.swarmClosedTorusCarrier k ∪ (boxSpec k).B_box ∧
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉
              ⋃ m, Set.range (sph m).sphere.core) ∧
        ∃ roundSphere : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅,
          (∀ m, (roundSphere m).sphere = (sph m).sphere ∧ (roundSphere m).x_hit = (sph m).x_hit) ∧
          Nonempty (∀ k, Sub24TrimConvexBaseGuard Qv hLift S1 k
            (Set.range (roundSphere k).sphere.core) (roundSphere k).x_hit.1
            (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv))) := by
  classical
  obtain ⟨boxSpec,hBoxCtr,_hBoxSph,hBoxW,hBoxC⟩ := cdx24P2_exists_selected_compactGuardSpecs hEx oc sph
    oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed
    (fun k => (hZw k).mono_right hCar)
  obtain ⟨O,hO,hCtr,hRadClass⟩ := cdx24P2_exists_guardRadialClassifier_rooms hEx
    oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed
    (fun k => (hZw k).mono_right hCar) boxSpec hBoxCtr hBoxW
  have hRoom (k : Qv.Q.S.κ) := cdx24P2_exists_localPuncture_open_room k
    (fun j => O ⟨k,j⟩) (fun j => hO ⟨k,j⟩) (fun j => hCtr ⟨k,j⟩)
  choose aL ρL δL haL hρL hδL hAv using hRoom
  choose D hDsmall _hDzero hDcover hDmap using hEx.body_quarter_chart
  have hContact (k : Qv.Q.S.κ) (x : ClosedD2) :
      (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift k (D k)
      (fun x hx => (hDcover k x hx).1) (hDmap k) x
  have hHit0 (k : Qv.Q.S.κ) : (sph k).x_hit.1 ∉ (D k).φ '' cdx24P2ConvexQuarterGuard :=
    fun h => (sph k).x_hit_not_mem_narrowShell ((hContact k (sph k).x_hit).2 h)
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
  let A (k : Qv.Q.S.κ) :=
    discCoreMap4D (Qv.Q.S.whitney k) ⁻¹' ((boxSpec k).V ∩ Sᶜ)
  have hA (k : Qv.Q.S.κ) : IsOpen (A k) :=
    ((boxSpec k).hV.inter hScl.isOpen_compl).preimage
      (swarmW03_contMDiff_discCoreMap4D (Qv.Q.S.whitney k)).continuous
  have hDA (k : Qv.Q.S.κ) : (D k).φ '' cdx24P2ConvexQuarterGuard ⊆ A k := by
    intro u hu
    have huSmall : u ∈ Metric.ball (0:Euc 2) (7/16) := by
      apply hDsmall k
      rw [← (D k).maps_to]
      apply Set.image_mono _ hu
      intro v hv
      rw [mem_ball_zero_iff]
      nlinarith [hv.1,norm_nonneg v]
    let x : ClosedD2 := ⟨u,Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (7/16:ℝ) ≤ 1) huSmall)⟩
    have hGx := (hContact k x).2 hu
    change discCoreMap4D (Qv.Q.S.whitney k) x.1 ∈ (boxSpec k).V ∩ Sᶜ
    rw [discCoreMap4D_eq_core]
    exact ⟨(boxSpec k).hContact ⟨⟨x,rfl⟩,hGx⟩,fun h => Set.disjoint_left.mp hGS hGx h⟩
  let Z_ext (k : Qv.Q.S.κ) : Set (Euc 2) :=
    Set.range (SwarmV5.swarmS1Choice Qv k).u \ ((D k).φ '' cdx24P2ConvexQuarterGuard)
  have hZext (k : Qv.Q.S.κ) : IsClosed (Z_ext k) :=
    ((Set.finite_range (SwarmV5.swarmS1Choice Qv k).u).subset Set.sdiff_subset).isClosed
  have hPart (k : Qv.Q.S.κ) :=
    cdx24P2_exists_convex_guard_puncture_caps_in_open (D k) (hDsmall k)
      (sph k).x_hit.1 (hHit0 k) (A k ∩ (Z_ext k)ᶜ) ((hA k).inter (hZext k).isOpen_compl)
      (fun u hu => ⟨hDA k hu,fun h => h.2 hu⟩) (SwarmV5.swarmS1Choice Qv k).u
  choose d δPar hd _hd32 hSc hScv hSb hU hGc hDU hUG hGsmall hHit hGA hδPar using hPart
  let U (k : Qv.Q.S.κ) : Set (Euc 2) :=
    (D k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard
  have hUsmall (k : Qv.Q.S.κ) : U k ⊆ Metric.ball (0 : Euc 2) (7/16) :=
    (hUG k).trans (hGsmall k)
  have hUhit (k : Qv.Q.S.κ) : (sph k).x_hit.1 ∉ U k := fun h => hHit k (hUG k h)
  have hGcol (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) G := by
    refine ((disjoint_iUnion_right.mpr fun l =>
      (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  have hP (k : Qv.Q.S.κ) := cdx24P2_exists_narrow_exact_thinning Qv hLift hEx.toFull k (U k)
    (hU k) (fun x hx => hDU k ((hContact k x).1 hx))
  have hF (k : Qv.Q.S.κ) :=
    cdx24P2_exists_thinning_separating_fibre_contacts Qv k hGcl hScl hGS (hGcol k)
  have hVcap (k : Qv.Q.S.κ) := cdx24P2_exists_compact_guard_normalCap
    (Qv.Q.S.whitney k) ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard)
    (hGc k) (hGsmall k) ((boxSpec k).V ∩ Sᶜ) ((boxSpec k).hV.inter hScl.isOpen_compl)
    (by rintro _ ⟨u,hu,rfl⟩; exact (hGA k hu).1)
  choose ρV hρV hVguard using hVcap
  let Zfor (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (boxSpec m.1).B_out
  have hZfor (k : Qv.Q.S.κ) : IsClosed (Zfor k) :=
    ((hEx.toFull.cornerChart_lf.comp_injective Subtype.val_injective).subset
      fun m => (boxSpec m.1).hOutImg).isClosed_iUnion fun m => (boxSpec m.1).B_out_isClosed
  have hZforW (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Zfor k) :=
    disjoint_iUnion_right.mpr fun m => (hBoxW m.1 k m.2.symm).symm
  have hZforC (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Zfor k) :=
    disjoint_iUnion_right.mpr fun m => (hBoxC m.1 k).symm
  have hGFor (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    (A := Set.univ) isClosed_univ (hZfor k)
    ((hZforW k).mono_left (Set.image_subset_range _ _)) (hZforC k)
  choose aG ρG haG hρG hAvoidG using hGFor
  have hB (k : Qv.Q.S.κ) := cdx24P2_preSphere_selected_base_bounds hEx.toFull sph k
  choose aP ρP haP hρP hAvoid using hP
  choose aF ρF haF hρF hFibre using hF
  choose aB ρB haB hρB hBase using hB
  let a_extra k := max (max (aL k) (aG k)) (max (7/16) (a_req k))
  let ρ_extra k := min (min (ρL k) (ρG k)) (min (ρV k) (ρ_req k))
  obtain ⟨S1,hClear,hHalf,hTorSph,_hForRet,_hLocSph,ha',hρ',hδcap,_hZforD⟩ :=
    cdx24P2_exists_monotone_stage1_withBand η_fill Qv hLift hEx oc sph ε hε
      Z hZ hZw hZc Zfor hZfor hZforW hZforC
      (fun k => max (max (max (aP k) (aF k)) (aB k)) (a_extra k))
      (fun k => max_lt (max_lt (max_lt (haP k) (haF k)) (haB k))
        (max_lt (max_lt (haL k) (haG k)) (max_lt (by norm_num) (ha_req k))))
      (fun k => min (min (min (ρP k) (ρF k)) (ρB k)) (ρ_extra k))
      (fun k => lt_min (lt_min (lt_min (hρP k) (hρF k)) (hρB k))
        (lt_min (lt_min (hρL k) (hρG k)) (lt_min (hρV k) (hρ_req k))))
      (fun k j => min (δ_local_cap k j) (min (δPar k j) (δL k j)))
      (fun k j => lt_min (hδ_local k j) (lt_min (hδPar k j).1 (hδL k j).1))
  have haEx k : a_extra k ≤ S1.B.a k := (le_max_right _ _).trans (ha' k)
  have hρEx k : (S1.ρ k).1 ≤ ρ_extra k := (hρ' k).trans (min_le_right _ _)
  have ha k : max (max (aP k) (aF k)) (aB k) ≤ S1.B.a k := (le_max_left _ _).trans (ha' k)
  have hρ k : (S1.ρ k).1 ≤ min (min (ρP k) (ρF k)) (ρB k) := (hρ' k).trans (min_le_left _ _)
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 :=
    (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  have hBases (k : Qv.Q.S.κ) := hBase k (S1.B.a k) (S1.ρ k).1
    ((le_max_right _ _).trans (ha k)) (S1.B.a_room k).2 (S1.ρ k).2.1
    ((hρ k).trans (min_le_right _ _)) (hρ1 k)
  have hBall (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (m : Qv.Q.S.κ) :
      Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hm
    exact (hBases k).1 p ⟨j,hp.trans ((S1.δ k).2 j).2⟩ (Set.mem_iUnion.mpr ⟨m,hm⟩)
  have hFor (k m : Qv.Q.S.κ) (hmk : m ≠ k) :
      Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ))
        (Set.range (sph m).sphere.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩ hm
    exact (hBases k).2 p m hmk hm
  let roundSphere (m : Qv.Q.S.κ) :=
    (sph m).toRound1SphereOne S1 (fun k j => hTorSph m k j)
      (fun k hmk => (hFor k m hmk).symm.mono_right (by
        rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
        exact ⟨_,⟨p,Set.mem_univ _,rfl⟩,rfl⟩))
      (fun k j _ => (hBall k j m).symm)
  have hProj : Cdx24P2NarrowProjection S1 U := by
    intro k p hp
    by_contra hnot
    exact Set.disjoint_left.mp
      (hAvoid k (S1.B.a k) (S1.ρ k).1
        ((le_max_left _ _).trans ((le_max_left _ _).trans (ha k)))
        (S1.B.a_room k).2 (S1.ρ k).2.1
        ((hρ k).trans ((min_le_left _ _).trans (min_le_left _ _))) (hρ1 k))
      ⟨_,⟨p,hnot,rfl⟩,rfl⟩ (Or.inl hp)
  have hExact (k : Qv.Q.S.κ) (p : StandardHandle)
      (hp : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈
        ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) : (p.1 : Euc 2) ∈ U k := by
    by_contra hnot
    exact Set.disjoint_left.mp
      (hAvoid k (S1.B.a k) (S1.ρ k).1
        ((le_max_left _ _).trans ((le_max_left _ _).trans (ha k)))
        (S1.B.a_room k).2 (S1.ρ k).2.1
        ((hρ k).trans ((min_le_left _ _).trans (min_le_left _ _))) (hρ1 k))
      ⟨_,⟨p,hnot,rfl⟩,rfl⟩ (Or.inr hp)
  have hClass (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) ⊆
          (D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard ∨
        Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j))
          ((D k).φ '' Metric.cthickening (d k) cdx24P2ConvexQuarterGuard) := by
    have hδle : (S1.δ k).1 j ≤ δPar k j := (hδcap k j).trans ((min_le_right _ _).trans (min_le_left _ _))
    rcases (hδPar k j).2 with hI | hE
    · exact Or.inl ((Metric.closedBall_subset_closedBall hδle).trans (hI.trans (hUG k)))
    · exact Or.inr (hE.mono_left (Metric.closedBall_subset_closedBall hδle))
  have hRooms (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      s24cPunctureClosedBall S1 k j ⊆ O ⟨k,j⟩ := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact hAv k (S1.B.a k) (S1.ρ k).1
      ((le_max_left _ _).trans ((le_max_left _ _).trans (haEx k))) (S1.B.a_room k).2
      (S1.ρ k).2.1 ((hρEx k).trans ((min_le_left _ _).trans (min_le_left _ _))) j p
      (hp.trans ((hδcap k j).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hGuardFor (k m : Qv.Q.S.κ) (hmk : m ≠ k) :
      Disjoint ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' Set.univ)) (boxSpec m).B_out := by
    exact (hAvoidG k (S1.B.a k) (S1.ρ k).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (haEx k)))
      (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρEx k).trans ((min_le_left _ _).trans (min_le_right _ _))) (hρ1 k)).mono
      (by rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩; exact ⟨handleToEuc4 p,⟨p,Set.mem_univ _,rfl⟩,rfl⟩)
      (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} => (boxSpec m.1).B_out) ⟨m,hmk⟩)
  refine ⟨boxSpec,D,d,U,hd,fun _ => rfl,hU,hUsmall,hUhit,
    hDU,hContact,hGc,hGsmall,hHit,S1,hClear,hHalf,hProj,hExact,?_,hBall,hFor,(fun k j => (hδcap k j).trans (min_le_left _ _)),
    (fun k => (le_max_right _ _).trans ((le_max_right _ _).trans (haEx k))),
    (fun k => (hρEx k).trans ((min_le_right _ _).trans (min_le_right _ _))),
    hClass,?_,hRadClass S1 (fun k j _ => hRooms k j), hGuardFor,?_,roundSphere,fun m => ⟨rfl,rfl⟩,?_⟩
  · intro k p q he hp
    exact hFibre k (S1.B.a k) (S1.ρ k).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ha k)))
      (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ k).trans ((min_le_left _ _).trans (min_le_right _ _))) (hρ1 k) p q he hp
  · intro k u hu huP huG
    obtain ⟨γ,hγ0,hγ1,hγ⟩ := cdx24P2_path_avoiding_partitioned_guard
      (D k) (hDsmall k) (hSc k) (hScv k) (hSb k)
      (S1.C k).u (S1.δ k).1 ((S1.C k).size_pos (S1.δ k))
      ((S1.C k).size_in (S1.δ k)) ((S1.C k).size_gap (S1.δ k)) (hClass k)
      hu (mem_ball_zero_iff.mp (sph k).x_hit_open) huP
      (fun j => ((S1.δ k).2 j).2.trans_lt ((sph k).x_hit_radMax j)) huG (hHit k)
    refine ⟨γ,hγ0,hγ1,fun t => ⟨(hγ t).1,(hγ t).2.1,(hγ t).2.2,?_⟩⟩
    intro v h
    let p : StandardHandle := (⟨γ t,mem_closedBall_zero_iff.mpr (hγ t).1.le⟩,v)
    rcases h with h|h
    · exact (hγ t).2.2 (hUG k (hProj k p h))
    · exact (hγ t).2.2 (hUG k (hExact k p h))
  · intro k u hu v hv
    have h := hVguard k (S1.B.a k) (S1.ρ k).1
      ((le_max_left _ _).trans ((le_max_right _ _).trans (haEx k)))
      (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρEx k).trans ((min_le_right _ _).trans (min_le_left _ _))) u hu v hv
    exact ⟨(boxSpec k).hCover h.1,h.2⟩

  · refine ⟨fun k => {
      D_body := D k
      hDsmall := hDsmall k
      S_w := Metric.cthickening (d k) cdx24P2ConvexQuarterGuard
      hSw_cpt := hSc k
      hSw_conv := hScv k
      hSw_sub := hSb k
      hPunc_part := hClass k
      hPar_disj := ?_
      hBex_miss_sph := ?_
      hBase_avoid := ?_
      hx_notS := hHit k }⟩
    · intro j hp
      have hnot : (S1.C k).u j ∉ (D k).φ '' cdx24P2ConvexQuarterGuard := fun hm => by
        let x : ClosedD2 := ⟨(S1.C k).u j,mem_closedBall_zero_iff.mpr (by
          linarith [(S1.C k).half j,(S1.C k).radiusMax_pos j])⟩
        have hmem := (hContact k x).2 hm
        rcases Set.mem_iUnion.mp hmem with ⟨m,z,hz,hEq⟩
        by_cases hm' : m = k
        · subst m
          exact hHalf.parTorus_not_mem_carrier k j hp (s24cParTorusShell_sub_carrier Qv hLift k ⟨z,hz.1,hEq⟩)
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k hm')
            (s24cParTorusShell_sub_carrier Qv hLift m ⟨z,hz.1,hEq⟩) ⟨x,rfl⟩
      rcases hClass k j with hc|hc
      · exfalso
        have hg := hc (Metric.mem_closedBall_self ((S1.C k).size_pos (S1.δ k) j).le)
        exact (hGA k hg).2 ⟨⟨j,rfl⟩,hnot⟩
      · exact hc
    · rw [Set.disjoint_left]
      rintro _ ⟨_,⟨⟨u,v⟩,⟨⟨_,hu⟩,hv⟩,rfl⟩,rfl⟩ hs
      have h := hVguard k (S1.B.a k) (S1.ρ k).1
        ((le_max_left _ _).trans ((le_max_right _ _).trans (haEx k))) (S1.B.a_room k).2
        (S1.ρ k).2.1 ((hρEx k).trans ((min_le_right _ _).trans (min_le_left _ _)))
        u hu v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))
      exact h.2 (Set.mem_iUnion.mpr ⟨k,hs⟩)
    · intro u hu hr hnot v
      refine cdx24P2_retainedFibre_clear_narrowStatic oc S1 hClear.1.1 hCar hCr k hu (fun j => (hr j).le) v ?_
      intro hh
      let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
      exact hnot (hUG k (hh.elim (fun h => hProj k p h) (fun h => hExact k p h)))

end
#print axioms cdx24P2_exists_monotone_guardPaths_handoff
end Poincare4DModern.Core
