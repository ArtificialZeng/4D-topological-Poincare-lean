import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_71_HPStaticProtection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_31_GlobalRichLocalPush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_29_RichLocalityBudget4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real
open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
variable (HP : M2RichHandlePrep P1 S_clean)

theorem cdxUltra3A_HPpatch_sub_h2 (h : CdxUltra3ARichHdl P1) :
    range (HP.F_patch' h).core ⊆
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support := by
  apply Subset.trans _ (cdxUltra3A_richRootReg_sub_h2 P1 h)
  rintro _ ⟨u,rfl⟩
  rw [(HP.hz'_props h u).2]
  have hz := (HP.hz'_props h u).1
  exact ⟨_,⟨_,(((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_regularInterior
    (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr (mem_ball_zero_iff.mp hz.1),rfl⟩,rfl⟩

set_option maxHeartbeats 2200000 in
/-- Global HP push on the cut inner family. The protected obstacle and
clearance of regular root charts are automatic. Additional closed
buffers may be protected, provided they miss active and regular root
loci. The resulting cap-core intersections all lie in strict interiors
of the prepared patches, and there are only finitely many incidences
per patch, even for infinitely many original caps. -/
theorem cdxUltra3A_HP_global_push
    (hCol : P1BStep3CollarAndLShrunk C1)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier →
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (b : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt)
    (I : ∀ a, SmoothCap4D (b a))
    (hInj : ∀ a, Injective (I a).disc.framing)
    (hPw : Pairwise fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing))
    (hMix : ∀ a x, x ∈ range (I a).disc.framing → P1BStep3MixedChain r ε 3 3 x
      ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hIClear : ∀ a, Disjoint (range (I a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP))
    (hIS : ∀ a k i, Disjoint (range (I a).disc.framing) (S_clean k i).closedCarrier)
    (U R : CdxUltra3ARichHdl P1 → Set M) (O Z_add : Set M)
    (hUo : ∀ h, IsOpen (U h)) (hRo : ∀ h, IsOpen (R h))
    (hUR : ∀ h, U h ⊆ R h)
    (hTU : ∀ h, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U h)
    (hRpw : Pairwise fun h j => Disjoint (R h) (R j))
    (hRlf : LocallyFinite R) (hRc : ∀ h, IsCompact (closure (R h)))
    (hRH5 : ∀ h, R h ⊆ H5.U h.1)
    (hFit : ∀ a h u, (I a).disc.core u ∈ U h → ∀ v : ClosedD2, (I a).disc.framing (u,v) ∈ R h)
    (hOo : IsOpen O) (hBO : ∀ a, range (b a).map ⊆ O)
    (hOZ : O ⊆ Z_add) (hOB : Disjoint O (⋃ k, (P1.T6₁ k).baseCarrier))
    (hZcl : IsClosed Z_add)
    (hZA : ∀ h, Disjoint Z_add (cdxUltra3A_richActive P1 h))
    (hZR : ∀ h, Disjoint Z_add (cdxUltra3A_richRootReg P1 h)) :
    ∃ J : ∀ a, SmoothCap4D (b a),
      (∀ a, Injective (J a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (J a).disc.framing) (range (J c).disc.framing)) ∧
      (∀ a x, x ∈ Z_add → x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing) ∧
      (∀ a, Disjoint (range (J a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP)) ∧
      (∀ a k i, Disjoint (range (J a).disc.framing) (S_clean k i).closedCarrier) ∧
      (∀ a, range (J a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h, (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) ∧
      (∀ a h x, (J a).disc.core x ∈ range (HP.F_patch' h).core →
        ∃ u ∈ OpenD2, discCoreMap4D (HP.F_patch' h) u = (J a).disc.core x) ∧
      (∀ a h (x : ClosedD2) u, u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (J a).disc) (discCoreMap4D (HP.F_patch' h)) x.1 u) ∧
      (∀ h, {p : CdxUltra3APlusTerm P1 × ClosedD2 | (J p.1).disc.core p.2 ∈ range (HP.F_patch' h).core}.Finite) ∧
      (∀ h a p, (I a).disc.framing p ∈ R h ↔ (J a).disc.framing p ∈ R h) ∧
      (∀ a p, (∀ h, (I a).disc.framing p ∉ R h) → (J a).disc.framing p = (I a).disc.framing p) ∧
      (∀ a x, x ∈ range (J a).disc.framing → P1BStep3MixedChain r ε 3 4 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let A := CdxUltra3APlusTerm P1
  let H := CdxUltra3ARichHdl P1
  let T (h : H) := (P1.dec₁ h.1).h₂ h.2.1 h.2.2.1
  let S (h : H) := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  let Φ (h : H) := (P1.T6₁ h.1).Φ
  let Z := cdxUltra3A_HPstaticProtect P1 S_clean HP ∪ Z_add
  have hI_lf : LocallyFinite (fun a : A => range (I a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 3) (by omega) (by omega) _ (fun k a => hMix ⟨k,a⟩)
  obtain ⟨hStaticCl,hStaticA,hStaticR⟩ :=
    cdxUltra3A_HPstaticProtect_props P1 S_clean HP hCol hSfor hSmix
  have hZcl' : IsClosed Z := hStaticCl.union hZcl
  have hZreg (h : H) : Z ∩ cdxUltra3A_richRootReg P1 h ⊆ cdxUltra3A_HPguard P1 HP h := by
    rintro x ⟨hx | hx,hreg⟩
    · exact hStaticR h ⟨hx,hreg⟩
    · exact (disjoint_left.mp (hZR h) hx hreg).elim
  have hBgZ (h : H) : cdxUltra3A_HPguard P1 HP h ⊆ Z := by
    intro x hx
    exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨h,Or.inr hx⟩)))
  have hBgI (a : A) (h : H) :
      Disjoint (range (I a).disc.framing) (cdxUltra3A_HPguard P1 HP h) :=
    (hIClear a).mono_right (fun _ hx => Or.inr (mem_iUnion.mpr ⟨h,Or.inr hx⟩))
  have hTbase (h : H) : Φ h '' (T h).support ⊆ ⋃ k, (P1.T6₁ k).baseCarrier :=
    (cdxUltra3A_rich_h2_img_sub_base P1 h).trans (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1)
  obtain ⟨J,hJi,hJpw,hJZ,hJA,hJfin,hJhit,hJtr,hJmem,hJout⟩ :=
    cdxS2P2_global_rich_local_push P1 S_clean HP b I hInj hPw hI_lf OG.isClosed_obstacleWExt
      U R (fun _ => Z) O Z hUo hRo hUR hTU hRpw hRlf hRc hFit hBgI
      hOo hBO (fun _ => hOZ.trans subset_union_right)
      (fun _ _ hx => Or.inl (Or.inl (Or.inl hx))) hBgZ (fun _ => subset_rfl)
      (fun h => by rw [hZcl'.closure_eq]; exact (hStaticA h).union_left (hZA h))
      (fun h => by rw [hZcl'.closure_eq]; exact (cdxUltra3A_HPstatic_regular_clear P1 S_clean HP h (hZreg h)).1)
      (fun h p hp => by rw [hZcl'.closure_eq]; exact (cdxUltra3A_HPstatic_regular_clear P1 S_clean HP h (hZreg h)).2 p hp)
      (fun a h => hOB.mono (hBO a) (hTbase h))
  have hJcp (a : A) : Disjoint (range (J a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP) :=
    disjoint_left.mpr fun x hx hZ => disjoint_left.mp (hIClear a)
      (hJZ a x (Or.inl (Or.inr hZ)) hx) hZ
  have hJmix (a : A) : ∀ x ∈ range (J a).disc.framing, P1BStep3MixedChain r ε 3 4 x
      ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    apply cdxUltra3A_rich_push_budget P1 a.1 (hMix a)
    rintro _ ⟨p,rfl⟩
    by_cases hh : ∃ h, (I a).disc.framing p ∈ R h
    · obtain ⟨h,hp⟩ := hh
      exact Or.inr (mem_iUnion₂.mpr ⟨h.1,⟨_,mem_range_self p,hRH5 h hp⟩,
        hRH5 h ((hJmem h a p).mp hp)⟩)
    · exact Or.inl ⟨p,(hJout a p (fun h hp => hh ⟨h,hp⟩)).symm⟩
  have hJlf : LocallyFinite (fun a : A => range (J a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega) _ (fun k a => hJmix ⟨k,a⟩)
  obtain ⟨_,_,_,hCover⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  refine ⟨J,hJi,hJpw,fun a x hx => hJZ a x (Or.inr hx),hJcp,
    fun a k i => disjoint_left.mpr fun x hx hs => disjoint_left.mp (hIS a k i)
      (hJZ a x (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,i⟩,hs⟩)))) hx) hs,
    ?_,?_,fun a h => hJtr h a,?_,hJmem,hJout,hJmix⟩
  · intro a
    rintro _ ⟨⟨x,rfl⟩,hB⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hB
    rcases hCover k hk with hRest | hPlus
    · exact (disjoint_left.mp (hJcp a) ((J a).disc.range_core_subset (mem_range_self x)) (Or.inl (Or.inl hRest))).elim
    · obtain ⟨h,z,hz,he⟩ := mem_iUnion.mp hPlus
      have hz' : z ∈ (S h).image ∪ p1bStep2_towerAboveRoot (T h) := by
        change z ∈ (T h).support at hz
        rw [show T h = Tower.attach ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1) ((P1.dec₁ h.1).h₃ h.2.1 h.2.2.1) from (P1.dec₁ h.1).eq₃ _ _,
          p1bStep2_towerAboveRoot_support_eq] at hz
        rw [show T h = Tower.attach ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1) ((P1.dec₁ h.1).h₃ h.2.1 h.2.2.1) from (P1.dec₁ h.1).eq₃ _ _]
        exact hz
      rcases hz' with hr | ha
      · obtain ⟨u,hu,hEq⟩ := hJhit h a x ⟨_,hr,he⟩
        exact mem_iUnion.mpr ⟨h,⟨⟨u,ball_subset_closedBall hu⟩,hu,(discCoreMap4D_eq_core _ ⟨u,ball_subset_closedBall hu⟩).symm.trans hEq⟩⟩
      · exact (disjoint_left.mp (hJA h a) (mem_range_self x) ⟨_,ha,he⟩).elim
  · intro a h x hx
    have hFR : range (HP.F_patch' h).core ⊆ Φ h '' (S h).image := by
      rintro _ ⟨u,rfl⟩
      rw [(HP.hz'_props h u).2]
      have hz := (HP.hz'_props h u).1
      exact ⟨_,⟨_,((S h).sites.planeInclusion_mem_surface_iff
        (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le),rfl⟩,rfl⟩
    exact hJhit h a x (hFR hx)
  · intro h
    let Q := {a : A | (range (J a).disc.framing ∩ range (HP.F_patch' h).core).Nonempty}
    have hQ : Q.Finite := by
      apply (hJlf.finite_nonempty_inter_compact (isCompact_range (HP.F_patch' h).core.continuous)).subset
      exact fun _ hx => hx
    have hF (a : A) : {u : ClosedD2 | (J a).disc.core u ∈ range (HP.F_patch' h).core}.Finite := by
      apply (hJfin h a).subset
      rintro x ⟨u,he⟩
      change (J a).disc.core x ∈ Φ h '' (S h).image
      rw [← he,(HP.hz'_props h u).2]
      have hz := (HP.hz'_props h u).1
      exact ⟨_,⟨_,((S h).sites.planeInclusion_mem_surface_iff
        (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le),rfl⟩,rfl⟩
    apply (hQ.biUnion fun a _ => (hF a).image (fun u => (a,u))).subset
    rintro ⟨a,u⟩ hu
    exact mem_iUnion₂.mpr ⟨a,⟨_,(J a).disc.range_core_subset (mem_range_self u),hu⟩,u,hu,rfl⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_HPpatch_sub_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_HP_global_push
