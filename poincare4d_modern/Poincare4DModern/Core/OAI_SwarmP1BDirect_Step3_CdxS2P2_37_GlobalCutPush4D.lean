import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_30_PristineRoomGlobalization4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_51_LocalPushSlide4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 2500000 in
/-- Apply the actual single-handle push-down and slide engine in all
locally finite pairwise disjoint rooms, choosing each geometric guard disk
from the actual finite current cap family. The initial fitting conditions
are enough: the pristine-room driver supplies their preservation up
to (but not after) the processing of each room. -/
theorem cdxS2P2_global_cut_push
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {A : Type} (b : A → FramedDiskBoundary M OG.obstacleWExt)
    (I : ∀ a, SmoothCap4D (b a))
    (hIinj : ∀ a, Injective (I a).disc.framing)
    (hIpw : Pairwise fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing))
    (hIlf : LocallyFinite fun a => range (I a).disc.framing)
    (hID : ∀ a h, Disjoint (range (I a).disc.framing) (range (P1.D_pos3 h).disc.core)) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let T (h : H) := (P1.dec₁ h.1).h₂ h.2.1 h.2.2.1
    let S (h : H) := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
    let Φ (h : H) := (P1.T6₁ h.1).Φ
    ∀ (Uin R : H → Set M) (O Z : Set M),
      (∀ h, IsOpen (Uin h)) → (∀ h, IsOpen (R h)) →
      (∀ h, Uin h ⊆ R h) →
      (∀ h, Φ h '' (T h).support ⊆ Uin h) →
      Pairwise (fun h j => Disjoint (R h) (R j)) →
      LocallyFinite R → (∀ h, IsCompact (closure (R h))) →
      (∀ a h u, (I a).disc.core u ∈ Uin h → ∀ v : ClosedD2, (I a).disc.framing (u,v) ∈ R h) →
      IsOpen O → (∀ a, range (b a).map ⊆ O) →
      O ⊆ Z → OG.obstacleWExt ⊆ Z →
      Disjoint O (⋃ k, (P1.T6₁ k).baseCarrier) →
      IsClosed Z →
      (∀ h, range (P1.D_pos3 h).disc.core ⊆ Z) →
      (∀ h, Disjoint Z (cdxUltra3A_richActive P1 h)) →
      (∀ h, Z ∩ cdxUltra3A_richRootReg P1 h ⊆
        {(P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩}) →
      ∃ J : ∀ a, SmoothCap4D (b a),
        (∀ a, Injective (J a).disc.framing) ∧
        Pairwise (fun a c => Disjoint (range (J a).disc.framing) (range (J c).disc.framing)) ∧
        (∀ a x, x ∈ Z → x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing) ∧
        (∀ h a, Disjoint (range (J a).disc.core) (Φ h '' p1bStep2_towerAboveRoot (T h))) ∧
        (∀ h a, {u : ClosedD2 | (J a).disc.core u ∈ Φ h '' (S h).image}.Finite) ∧
        (∀ h a (x : ClosedD2), (J a).disc.core x ∈ Φ h '' (S h).image →
          ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u,0)) = (J a).disc.core x) ∧
        (∀ h a (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
          IsManifoldTransverseAt 4 (discCoreMap4D (J a).disc) (discCoreMap4D (P1.F_patch h)) x.1 u) ∧
        (∀ h a p, (I a).disc.framing p ∈ R h ↔ (J a).disc.framing p ∈ R h) ∧
        (∀ a p, (∀ h, (I a).disc.framing p ∉ R h) → (J a).disc.framing p = (I a).disc.framing p) := by
  classical
  intro H T S Φ Uin R O Z hUo hRo hUsub hTR hRpw hRlf hRc hFit hOo hBO hOZ hKZ hObase hZcl hDZ hAct hReg
  have hSsub (h : H) : (S h).image ⊆ (T h).support := m2_04d1a_r3_sub_h2 P1 h
  have hSR (h : H) : Φ h '' (S h).image ⊆ R h := (image_mono (hSsub h)).trans ((hTR h).trans (hUsub h))
  have hAbR (h : H) : Φ h '' p1bStep2_towerAboveRoot (T h) ⊆ R h := by
    apply Subset.trans (image_mono ?_) ((hTR h).trans (hUsub h))
    change p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆ ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1,p1bStep2_towerAboveRoot_support_eq]
    exact subset_union_right
  have hPlaneSrc (h : H) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ (S h).sites.remainingPlane (closedDisk 2)) :
      (S h).sites.planeInclusion z ∈ (S h).sites.surface :=
    ((S h).sites.planeInclusion_mem_surface_iff
      (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
  have hFR (h : H) (u : ClosedD2) : (P1.F_patch h).core u ∈ R h := by
    rw [(P1.hz_props h u).2]
    exact hSR h ⟨_,⟨_,hPlaneSrc h _ (P1.hz_props h u).1,rfl⟩,rfl⟩
  have hFR_s (h : H) (u : ClosedD2) : (P1.F_patch h).core u ∈ Φ h '' (T h).support := by
    rw [(P1.hz_props h u).2]
    exact ⟨_,hSsub h ⟨_,hPlaneSrc h _ (P1.hz_props h u).1,rfl⟩,rfl⟩
  have hBT (a : A) (h : H) : Disjoint (range (b a).map) (Φ h '' (T h).support) :=
    hObase.mono (hBO a) ((cdxUltra3A_rich_h2_img_sub_base P1 h).trans
      (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1))
  have hHct : Countable H := countable_of_locallyFinite_nonempty hRlf fun h =>
    ⟨_,hFR h ⟨0,mem_closedBall_self zero_le_one⟩⟩
  let : Countable H := hHct
  let B (a : A) (C : SmoothCap4D (b a)) : Prop :=
    Injective C.disc.framing ∧ ∀ x ∈ Z, x ∈ range C.disc.framing → x ∈ range (I a).disc.framing
  let Done (h : H) (a : A) (C : SmoothCap4D (b a)) : Prop :=
    Disjoint (range C.disc.core) (Φ h '' p1bStep2_towerAboveRoot (T h)) ∧
    {u : ClosedD2 | C.disc.core u ∈ Φ h '' (S h).image}.Finite ∧
    (∀ x : ClosedD2, C.disc.core x ∈ Φ h '' (S h).image →
      ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u,0)) = C.disc.core x) ∧
    (∀ (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D (P1.F_patch h)) x.1 u)
  let ev (a : A) (C : SmoothCap4D (b a)) := ⇑C.disc.framing
  have hEmpty (h : H) (a : A) (C : SmoothCap4D (b a))
      (hd : Disjoint (range (ev a C)) (R h)) : Done h a C := by
    refine ⟨hd.mono C.disc.range_core_subset (hAbR h),?_,?_,?_⟩
    · exact Set.finite_empty.subset (fun u hu => (disjoint_left.mp hd
          (C.disc.range_core_subset (mem_range_self u)) (hSR h hu)).elim)
    · intro x hx; exact (disjoint_left.mp hd (C.disc.range_core_subset (mem_range_self x)) (hSR h hx)).elim
    · intro x u hu he
      rw [discCoreMap4D_eq_core C.disc x,discCoreMap4D_eq_core _ ⟨u,ball_subset_closedBall hu⟩] at he
      exact (disjoint_left.mp hd (C.disc.range_core_subset (mem_range_self x)) (he ▸ hFR h ⟨u,ball_subset_closedBall hu⟩)).elim
  have hSame (h : H) (a : A) (C C' : SmoothCap4D (b a))
      (hm : ∀ p, ev a C p ∈ R h ↔ ev a C' p ∈ R h)
      (he : ∀ p, ev a C p ∈ R h → ev a C' p = ev a C p)
      (hd : Done h a C) : Done h a C' := by
    have hCoreEq (x : ClosedD2) (hx : C'.disc.core x ∈ R h) : C'.disc.core x = C.disc.core x := by
      exact he (x,⟨0,mem_closedBall_self zero_le_one⟩) ((hm _).mpr hx)
    have hSM (x : ClosedD2) : C.disc.core x ∈ Φ h '' (S h).image ↔ C'.disc.core x ∈ Φ h '' (S h).image := by
      constructor
      · intro hx
        have heq : C'.disc.core x = C.disc.core x := he (x,⟨0,mem_closedBall_self zero_le_one⟩) (hSR h hx)
        rwa [heq]
      · intro hx; exact (hCoreEq x (hSR h hx)) ▸ hx
    refine ⟨?_,?_,?_,?_⟩
    · rw [disjoint_left]
      rintro y ⟨x,rfl⟩ hy
      exact disjoint_left.mp hd.1 ⟨x,(hCoreEq x (hAbR h hy)).symm⟩ hy
    · exact hd.2.1.subset fun x hx => (hSM x).mpr hx
    · intro x hx
      obtain ⟨u,hu,hEq⟩ := hd.2.2.1 x ((hSM x).mpr hx)
      exact ⟨u,hu,hEq.trans (hCoreEq x (hSR h hx)).symm⟩
    · intro x u hu hEq
      have heCore : C'.disc.core x = (P1.F_patch h).core ⟨u,ball_subset_closedBall hu⟩ := by
        change discCoreMap4D C'.disc x.1 = discCoreMap4D (P1.F_patch h) (⟨u,ball_subset_closedBall hu⟩ : ClosedD2).1 at hEq
        exact (discCoreMap4D_eq_core C'.disc x).symm.trans (hEq.trans (discCoreMap4D_eq_core (P1.F_patch h) ⟨u,ball_subset_closedBall hu⟩))
      have hxR : C'.disc.core x ∈ R h := heCore ▸ hFR h ⟨u,ball_subset_closedBall hu⟩
      have hxIn : (x : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]
        by_contra hn
        have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hn)
        have hxB : C'.disc.core x ∈ range (b a).map := ⟨⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hx1⟩,
          (C'.disc.agrees_boundary _).symm⟩
        exact disjoint_left.mp (hBT a h) hxB (heCore ▸ hFR_s h ⟨u,ball_subset_closedBall hu⟩)
      have hN : discCoreMap4D C'.disc =ᶠ[𝓝 x.1] discCoreMap4D C.disc := by
        have hN1 := isOpen_ball.mem_nhds hxIn
        have hN2 := ((hRo h).preimage ((C'.disc.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous)).mem_nhds
          (show discCoreMap4D C'.disc x.1 ∈ R h by rwa [discCoreMap4D_eq_core])
        filter_upwards [hN1,hN2] with w hw hwR
        let v : ClosedD2 := ⟨w,ball_subset_closedBall hw⟩
        change discCoreMap4D C'.disc v.1 = discCoreMap4D C.disc v.1
        rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
        change discCoreMap4D C'.disc v.1 ∈ R h at hwR
        exact hCoreEq v (by rwa [discCoreMap4D_eq_core] at hwR)
      exact isManifoldTransverseAt_congr_eventuallyEq hN.symm EventuallyEq.rfl (hd.2.2.2 x u hu) hEq
  have hLocal (h : H) (L : Finset A) (C : ∀ a : {a // a ∈ L}, SmoothCap4D (b a.1))
      (hC : ∀ a, B a.1 (C a))
      (hMem : ∀ a j p, ev a.1 (I a.1) p ∈ R j ↔ ev a.1 (C a) p ∈ R j)
      (hPr : ∀ a p, ev a.1 (I a.1) p ∈ R h → ev a.1 (C a) p = ev a.1 (I a.1) p)
      (hPw : Pairwise fun i j => Disjoint (range (ev i.1 (C i))) (range (ev j.1 (C j)))) :
      ∃ J : ∀ a : {a // a ∈ L}, SmoothCap4D (b a.1),
        (∀ a, B a.1 (J a)) ∧
        Pairwise (fun a c => Disjoint (range (ev a.1 (J a))) (range (ev c.1 (J c)))) ∧
        (∀ a, Done h a.1 (J a)) ∧
        (∀ a p, ev a.1 (C a) p ∉ R h → ev a.1 (J a) p = ev a.1 (C a) p) ∧
        (∀ a p, ev a.1 (C a) p ∈ R h → ev a.1 (J a) p ∈ R h) := by
    let e := Fintype.equivFin {a // a ∈ L}
    let bF (i : Fin (Fintype.card {a // a ∈ L})) := b (e.symm i).1
    let CF (i : Fin (Fintype.card {a // a ∈ L})) : SmoothCap4D (bF i) := C (e.symm i)
    have hCFfit (i : Fin (Fintype.card {a // a ∈ L})) (u : ClosedD2) (hu : (CF i).disc.core u ∈ Uin h) (v : ClosedD2) :
        (CF i).disc.framing (u,v) ∈ R h := by
      let a := e.symm i
      have hh := (hMem a h (u,⟨0,mem_closedBall_self zero_le_one⟩)).mpr (hUsub h hu)
      have he := hPr a (u,⟨0,mem_closedBall_self zero_le_one⟩) hh
      change (CF i).disc.core u = (I a.1).disc.core u at he
      exact (hMem a h (u,v)).mp (hFit a.1 h u (he ▸ hu) v)
    have hCFD (i : Fin (Fintype.card {a // a ∈ L})) : Disjoint (range (CF i).disc.framing) (range (P1.D_pos3 h).disc.core) := by
      rw [disjoint_left]
      intro x hx hd
      let a := e.symm i
      exact disjoint_left.mp (hID a.1 h) ((hC a).2 x (hDZ h hd) hx) hd
    obtain ⟨JF,hJi,hJp,hJo,hJn,hJz,hJa,hJg,hJh,hJt⟩ :=
      cdxUltra3A_singleHandle_localPushSlide P1 h CF
        (fun i => (hC (e.symm i)).1) (fun i j hn => hPw (e.symm.injective.ne hn)) hCFD
        (hUo h) (hRo h) (hUsub h) (hTR h) hCFfit
        hOo (fun i => hBO (e.symm i).1) hOZ hKZ hObase hZcl (hAct h) (hReg h)
    have hBack (a : {a // a ∈ L}) : bF (e a) = b a.1 := by simp [bF]
    let J (a : {a // a ∈ L}) : SmoothCap4D (b a.1) := hBack a ▸ JF (e a)
    have hMap (a : {a // a ∈ L}) : (J a).disc.framing = (JF (e a)).disc.framing := by
      have hh : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (he : b₁ = b₂) (C : SmoothCap4D b₁),
        (he ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by rintro _ _ rfl _; rfl
      exact hh _ _ (hBack a) _
    have hCoreMap (a : {a // a ∈ L}) : discCoreMap4D (J a).disc = discCoreMap4D (JF (e a)).disc := by
      have hh : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (he : b₁ = b₂) (C : SmoothCap4D b₁),
        discCoreMap4D (he ▸ C : SmoothCap4D b₂).disc = discCoreMap4D C.disc := by rintro _ _ rfl _; rfl
      exact hh _ _ (hBack a) _
    have hFMap (a : {a // a ∈ L}) : (CF (e a)).disc.framing = (C a).disc.framing := by
      change (C (e.symm (e a))).disc.framing = (C a).disc.framing
      exact congrArg (fun a : {a // a ∈ L} => (C a).disc.framing) (e.symm_apply_apply a)
    refine ⟨J,?_,?_,?_,?_,?_⟩
    · intro a
      refine ⟨by rw [hMap]; exact hJi _,?_⟩
      intro x hZ hx
      rw [hMap] at hx
      have hh := hJz (e a) x hZ hx
      rw [hFMap] at hh
      exact (hC a).2 x hZ hh
    · intro a c hn
      change Disjoint (range (J a).disc.framing) (range (J c).disc.framing)
      rw [hMap,hMap]
      exact hJp (e.injective.ne hn)
    · intro a
      have hcr (x : ClosedD2) : (J a).disc.core x = (JF (e a)).disc.core x :=
        (discCoreMap4D_eq_core _ x).symm.trans ((congrFun (hCoreMap a) x.1).trans (discCoreMap4D_eq_core _ x))
      refine ⟨?_,?_,?_,?_⟩
      · rw [show range (J a).disc.core = range (JF (e a)).disc.core from congrArg range (funext hcr)]
        exact hJa _
      · simpa only [hcr] using (hJg (e a)).1
      · intro x hx
        rw [hcr] at hx ⊢
        exact hJh _ x hx
      · intro x u hu; rw [hCoreMap]; exact hJt _ x u hu
    · intro a p hp
      change (J a).disc.framing p = (C a).disc.framing p
      rw [hMap,← hFMap]; apply hJo; rwa [hFMap]
    · intro a p hp
      change (J a).disc.framing p ∈ R h
      rw [hMap]; apply hJn; rwa [hFMap]
  obtain ⟨J,hJ,hPw,hD,hMem,hOut⟩ := cdxS2P2_pristine_room_local_to_global
    (fun a => SmoothCap4D (b a)) ev R hRpw hRlf hRc I (fun a => isCompact_range (I a).disc.framing.continuous)
    hIlf hIpw B (fun a => ⟨hIinj a,fun _ _ hx => hx⟩) Done hEmpty hSame hLocal
  exact ⟨J,fun a => (hJ a).1,hPw,fun a => (hJ a).2,fun h a => (hD h a).1,
    fun h a => (hD h a).2.1,fun h a => (hD h a).2.2.1,fun h a => (hD h a).2.2.2,hMem,hOut⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_global_cut_push
