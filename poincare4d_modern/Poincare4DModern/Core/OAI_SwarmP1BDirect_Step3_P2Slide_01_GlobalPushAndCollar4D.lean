import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_30_PristineRoomGlobalization4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_51_LocalPushSlide4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04B2A_RichCapAndPatchPrep4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Rich Push-Slide Bridge 1 (`P2Slide_01`)
(`OAI_SwarmP1BDirect_Step3_P2Slide_01_GlobalPushAndCollar4D`)

Provides the three clean orthogonal building blocks gluing the compiled
`CdxS2P2_30`, `CdxUltra3A_51`, and `Close3A_04B2A` engines directly to the
original rich patches `P1.F_patch`:
1. **`p2Slide_subDisc_zero_range_mono`**: monotonicity of `b.subDisc (α := 0) η`
   boundary ranges in `η`.
2. **`p2Slide_global_pushSlide_on_cut_family`**: globalizes
   `CdxUltra3A_51.cdxUltra3A_singleHandle_localPushSlide` across all locally
   finite pairwise-disjoint precompact handle rooms via
   `CdxS2P2_30.cdxS2P2_pristine_room_local_to_global`.
3. **`p2Slide_final_rich_collar_shrink_origPatch`**: final normal shrink after
   radial inner-cap gluing, clearing the closed outer annulus from every
   `range (P1.F_patch h).core`, clearing the open outer annulus from all
   base carriers via `Close3A_04B2A.close3A_rich_cap7_openCollar_clear`, and
   enforcing `η' ≤ scaleBound`.

Zero banned tokens, zero custom axioms.
-/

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
open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

section SubDiscMono

variable {M : Type} [MetricSpace M]

/-- Zero-shift `subDisc` boundary range is monotone in the normal scale `η`. -/
theorem p2Slide_subDisc_zero_range_mono
    {K : Set M} (b : FramedDiskBoundary M K)
    {η₁ η₂ : ℝ} (hη10 : 0 < η₁) (hη132 : η₁ ≤ 1 / 32)
    (hη20 : 0 < η₂) (hη232 : η₂ ≤ 1 / 32) (hle : η₁ ≤ η₂) :
    range (b.subDisc (α := 0) (by norm_num) hη10 hη132).map ⊆
      range (b.subDisc (α := 0) (by norm_num) hη20 hη232).map := by
  rintro _ ⟨p, rfl⟩
  let r : ℝ := η₁ / η₂
  have hr0 : 0 ≤ r := div_nonneg hη10.le hη20.le
  have hr1 : r ≤ 1 := (div_le_one hη20).mpr hle
  let q : attachingRegion :=
    ⟨(p.1.1, ⟨r • p.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr0]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hr0).trans
        (by rw [mul_one]; exact hr1))⟩), p.2⟩
  refine ⟨q, ?_⟩
  have hmul : η₂ * r = η₁ := by dsimp [r]; field_simp [hη20.ne']
  change b.map (subDiscAttachingCoord (α := 0) (by norm_num) hη20 hη232 q) =
    b.map (subDiscAttachingCoord (α := 0) (by norm_num) hη10 hη132 p)
  congr 1
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  ext i
  fin_cases i <;>
    simp [subDiscAttachingCoord, q, Real.sin_zero, ← mul_assoc, hmul]

end SubDiscMono

section GlobalPushAndCollar

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 2200000 in
/-- Globalize `CdxUltra3A_51.cdxUltra3A_singleHandle_localPushSlide` across all
locally finite pairwise-disjoint precompact handle rooms using
`CdxS2P2_30.cdxS2P2_pristine_room_local_to_global`. Every hit on every Stage-3
surface `r₃` is pushed and slid directly onto `P1.F_patch h` transversely. -/
theorem p2Slide_global_pushSlide_on_cut_family
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {A : Type} (b : A → FramedDiskBoundary M OG.obstacleWExt)
    (I : ∀ a, SmoothCap4D (b a))
    (hIinj : ∀ a, Injective (I a).disc.framing)
    (hIpw : Pairwise fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing))
    (hIlf : LocallyFinite fun a => range (I a).disc.framing) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let T (h : H) := (P1.dec₁ h.1).h₂ h.2.1 h.2.2.1
    let S (h : H) := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
    let Φ (h : H) := (P1.T6₁ h.1).Φ
    ∀ (Uin R : H → Set M) (O_bdy Z : Set M),
      (∀ h, IsOpen (Uin h)) →
      (∀ h, IsOpen (R h)) →
      (∀ h, Uin h ⊆ R h) →
      (∀ h, Φ h '' (T h).support ⊆ Uin h) →
      Pairwise (fun h j => Disjoint (R h) (R j)) →
      LocallyFinite R →
      (∀ h, IsCompact (closure (R h))) →
      (∀ a h u, (I a).disc.core u ∈ Uin h → ∀ v : ClosedD2, (I a).disc.framing (u, v) ∈ R h) →
      (∀ a h, Disjoint (range (I a).disc.framing) (range (P1.D_pos3 h).disc.core)) →
      IsOpen O_bdy →
      (∀ a, range (b a).map ⊆ O_bdy) →
      O_bdy ⊆ Z →
      OG.obstacleWExt ⊆ Z →
      (∀ h, range (P1.D_pos3 h).disc.core ⊆ Z) →
      Disjoint O_bdy (⋃ k, (P1.T6₁ k).baseCarrier) →
      IsClosed Z →
      (∀ h, Disjoint Z (cdxUltra3A_richActive P1 h)) →
      (∀ h, Z ∩ cdxUltra3A_richRootReg P1 h ⊆
        {(P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩}) →
      ∃ J : ∀ a, SmoothCap4D (b a),
        (∀ a, Injective (J a).disc.framing) ∧
        Pairwise (fun a c => Disjoint (range (J a).disc.framing) (range (J c).disc.framing)) ∧
        (∀ a x, x ∈ Z → x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing) ∧
        (∀ h a, Disjoint (range (J a).disc.core) (Φ h '' p1bStep2_towerAboveRoot (T h))) ∧
        (∀ h a, {u : ClosedD2 | (J a).disc.core u ∈ Φ h '' (S h).image}.Finite) ∧
        (∀ h a (x : ClosedD2), (J a).disc.core x ∈ Φ h '' (S h).image →
          ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = (J a).disc.core x) ∧
        (∀ h a (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
          IsManifoldTransverseAt 4 (discCoreMap4D (J a).disc)
            (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
        (∀ h a p, (I a).disc.framing p ∈ R h ↔ (J a).disc.framing p ∈ R h) ∧
        (∀ a p, (∀ h, (I a).disc.framing p ∉ R h) → (J a).disc.framing p = (I a).disc.framing p) := by
  classical
  intro H T S Φ Uin R O_bdy Z hUo hRo hUsub hTR hRpw hRlf hRc hFit hID3
    hOo hBO hOZ hKZ hD3Z hObase hZcl hZact hZreg
  have hSsub (h : H) : (S h).image ⊆ (T h).support := m2_04d1a_r3_sub_h2 P1 h
  have hSR (h : H) : Φ h '' (S h).image ⊆ R h :=
    (image_mono (hSsub h)).trans ((hTR h).trans (hUsub h))
  have hAbR (h : H) : Φ h '' p1bStep2_towerAboveRoot (T h) ⊆ R h := by
    apply Subset.trans (image_mono ?_) ((hTR h).trans (hUsub h))
    change p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq]
    exact subset_union_right
  have hPlaneSrc (h : H) (z : ℂ)
      (hz : z ∈ ball (0 : ℂ) 1 ∩ (S h).sites.remainingPlane (closedDisk 2)) :
      (S h).sites.planeInclusion z ∈ (S h).sites.surface :=
    ((S h).sites.planeInclusion_mem_surface_iff
      (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
  have hFR (h : H) (u : ClosedD2) : (P1.F_patch h).core u ∈ R h := by
    rw [(P1.hz_props h u).2]
    exact hSR h ⟨_, ⟨_, hPlaneSrc h _ (P1.hz_props h u).1, rfl⟩, rfl⟩
  have hFR_base (h : H) (u : ClosedD2) :
      (P1.F_patch h).core u ∈ ⋃ k, (P1.T6₁ k).baseCarrier := by
    rw [(P1.hz_props h u).2]
    refine mem_iUnion.mpr ⟨h.1, ?_⟩
    exact cdxUltra3A_rich_h2_img_sub_base P1 h
      ⟨_, hSsub h ⟨_, hPlaneSrc h _ (P1.hz_props h u).1, rfl⟩, rfl⟩
  have hHct : Countable H := countable_of_locallyFinite_nonempty hRlf fun h =>
    ⟨_, hFR h ⟨0, mem_closedBall_self zero_le_one⟩⟩
  let : Countable H := hHct
  let B (a : A) (C : SmoothCap4D (b a)) : Prop :=
    Injective C.disc.framing ∧
      ∀ x ∈ Z, x ∈ range C.disc.framing → x ∈ range (I a).disc.framing
  let Done (h : H) (_a : A) (C : SmoothCap4D (b _a)) : Prop :=
    Disjoint (range C.disc.core) (Φ h '' p1bStep2_towerAboveRoot (T h)) ∧
    {u : ClosedD2 | C.disc.core u ∈ Φ h '' (S h).image}.Finite ∧
    (∀ x : ClosedD2, C.disc.core x ∈ Φ h '' (S h).image →
      ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = C.disc.core x) ∧
    (∀ (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc)
        (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
  let ev (a : A) (C : SmoothCap4D (b a)) := ⇑C.disc.framing
  have hEmpty (h : H) (a : A) (C : SmoothCap4D (b a))
      (hd : Disjoint (range (ev a C)) (R h)) : Done h a C := by
    refine ⟨hd.mono C.disc.range_core_subset (hAbR h), ?_, ?_, ?_⟩
    · exact Set.finite_empty.subset fun u hu =>
        (disjoint_left.mp hd (C.disc.range_core_subset (mem_range_self u)) (hSR h hu)).elim
    · intro x hx
      exact (disjoint_left.mp hd (C.disc.range_core_subset (mem_range_self x)) (hSR h hx)).elim
    · intro x u hu he
      have hEq : C.disc.core x = (P1.F_patch h).core ⟨u, ball_subset_closedBall hu⟩ :=
        (discCoreMap4D_eq_core C.disc x).symm.trans
          (he.trans (discCoreMap4D_eq_core (P1.F_patch h) ⟨u, ball_subset_closedBall hu⟩))
      exact (disjoint_left.mp hd (C.disc.range_core_subset (mem_range_self x))
        (hEq ▸ hFR h ⟨u, ball_subset_closedBall hu⟩)).elim
  have hSame (h : H) (a : A) (C C' : SmoothCap4D (b a))
      (hm : ∀ p, ev a C p ∈ R h ↔ ev a C' p ∈ R h)
      (he : ∀ p, ev a C p ∈ R h → ev a C' p = ev a C p)
      (hd : Done h a C) : Done h a C' := by
    have hCoreEq (x : ClosedD2) (hx : C'.disc.core x ∈ R h) : C'.disc.core x = C.disc.core x :=
      he (x, ⟨0, mem_closedBall_self zero_le_one⟩) ((hm _).mpr hx)
    have hSM (x : ClosedD2) :
        C.disc.core x ∈ Φ h '' (S h).image ↔ C'.disc.core x ∈ Φ h '' (S h).image := by
      constructor
      · intro hx
        have heq : C'.disc.core x = C.disc.core x :=
          he (x, ⟨0, mem_closedBall_self zero_le_one⟩) (hSR h hx)
        rwa [heq]
      · intro hx; exact (hCoreEq x (hSR h hx)) ▸ hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      rintro y ⟨x, rfl⟩ hy
      exact disjoint_left.mp hd.1 ⟨x, (hCoreEq x (hAbR h hy)).symm⟩ hy
    · exact hd.2.1.subset fun x hx => (hSM x).mpr hx
    · intro x hx
      obtain ⟨u, hu, hEq⟩ := hd.2.2.1 x ((hSM x).mpr hx)
      exact ⟨u, hu, hEq.trans (hCoreEq x (hSR h hx)).symm⟩
    · intro x u hu hEq
      have heCore : C'.disc.core x = (P1.F_patch h).core ⟨u, ball_subset_closedBall hu⟩ :=
        (discCoreMap4D_eq_core C'.disc x).symm.trans
          (hEq.trans (discCoreMap4D_eq_core (P1.F_patch h) ⟨u, ball_subset_closedBall hu⟩))
      have hxR : C'.disc.core x ∈ R h := heCore ▸ hFR h ⟨u, ball_subset_closedBall hu⟩
      have hxIn : (x : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]
        by_contra hn
        have hx1 : ‖(x : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hn)
        have hxB : C'.disc.core x ∈ range (b a).map :=
          ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩,
            (C'.disc.agrees_boundary _).symm⟩
        exact disjoint_left.mp hObase (hBO a hxB) (heCore ▸ hFR_base h ⟨u, ball_subset_closedBall hu⟩)
      have hN : discCoreMap4D C'.disc =ᶠ[𝓝 x.1] discCoreMap4D C.disc := by
        have hN1 := isOpen_ball.mem_nhds hxIn
        have hN2 := ((hRo h).preimage ((C'.disc.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous)).mem_nhds
          (show discCoreMap4D C'.disc x.1 ∈ R h by rwa [discCoreMap4D_eq_core])
        filter_upwards [hN1, hN2] with w hw hwR
        let v : ClosedD2 := ⟨w, ball_subset_closedBall hw⟩
        change discCoreMap4D C'.disc v.1 = discCoreMap4D C.disc v.1
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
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
    have hCFfit (i : Fin (Fintype.card {a // a ∈ L})) (u : ClosedD2)
        (hu : (CF i).disc.core u ∈ Uin h) (v : ClosedD2) :
        (CF i).disc.framing (u, v) ∈ R h := by
      let a := e.symm i
      have hh := (hMem a h (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mpr (hUsub h hu)
      have he := hPr a (u, ⟨0, mem_closedBall_self zero_le_one⟩) hh
      change (CF i).disc.core u = (I a.1).disc.core u at he
      exact (hMem a h (u, v)).mp (hFit a.1 h u (he ▸ hu) v)
    have hCFD3 (i : Fin (Fintype.card {a // a ∈ L})) :
        Disjoint (range (CF i).disc.framing) (range (P1.D_pos3 h).disc.core) :=
      disjoint_left.mpr fun x hx hD =>
        disjoint_left.mp (hID3 (e.symm i).1 h) ((hC (e.symm i)).2 x (hD3Z h hD) hx) hD
    obtain ⟨JF, hJi, hJp, hJo, hJn, hJz, hJa, hJg, hJh, hJt⟩ :=
      cdxUltra3A_singleHandle_localPushSlide P1 h CF
        (fun i => (hC (e.symm i)).1)
        (fun _ _ hn => hPw (e.symm.injective.ne hn))
        hCFD3 (hUo h) (hRo h) (hUsub h) (hTR h) hCFfit
        hOo (fun i => hBO (e.symm i).1) hOZ hKZ hObase hZcl (hZact h) (hZreg h)
    have hBack (a : {a // a ∈ L}) : bF (e a) = b a.1 := by simp [bF]
    let J (a : {a // a ∈ L}) : SmoothCap4D (b a.1) := hBack a ▸ JF (e a)
    have hMap (a : {a // a ∈ L}) : (J a).disc.framing = (JF (e a)).disc.framing := by
      have hh : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (he : b₁ = b₂)
          (C : SmoothCap4D b₁), (he ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by
        rintro _ _ rfl _; rfl
      exact hh _ _ (hBack a) _
    have hCoreMap (a : {a // a ∈ L}) : discCoreMap4D (J a).disc = discCoreMap4D (JF (e a)).disc := by
      have hh : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (he : b₁ = b₂)
          (C : SmoothCap4D b₁), discCoreMap4D (he ▸ C : SmoothCap4D b₂).disc = discCoreMap4D C.disc := by
        rintro _ _ rfl _; rfl
      exact hh _ _ (hBack a) _
    have hFMap (a : {a // a ∈ L}) : (CF (e a)).disc.framing = (C a).disc.framing := by
      change (C (e.symm (e a))).disc.framing = (C a).disc.framing
      exact congrArg (fun a : {a // a ∈ L} => (C a).disc.framing) (e.symm_apply_apply a)
    refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨by rw [hMap]; exact hJi _, ?_⟩
      intro x hxZ hx
      rw [hMap] at hx
      have hh := hJz (e a) x hxZ hx
      rw [hFMap] at hh
      exact (hC a).2 x hxZ hh
    · intro a c hn
      change Disjoint (range (J a).disc.framing) (range (J c).disc.framing)
      rw [hMap, hMap]
      exact hJp (e.injective.ne hn)
    · intro a
      have hcr (x : ClosedD2) : (J a).disc.core x = (JF (e a)).disc.core x :=
        (discCoreMap4D_eq_core _ x).symm.trans
          ((congrFun (hCoreMap a) x.1).trans (discCoreMap4D_eq_core _ x))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show range (J a).disc.core = range (JF (e a)).disc.core from congrArg range (funext hcr)]
        exact hJa _
      · simpa only [hcr] using (hJg (e a)).1
      · intro x hx
        rw [hcr] at hx ⊢
        exact hJh _ x hx
      · intro x u hu; rw [hCoreMap]; exact hJt _ x u hu
    · intro a p hp
      change (J a).disc.framing p = (C a).disc.framing p
      rw [hMap, ← hFMap]; apply hJo; rwa [hFMap]
    · intro a p hp
      change (J a).disc.framing p ∈ R h
      rw [hMap]; apply hJn; rwa [hFMap]
  obtain ⟨J, hJ, hPw, hD, hMem, hOut⟩ := cdxS2P2_pristine_room_local_to_global
    (fun a => SmoothCap4D (b a)) ev R hRpw hRlf hRc I
    (fun a => isCompact_range (I a).disc.framing.continuous)
    hIlf hIpw B (fun a => ⟨hIinj a, fun _ _ hx => hx⟩) Done hEmpty hSame hLocal
  exact ⟨J, fun a => (hJ a).1, hPw, fun a => (hJ a).2, fun h a => (hD h a).1,
    fun h a => (hD h a).2.1, fun h a => (hD h a).2.2.1, fun h a => (hD h a).2.2.2, hMem, hOut⟩

set_option maxHeartbeats 1400000 in
/-- Final normal shrink after radial inner-cap gluing for the original rich
patches `P1.F_patch`. Clears the closed outer annulus from every
`range (P1.F_patch h).core`, clears the open outer annulus from all base
carriers, preserves inner strict-patch clearance and all core hits, and bounds
`η' ≤ scaleBound` so the boundary sub-disc sits inside the supplied `scaleBound`
sub-disc. -/
theorem p2Slide_final_rich_collar_shrink_origPatch
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let B := ⋃ k, (P1.T6₁ k).baseCarrier
    ∀ (a_rad : H → ℝ) (a : A) (b : FramedDiskBoundary M OG.obstacleWExt) (G : SmoothCap4D b)
      (η rs scaleBound : ℝ) (hsc0 : 0 < scaleBound) (hsc32 : scaleBound ≤ 1 / 32),
      0 < η → η ≤ 1 / 32 → 1 / 2 ≤ rs → rs < 1 →
      Injective G.disc.framing →
      (∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ → G.disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η • p.2.1))) →
      (∀ h : H, Disjoint (G.disc.core '' {u : ClosedD2 | rs ≤ ‖u.1‖}) (range (P1.F_patch h).core)) →
      ((G.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ rs}) ∩ B ⊆
        ⋃ h : H, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < a_rad h}) →
      ∃ (η' : ℝ) (hη'0 : 0 < η') (hη'32 : η' ≤ 1 / 32)
        (G' : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32)),
        η' ≤ η ∧
        η' ≤ scaleBound ∧
        range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32).map ⊆
          range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hsc0 hsc32).map ∧
        Injective G'.disc.framing ∧
        range G'.disc.framing ⊆ range G.disc.framing ∧
        (∀ u : ClosedD2, G'.disc.core u = G.disc.core u) ∧
        discCoreMap4D G'.disc = discCoreMap4D G.disc ∧
        (∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ → G'.disc.framing p =
          (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η' • p.2.1))) ∧
        (∀ h : H, Disjoint (G'.disc.framing '' {p : StandardHandle | rs ≤ ‖(p.1 : Euc2)‖})
          (range (P1.F_patch h).core)) ∧
        ((G'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ B ⊆
          ⋃ h : H, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < a_rad h}) := by
  classical
  intro H A B a_rad a b G η rs scaleBound hsc0 hsc32 hη0 hη32 hrs0 hrs1 hInj hAnn hSep hInner
  let C := (P1.cap7_pos a.1 a.2).disc
  let Z := ⋃ h : H, range (P1.F_patch h).core
  have hWlf := cdxS2P2_rich_handle_rooms_lf P1
  have hZcl : IsClosed Z :=
    (hWlf.subset fun h => ((P1.F_patch h).range_core_subset.trans (P1.hF_sub_OF h)).trans
      (P1.hOF_sub_W h)).isClosed_iUnion
      (fun h => (isCompact_range (P1.F_patch h).core.continuous).isClosed)
  have hSepZ : Disjoint (G.disc.core '' {u : ClosedD2 | rs ≤ ‖u.1‖}) Z :=
    disjoint_iUnion_right.mpr hSep
  let A₀ := euc2ProdToEuc4 '' ((({u : Euc2 | u ∈ ClosedD2 ∧ rs ≤ ‖u‖}) : Set Euc2) ×ˢ {(0 : Euc2)})
  have hAc : IsCompact A₀ :=
    (((isCompact_closedBall (0 : Euc2) 1).inter_right (isClosed_le continuous_const continuous_norm)).prod
      isCompact_singleton).image continuous_euc2ProdToEuc4
  have hAV : A₀ ⊆ G.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, hn⟩, hv⟩, rfl⟩ hZ
    have hv0 : v = 0 := hv
    subst v
    exact disjoint_left.mp hSepZ ⟨⟨u, hu⟩, hn, (discCoreMap4D_eq_core G.disc ⟨u, hu⟩).symm⟩ hZ
  obtain ⟨δ, hδ0, hδ⟩ := hAc.exists_thickening_subset_open
    (hZcl.isOpen_compl.preimage G.disc.contMDiff_extMap.continuous) hAV
  obtain ⟨μ, hμ0, hμ32, hμ⟩ := close3A_rich_cap7_openCollar_clear P1 hCol a.1 a.2
  let ρ := min 1 (min (δ / 2) (min (μ / η) (scaleBound / η)))
  have hρ0 : 0 < ρ :=
    lt_min zero_lt_one (lt_min (half_pos hδ0) (lt_min (div_pos hμ0 hη0) (div_pos hsc0 hη0)))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρδ : ρ < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ0)
  let η' := η * ρ
  have hη'0 : 0 < η' := mul_pos hη0 hρ0
  have hη'η : η' ≤ η := by
    dsimp [η']; exact (mul_le_mul_of_nonneg_left hρ1 hη0.le).trans_eq (mul_one _)
  have hη'μ : η' ≤ μ := by
    dsimp [η']; rw [mul_comm]
    exact (le_div_iff₀ hη0).mp (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hη'sc : η' ≤ scaleBound := by
    dsimp [η']; rw [mul_comm]
    exact (le_div_iff₀ hη0).mp (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hη'32 : η' ≤ 1 / 32 := hη'η.trans hη32
  obtain ⟨b', G', hExt, hFr, hCore, hSub⟩ := sub1BC05A_shrink_normal_smoothCap G hρ0 hρ1
  let sc (p : StandardHandle) : StandardHandle := (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans
      (by rw [mul_one]; exact hρ1))⟩)
  have hsc (p : StandardHandle) : G'.disc.framing p = G.disc.framing (sc p) := by
    rw [hFr, ← G.disc.extMap_eq]; rfl
  have hG'inj : Injective G'.disc.framing := by
    intro p q he
    rw [hsc, hsc] at he
    have hh := hInj he
    have hp : (sc p).1 = (sc q).1 := congrArg Prod.fst hh
    exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 hρ0.ne'
      (congrArg (fun z : StandardHandle => z.2.1) hh)))
  have hAnn' (p : StandardHandle) (hp : rs ≤ ‖(p.1 : Euc2)‖) : G'.disc.framing p =
      C.disc.extMap (euc2ProdToEuc4 (p.1.1, η' • p.2.1)) := by
    rw [hsc, hAnn (sc p) hp]
    change C.disc.extMap (euc2ProdToEuc4 (p.1.1, η • (ρ • p.2.1))) = _
    rw [smul_smul]
  let b₀ := (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32
  have hEq : b' = b₀ := by
    have hm : ∀ p : attachingRegion, b'.map p = b₀.map p := by
      intro p
      rw [← G'.disc.agrees_boundary p,
        hAnn' p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hrs1.le)]
      change _ = ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32).map p
      rw [← (C.subCap (α := 0) (by norm_num) hη'0 hη'32).disc.agrees_boundary p,
        fplus06c1_subCap_zero_framing C hη'0 hη'32]
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, b₁.map = b₂.map → b₁ = b₂ := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ he; cases he; rfl
    exact hh _ _ (funext hm)
  let G₀ : SmoothCap4D b₀ := hEq ▸ G'
  have hG₀fr : G₀.disc.framing = G'.disc.framing := by
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ he : b₁ = b₂, ∀ C : SmoothCap4D b₁,
        (he ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by rintro _ _ rfl _; rfl
    exact hh _ _ hEq G'
  have hG₀map : discCoreMap4D G₀.disc = discCoreMap4D G'.disc := by
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ he : b₁ = b₂, ∀ C : SmoothCap4D b₁,
        discCoreMap4D (he ▸ C : SmoothCap4D b₂).disc = discCoreMap4D C.disc := by
      rintro _ _ rfl _; rfl
    exact hh _ _ hEq G'
  have hCore₀ (u : ClosedD2) : G₀.disc.core u = G.disc.core u :=
    (discCoreMap4D_eq_core _ u).symm.trans
      ((congrFun hG₀map u.1).trans ((discCoreMap4D_eq_core _ u).trans (hCore u)))
  refine ⟨η', hη'0, hη'32, G₀, hη'η, hη'sc,
    p2Slide_subDisc_zero_range_mono (P1.cap7_pos a.1 a.2).b hη'0 hη'32 hsc0 hsc32 hη'sc,
    by rwa [hG₀fr], by rwa [hG₀fr], hCore₀, ?_, fun p hp => by rw [hG₀fr]; exact hAnn' p hp, ?_, ?_⟩
  · rw [hG₀map]
    funext u
    unfold discCoreMap4D
    rw [hExt]; simp
  · intro h
    rw [hG₀fr, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hF
    have hZmem : G'.disc.framing p ∈ Z := mem_iUnion.mpr ⟨h, hF⟩
    rw [hFr] at hZmem
    apply hδ _ hZmem
    refine mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨⟨p.1.2, hp⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hn
    exact (hn.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le)).trans_lt hρδ
  · intro x ⟨⟨p, hp, hx⟩, hB⟩
    by_cases hr : ‖(p.1 : Euc2)‖ ≤ rs
    · exact hInner ⟨⟨sc p, hr,
        (hsc p).symm.trans ((congrArg (fun f => f p) hG₀fr).symm.trans hx)⟩, hB⟩
    · have hAnn₀ := hAnn' p (le_of_lt (not_le.mp hr))
      rw [hG₀fr, hAnn₀] at hx
      let q : StandardHandle := (p.1, ⟨(η' / μ) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη'0.le hμ0.le)]
        have hle : η' / μ ≤ 1 := (div_le_iff₀ hμ0).mpr (by simpa using hη'μ)
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2)
          (div_nonneg hη'0.le hμ0.le)).trans (by rw [mul_one]; exact hle))⟩)
      have hq : (C.subCap (α := 0) (by norm_num) hμ0 hμ32).disc.framing q = x := by
        rw [fplus06c1_subCap_zero_framing C hμ0 hμ32]
        change C.disc.extMap (euc2ProdToEuc4 (p.1.1, μ • ((η' / μ) • p.2.1))) = x
        have hmul : μ * (η' / μ) = η' := by field_simp [hμ0.ne']
        rw [smul_smul, hmul]
        exact hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hB
      exact (disjoint_left.mp (hμ k) ⟨q, hp, hq⟩ hk).elim

end GlobalPushAndCollar
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p2Slide_subDisc_zero_range_mono
#print axioms Poincare4DModern.Core.p2Slide_global_pushSlide_on_cut_family
#print axioms Poincare4DModern.Core.p2Slide_final_rich_collar_shrink_origPatch
