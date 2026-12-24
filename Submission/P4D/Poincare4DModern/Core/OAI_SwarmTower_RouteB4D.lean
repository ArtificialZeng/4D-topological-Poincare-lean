import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4Graft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_StandardBodyTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_KinkyOutlet4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualExterior4D
import Submission.P4D.Poincare4DModern.Core.OAIControlledMeridianFills4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Route (b) consumer of manifold-side second-layer outlet disks.
The input retains the actual root collar and separated model and manifold
rooms. The output is the exact inward chart and fixed-collar type used by
the frozen assembly interface, not an abstract tower in an unrelated chart. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

/-- The inward open set can moreover exclude a specified closed ambient
obstacle, if the interior of the tower is clear and the incoming inward
collar is clear near the attaching circle. No exterior collar chart of
that obstacle is needed. -/
theorem swarm_inward_neighborhood_avoiding
    {M : Type} [TopologicalSpace M]
    (T : Tower) (ha : T.Admissible)
    {W : Set complexTwoSpace} (hW : IsOpen W) (hS : T.support ⊆ W)
    (Φ : complexTwoSpace → M) (hΦ : ContinuousOn Φ W)
    (B : Set M) (hB : IsClosed B)
    (hClear : Disjoint (Φ '' T.interiorSupport) B)
    (hNear : ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T.attachingBoundary.chart p) ∉ B) :
    ∃ U : Set complexTwoSpace, IsOpen U ∧ U ⊆ W ∧
      T.interiorSupport ⊆ U ∧ InwardBoundary T.attachingBoundary U ∧
      Disjoint (Φ '' U) B := by
  obtain ⟨H, h, c, p⟩ := T.attachingBoundary.diffeoOn.extends_to_open isCompact_attachingCircle
  let R : Set complexTwoSpace := {z | 1 ≤ ‖z.1‖}
  obtain ⟨J, u, l, w⟩ := mem_nhdsSet_iff_exists.mp
    (mem_nhdsSet_iff_forall.mpr ha.boundaryModel)
  obtain ⟨N, x, y, z, k⟩ := exists_open_between_and_isCompact_closure isCompact_attachingCircle
    (u.inter h) (subset_inter l c)
  let F := T.attachingBoundary.chart '' (closure N ∩ R)
  have hF : IsClosed F := ((k.inter_right (isClosed_le continuous_const continuous_fst.norm)).image_of_continuousOn
    (p.cont.mono (inter_subset_left.trans (z.trans inter_subset_right)))).isClosed
  let U := (W ∩ Φ ⁻¹' Bᶜ) \ F
  refine ⟨U, (hΦ.isOpen_inter_preimage hW hB.isOpen_compl).sdiff hF,
    sdiff_subset.trans inter_subset_left, ?_, ?_, ?_⟩
  · intro q g
    refine ⟨⟨hS g.1, fun hb => disjoint_left.mp hClear (mem_image_of_mem _ g) hb⟩, ?_⟩
    rintro ⟨r, ⟨i, e⟩, f⟩
    apply g.2
    have b := (w (z i).1).mp (show _ ∈ T.support from f.symm ▸ g.1)
    exact ⟨_, attachingCircle_iff.mpr ⟨antisymm (mem_closedUnitDisk_iff.mp (T.boundaryDomain_sub b.1)) e, b.2⟩, f⟩
  · intro g i
    have b : T.attachingBoundary.chart g ∈ W := hS (T.inlet_subset (mem_image_of_mem _ i))
    filter_upwards [x.eventually_mem (y i),
      (T.attachingBoundary.diffeoOn.smoothAt _ i).continuousAt.eventually (hW.eventually_mem b),
      hNear g i] with q g m' hn
    have f : T.attachingBoundary.chart q ∈ F ↔ q ∈ R :=
      ⟨fun ⟨_, ⟨k, l⟩, r⟩ => p.injOn (z k).2 (z (subset_closure g)).2 r ▸ l,
        fun j => ⟨_, ⟨subset_closure g, j⟩, rfl⟩⟩
    change (T.attachingBoundary.chart q ∈ W ∧ Φ (T.attachingBoundary.chart q) ∉ B) ∧
      T.attachingBoundary.chart q ∉ F ↔ ‖q.1‖ < 1
    rw [f]
    exact ⟨fun hq => lt_of_not_ge hq.2, fun hq => ⟨⟨m', hn hq⟩, not_le.mpr hq⟩⟩
  · exact disjoint_left.mpr (by rintro _ ⟨p,hp,rfl⟩ hb; exact hp.1.2 hb)

section LocalPreparation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The remaining local geometric preparation for Route (b). The Level-4
input consists of immersed framed disks, and not embedded tower stages.
The model and manifold interiors are separated from the old tower,
from the protected collar, and from each other. -/
structure SwarmRouteBLocalPreparation (orient : SmoothOrientation4D M)
    {K : Set M} (b : FramedDiskBoundary M K) (oldInner A : Set M) (Obs : Set M) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]
  W₀ : Set complexTwoSpace
  ψ : complexTwoSpace → M
  openW : IsOpen W₀
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀
  regular : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z)
  inj : InjOn ψ W₀
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W₀
  image_sub : ψ '' W₀ ⊆ A
  openA : IsOpen A
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  collar_sub : range collar.collarMap ⊆ A
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1/2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
    ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ ψ z = collar.collarMap p
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (ψ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  U_mod : tower.Terminal → Set complexTwoSpace
  V_t : tower.Terminal → Set M
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (tower.support ∪ L)
  model_pair : Pairwise (fun t s => Disjoint (U_mod t) (U_mod s))
  room_open : ∀ t, IsOpen (V_t t)
  room_avoid : ∀ t, Disjoint (V_t t) (ψ '' (tower.support ∪ L))
  room_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s))
  room_collar : ∀ t, Disjoint (V_t t) (collar.collarMap '' outerCollarClosedHalf)
  room_obstacle : ∀ t, Disjoint (V_t t) Obs
  F : ∀ t, SwarmLevel4OutletDisk orient Obs (tower.terminalBoundary t) ψ (D_o t) (U_mod t)
  disk_core : ∀ t, range (F t).disc.disc.core ⊆ A
  disk_interior : ∀ t u, ‖u‖ < 1 → (F t).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∈ V_t t
  δ : tower.Terminal → ℝ
  ε : tower.Terminal → ℝ
  δ_pos : ∀ t, 0 < δ t
  ε_pos : ∀ t, 0 < ε t

namespace SwarmRouteBLocalPreparation

omit [SecondCountableTopology M] in
/-- The inward part of the local attaching germ avoids the closed outer
half of the fixed collar. This is forced by the exact product formula,
not a further relative-nullhomotopy assumption. -/
theorem near_clear {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs)
    (Φ : complexTwoSpace → M) (he : EqOn Φ P.ψ P.L) :
    ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (P.tower.attachingBoundary.chart p) ∉
        P.collar.collarMap '' outerCollarClosedHalf := by
  intro z hz
  have hz' := attachingCircle_iff.mp hz
  have hrad : max (1/2 : ℝ) (2*P.t₀) < ‖z.1‖ := by
    rw [hz'.1]; exact max_lt (by norm_num) (by linarith [P.t₀_lt])
  have hn : ‖z.2‖ < P.R := by rw [hz'.2,norm_zero]; exact P.R_pos
  filter_upwards [(continuous_fst.norm.continuousAt.eventually (Ioi_mem_nhds hrad)),
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hn))] with p hp hpn
  intro hlt hb
  let u : Euc2 := (1/2 : ℝ) • oaiEuc2Iso.symm p.1
  let v : Euc2 := P.R⁻¹ • oaiEuc2Iso.symm p.2
  have hu : ‖u‖ = ‖p.1‖ / 2 := by
    simp [u, norm_smul]; ring
  have hv : ‖v‖ = ‖p.2‖ / P.R := by
    rw [show v = P.R⁻¹ • oaiEuc2Iso.symm p.2 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr P.R_pos), LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  let q : outerCollarAnnulus := ⟨(⟨u,mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨v,mem_closedBall_zero_iff.mpr (by rw [hv]; exact (div_le_one P.R_pos).mpr hpn.le)⟩), by
      change (1/4 : ℝ) ≤ ‖u‖
      rw [hu]; linarith [lt_of_le_of_lt (le_max_left (1/2:ℝ) (2*P.t₀)) hp]⟩
  have hlo : P.t₀ ≤ ‖(q.1.1 : Euc2)‖ := by
    change P.t₀ ≤ ‖u‖; rw [hu]
    linarith [lt_of_le_of_lt (le_max_right (1/2:ℝ) (2*P.t₀)) hp]
  have hhi : ‖(q.1.1 : Euc2)‖ < 1/2 := by change ‖u‖ < 1/2; rw [hu]; linarith
  have h1 : (2 : ℝ) • oaiEuc2Iso q.1.1.1 = p.1 := by
    change (2 : ℝ) • oaiEuc2Iso ((1/2:ℝ) • oaiEuc2Iso.symm p.1) = p.1
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
  have h2 : P.R • oaiEuc2Iso q.1.2.1 = p.2 := by
    change P.R • oaiEuc2Iso (P.R⁻¹ • oaiEuc2Iso.symm p.2) = p.2
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ P.R_pos.ne', one_smul]
  have h := P.product_eq q hlo hhi.le
  dsimp only at h
  rw [h1,h2] at h
  rw [he h.1,h.2] at hb
  obtain ⟨r,hr,hrq⟩ := hb
  have hqr : r = q := P.collar.isEmbedding.injective hrq
  exact hhi.not_ge (hqr ▸ hr)

/-- Local proof of the precise chart/fixed-collar consumer of Frontier #5.
Runs the manifold resolver separately on all actual second outlets, grafts
all stages, and excludes the closed outer half from the inward domain. -/
theorem exists_inward_fixedCollar {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs) :
    ∃ C : OAIInwardTowerChart M, C.V ⊆ A ∧ Nonempty (OAIWhitneyFixedCollar b A oldInner C) := by
  classical
  choose C hcount using fun t => swarm_level4_resolve_outlet (P.F t) P.openA (P.room_open t)
    (P.disk_core t) (P.disk_interior t) (P.δ_pos t) (P.ε_pos t)
  obtain ⟨T,W,Φ,φ,ha,hl,hatt,hSupp,hInt,hWo,hVo,hSub,hΩ,hφ,hΦ,hEq,hgerm,hChild⟩ :=
    exists_swarm_level4_graft_chart P.tower P.admissible P.levels P.openW P.ψ P.smooth P.regular P.inj
      P.L P.compactL P.base_sub A P.image_sub P.D_o P.U_mod P.V_t P.model_open P.model_avoid P.model_pair
      P.room_open P.room_avoid P.room_pair P.δ P.ε C
  let B := P.collar.collarMap '' outerCollarClosedHalf
  have hB : IsClosed B := (isCompact_outerCollarClosedHalf.image P.collar.isEmbedding.continuous).isClosed
  have hClear : Disjoint (Φ '' T.interiorSupport) B := by
    rw [hInt, image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨?_,fun t => ?_⟩
    · rw [image_congr (hEq.mono (P.tower.nostrict.trans subset_union_left))]
      exact P.base_clear
    · rw [image_congr ((hChild t).mono (C t).stage.nostrict)]
      exact (P.room_collar t).mono_left (C t).interior_room
  have hNear : ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T.attachingBoundary.chart p) ∉ B := by
    rw [hatt]
    exact P.near_clear Φ (hEq.mono subset_union_right)
  obtain ⟨U,hUo,hUW,hUI,hIn,hDisj⟩ := swarm_inward_neighborhood_avoiding T ha hWo
    (subset_union_left.trans hSub) Φ hΦ.continuousOn B hB hClear hNear
  let X : OAIInwardTowerChart M :=
    ⟨Φ '' W,W,U,φ,hVo,hWo,hUo,hUW,T,ha,hl,hIn,hUI,
      fun p hp => hSub (Or.inl (T.inlet_subset (mem_image_of_mem _ hp)))⟩
  have hLift (z : X.W) : X.lift z = Φ z.1 := (hφ z).symm
  refine ⟨X,hΩ,⟨?_⟩⟩
  refine { innerBoundary := P.innerBoundary
           collar := P.collar
           collar_sub := P.collar_sub
           clear := ?_
           R := P.R
           R_pos := P.R_pos
           t₀ := P.t₀
           t₀_lt := P.t₀_lt
           product_eq := ?_
           old_inner_far := P.old_inner_far }
  · apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ ⟨z,hz,he⟩
    have hb : P.collar.collarMap p ∈ B := ⟨p,show (1/2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from le_of_lt hp,rfl⟩
    apply disjoint_left.mp hDisj (mem_image_of_mem Φ hz) (by rw [← hLift z,he]; exact hb)
  · intro p hlo hhi
    obtain ⟨hL,he⟩ := P.product_eq p hlo hhi
    change ∃ h : T.attachingBoundary.chart _ ∈ W, _
    rw [hatt]
    refine ⟨hSub (Or.inr hL),?_⟩
    rw [hLift,hEq (Or.inr hL)]
    exact he.symm


/-- The compact data which must survive room shrinking: the old tower,
the guard for the product formula, the fixed collar, and the actual
second-layer disk cores. No chart image of the future fourth level is
assumed. -/
def carrier {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs) : Set M :=
  P.ψ '' (P.tower.support ∪ P.L) ∪ range P.collar.collarMap ∪
    ⋃ t, range (P.F t).disc.disc.core

omit [SecondCountableTopology M] in
theorem carrier_compact {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs) : IsCompact P.carrier := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace outerCollarAnnulus := by
    have hc : IsClosed {p : StandardHandle | (1/4 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    let : CompactSpace StandardHandle := inferInstanceAs (CompactSpace (ClosedD2 × ClosedD2))
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact (((P.tower.compact_support.union P.compactL).image_of_continuousOn
    (P.smooth.continuousOn.mono P.base_sub)).union
    (isCompact_range P.collar.isEmbedding.continuous)).union
      (isCompact_iUnion fun t => isCompact_range (P.F t).disc.disc.core.continuous)

omit [SecondCountableTopology M] in
theorem carrier_sub {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs) : P.carrier ⊆ A :=
  union_subset (union_subset ((image_mono P.base_sub).trans P.image_sub) P.collar_sub)
    (iUnion_subset P.disk_core)

/-- Restrict the old chart to any open room containing the compact input
carrier, retaining its germ, the prescribed collar and all outlet disks. -/
def restrictRoom {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs)
    {A' : Set M} (hA' : IsOpen A') (hCarrier : P.carrier ⊆ A') :
    SwarmRouteBLocalPreparation orient b oldInner A' Obs where
  tower := P.tower
  admissible := P.admissible
  levels := P.levels
  W₀ := P.W₀ ∩ P.ψ ⁻¹' A'
  ψ := P.ψ
  openW := P.smooth.continuousOn.isOpen_inter_preimage P.openW hA'
  smooth := P.smooth.mono inter_subset_left
  regular := fun z hz => P.regular z hz.1
  inj := P.inj.mono inter_subset_left
  L := P.L
  compactL := P.compactL
  base_sub := fun z hz => ⟨P.base_sub hz,hCarrier (Or.inl (Or.inl (mem_image_of_mem _ hz)))⟩
  image_sub := by rintro _ ⟨z,hz,rfl⟩; exact hz.2
  openA := hA'
  innerBoundary := P.innerBoundary
  collar := P.collar
  collar_sub := fun _ hx => hCarrier (Or.inl (Or.inr hx))
  R := P.R
  R_pos := P.R_pos
  t₀ := P.t₀
  t₀_lt := P.t₀_lt
  product_eq := P.product_eq
  old_inner_far := P.old_inner_far
  base_clear := P.base_clear
  D_o := P.D_o
  U_mod := P.U_mod
  V_t := P.V_t
  model_open := P.model_open
  model_avoid := P.model_avoid
  model_pair := P.model_pair
  room_open := P.room_open
  room_avoid := P.room_avoid
  room_pair := P.room_pair
  room_collar := P.room_collar
  room_obstacle := P.room_obstacle
  F := P.F
  disk_core := fun t _ hx => hCarrier (Or.inr (mem_iUnion.mpr ⟨t,hx⟩))
  disk_interior := P.disk_interior
  δ := P.δ
  ε := P.ε
  δ_pos := P.δ_pos
  ε_pos := P.ε_pos

end SwarmRouteBLocalPreparation

/-- Global last step of Route (b). Only compact prepared carriers need to
be pairwise disjoint; the originally chosen open rooms may overlap.
The output rooms and charts satisfy the exact Frontier #5 diameter and
fixed-collar conclusion. -/
theorem swarm_routeB_assembly_of_prepared_carriers
    {r : M → HalfLine} {ε_int : ControlRadius} {K Obs : Set M} {J : Type}
    (orient : SmoothOrientation4D M)
    (b : J → FramedDiskBoundary M K) (oldInner N₀ Ω : J → Set M)
    (P : ∀ k, SwarmRouteBLocalPreparation orient (b k) (oldInner k) (Ω k) Obs)
    (hΩ_sub : ∀ k, Ω k ⊆ N₀ k ∪ Obsᶜ)
    (hΩ_small : ∀ k, HasControlDiameter r ε_int (Ω k))
    (hΩ_lf : LocallyFinite Ω)
    (hPair : Pairwise fun k l => Disjoint (P k).carrier (P l).carrier) :
    ∃ A : J → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ Obsᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : J → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (b k) (A k) (oldInner k) (C k))) := by
  obtain ⟨A,hAo,hPA,hAΩ,hAp,hALF⟩ := swarm_level4_separate_rooms
    (fun k => (P k).carrier) Ω (fun k => (P k).carrier_compact)
    (hΩ_lf.subset (fun k => (P k).carrier_sub)) hPair
    (fun k => (P k).openA) (fun k => (P k).carrier_sub)
  choose C hC hFixed using fun k =>
    ((P k).restrictRoom (hAo k) (hPA k)).exists_inward_fixedCollar
  exact ⟨A,fun _ _ h => (hAp h).mono subset_closure subset_closure,
    fun k => (hAΩ k).trans (hΩ_sub k),fun k => (hΩ_small k).mono (hAΩ k),C,hC,hFixed⟩

end LocalPreparation

/-- The exact V2 cap family can be fed to the existing three-level chart
consumer without shrinking its caps back into N₀. The body chart and
its collar germ matching are still explicit inputs. -/
theorem exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_v2_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hE_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
    (k : OG.κ) {U_body Ω : Set M}
    (hΩ_open : IsOpen Ω) (hU_sub_Ω : U_body ⊆ Ω)
    (hN_sep_sub_Ω : N_sep k ⊆ Ω)
    (B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body)
    (h_collar_disj_caps : ∀ t : B.bodyTower.Terminal,
      Disjoint ((E.cap k (B.capIndexEquiv t)).disc.extMap ''
          (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
        (B.Φ '' closedAnnularCollarSet_A8 ((1 + B.R_col) / 2)))
    (h_collar_match : ∀ t : B.bodyTower.Terminal,
      (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((E.cap k (B.capIndexEquiv t)).disc.extMap ∘ complexTwoToEuc4CLE_A8)) :
    Nonempty (A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B) := by
  have hΩ_caps_open : IsOpen (interior (N_sep k) ∩ OG.obstacleWExtᶜ) :=
    isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  let f : ∀ t : B.bodyTower.Terminal, CInfFramedDisc (height2CapBoundary (G_W k) (B.capIndexEquiv t)) :=
    fun t => (E.cap k (B.capIndexEquiv t)).disc
  have h_open_img_sub (t : B.bodyTower.Terminal) :
      (f t).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
        (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    let p : StandardHandle := (⟨u, ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨p, hu, ((f t).extMap_eq p).symm⟩
  refine exists_threeLevel_collaredTower_chart_A8 P.orient (G_W k) hΩ_open hU_sub_Ω hΩ_caps_open B f
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h_collar_disj_caps ?_ h_collar_match
  · intro t u hu
    exact (E.cap k (B.capIndexEquiv t)).bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro t u hu v hv huv hEq
    -- By `SmoothCap4D.open_disj_bdy` and `FramedDiskBoundary.isEmbedding`, no double point lies on `S¹`!
    have hcore (w : Euc2) (hw : w ∈ ClosedD2) : discCoreMap4D (f t) w = (f t).core ⟨w, hw⟩ :=
      (f t).extMap_eq (⟨w, hw⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at hEq
    have hlt_u : ‖u‖ < 1 := by
      by_contra hnu
      have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hnu)
      have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      rcases hv_le.eq_or_lt with hv1 | hvlt
      · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        have hbm : (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map pu =
            (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map pv := by
          rw [← (f t).agrees_boundary pu, ← (f t).agrees_boundary pv]
          exact hEq
        have hp_eq := (height2CapBoundary (G_W k) (B.capIndexEquiv t)).isEmbedding.injective hbm
        exact huv (congrArg (fun p : attachingRegion => p.1.1.1) hp_eq)
      · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hmem_bdy : (f t).core ⟨v, hv⟩ ∈ Set.range (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map :=
          ⟨pu, ((f t).agrees_boundary pu).symm.trans hEq⟩
        have hmem_int : (f t).core ⟨v, hv⟩ ∈ (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
          ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hvlt, rfl⟩
        exact disjoint_left.mp (E.cap k (B.capIndexEquiv t)).open_disj_bdy hmem_int hmem_bdy
    have hlt_v : ‖v‖ < 1 := by
      by_contra hnv
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hnv)
      let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      have hmem_bdy : (f t).core ⟨u, hu⟩ ∈ Set.range (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map :=
        ⟨pv, ((f t).agrees_boundary pv).symm.trans hEq.symm⟩
      have hmem_int : (f t).core ⟨u, hu⟩ ∈ (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt_u, rfl⟩
      exact disjoint_left.mp (E.cap k (B.capIndexEquiv t)).open_disj_bdy hmem_int hmem_bdy
    exact ⟨hlt_u, hlt_v⟩
  · intro t u hu v hv huv hEq
    have hcore (w : Euc2) (hw : w ∈ ClosedD2) : discCoreMap4D (f t) w = (f t).core ⟨w, hw⟩ :=
      (f t).extMap_eq (⟨w, hw⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at hEq
    exact isManifoldTransverseAt_of_sign_ne_zero_A8 P.orient
      (E.cap_sign k (B.capIndexEquiv t) ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEq)
  · intro t u hu v hv w hw h1 h2
    have hcore (z : Euc2) (hz : z ∈ ClosedD2) : discCoreMap4D (f t) z = (f t).core ⟨z, hz⟩ :=
      (f t).extMap_eq (⟨z, hz⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at h1
    rw [hcore u hu, hcore w hw] at h2
    by_cases huv : u = v; · exact Or.inl huv
    by_cases huw : u = w; · exact Or.inr (Or.inl huw)
    by_cases hvw : v = w; · exact Or.inr (Or.inr hvw)
    exact (E.cap_no_triple k (B.capIndexEquiv t) ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (fun h => huv (congrArg Subtype.val h))
      (fun h => huw (congrArg Subtype.val h))
      (fun h => hvw (congrArg Subtype.val h)) h1 h2).elim
  · intro t; exact E.cap_balance k (B.capIndexEquiv t)
  · intro t
    have hcore_sub_frame : Set.range (f t).core ⊆ Set.range (f t).framing := by
      rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact (hcore_sub_frame.trans (E.cap_sub k (B.capIndexEquiv t))).trans hN_sep_sub_Ω
  · intro t u hu
    have hmem : (f t).extMap (euc2ProdToEuc4 (u, 0)) ∈
        (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      h_open_img_sub t ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩
    exact ⟨E.cap_open_int k (B.capIndexEquiv t) hmem, E.cap_open_ext k (B.capIndexEquiv t) hmem⟩
  · intro t
    exact (E.cap_open_body k (B.capIndexEquiv t) k).mono_left (h_open_img_sub t)
  · intro t₁ t₂ hne
    have hne' : (⟨k, B.capIndexEquiv t₁⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, B.capIndexEquiv t₂⟩ := by
      intro hEq
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      exact hne (B.capIndexEquiv.injective h2)
    exact (hE_pair hne').mono
      ((h_open_img_sub t₁).trans (image_subset_range _ _))
      ((h_open_img_sub t₂).trans (image_subset_range _ _))


/-- V2 second-layer continuous fills, using the enlarged δ_out-controlled
neighborhood rather than the old smaller N₀. The theorem does not assert
that continuous fillings have already undergone smooth push-down or balancing. -/
theorem exists_secondLayer_controlledFills_v2_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t)
    (k : OG.κ) {J : Type} (γ : J → C(BoundaryS1,M))
    (hγN : ∀ j, range (γ j) ⊆ N_sep k)
    (hγV : ∀ j, range (γ j) ⊆ OG.obstacleWExtᶜ) :
    ∃ F : J → C(ClosedD2,M),
      (∀ j z, F j (boundaryS1ToD2 z) = γ j z) ∧
      (∀ j, range (F j) ⊆ OG.obstacleWExtᶜ) ∧
      (∀ j, HasControlDiameter r η_fill (range (F j))) ∧
      HasControlDiameter r ε_T (N_sep k ∪ ⋃ j, range (F j)) :=
  exists_controlled_starFills OG.one_connected_compl_eta (E.N_sep_small k)
    (hasControlDiameter_mono_radius hδ (E.N_sep_small k)) hη γ hγN hγV

/-- Actual manifold resolution of a regular latitude puncture of Q.dual.
The generic/balanced hypothesis is explicitly about the punctured sphere
map, not a promised embedded resolution. In particular this produces the
embedded partially capped A8 surface and all meridional first caps in
an arbitrary open neighborhood of the original dual core, avoiding the
root and every separated V2 cap. The disk is still a latitude disk, not
an attachment to an arbitrary Level-3 outlet. -/
theorem swarm_level4_resolve_puncturedDual_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    (hGeneric : ∀ (R : ℝ) (_hR : 0 < R) (b : FramedDiskBoundary M OG.obstacleWExt)
      (C : SmoothCap4D b), C.disc.extMap = puncturedSphereFramedMap4D (Q.dual k) (Q.hitSphere k) R →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C.disc u = discCoreMap4D C.disc v →
        discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C.disc = 0)
    {U : Set M} (hU : IsOpen U) (hDU : range (Q.dual k).core ⊆ U) :
    ∃ (R : ℝ) (_hR : 0 < R) (b : FramedDiskBoundary M OG.obstacleWExt)
      (C : SmoothCap4D b) (stage : TowerStage .partiallyCapped)
      (W : Set complexTwoSpace) (Φ : complexTwoSpace → M),
      C.disc.extMap = puncturedSphereFramedMap4D (Q.dual k) (Q.hitSphere k) R ∧
      IsOpen W ∧ stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧ (∀ V ⊆ W, IsOpen V → IsOpen (Φ '' V)) ∧
      Φ '' W ⊆ U ∩ interior (N₀ k) ∧
      Disjoint (Φ '' W) OG.obstacleWExt ∧
      Disjoint (Φ '' W) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ l i, Disjoint (Φ '' W) (range (E.cap l i).disc.framing)) ∧
      (Φ =ᶠ[𝓝ˢ standardFramedCircle_A8.support] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D C.disc)).ncard := by
  obtain ⟨R,hR,b,C,hExt,hFrame,_,_,hSub,hObs,hRoot,hCaps⟩ := swarm_level4_exists_puncturedDual E k
  obtain ⟨htr,hno,hbal⟩ := hGeneric R hR b C hExt
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := ⋃ j : Σ l, Height2CapIndex (G_W l), range (E.cap j.1 j.2).disc.framing
  have hF : IsClosed F := (swarm_level4_v2_capFrame_locallyFinite E).isClosed_iUnion
    (fun j => (isCompact_range (E.cap j.1 j.2).disc.framing.continuous).isClosed)
  let B := (G_W k).stage1.toThickened.coreSurface
  let Ω := ((U ∩ interior (N₀ k)) ∩ OG.obstacleWExtᶜ) \ (B ∪ F)
  have hΩ : IsOpen Ω := ((hU.inter isOpen_interior).inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff
    ((G_W k).stage1.toThickened.isCompact_coreSurface.isClosed.union hF)
  have hcore : range C.disc.core ⊆ Ω := by
    rintro _ ⟨u,rfl⟩
    let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    have hf : C.disc.core u ∈ range C.disc.framing := ⟨p,rfl⟩
    have hd : C.disc.core u ∈ range (Q.dual k).core :=
      ⟨puncturedSphereCap (Q.hitSphere k) hR u,(hFrame p).symm⟩
    refine ⟨⟨⟨hDU hd,hSub hf⟩,fun hh => disjoint_left.mp hObs hf hh⟩,?_⟩
    rintro (hh | hh)
    · exact disjoint_left.mp hRoot hf hh
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hh
      exact disjoint_left.mp (hCaps j.1 j.2) hf hj
  let ψ := C.disc.extMap ∘ complexTwoToEuc4CLE_A8
  obtain ⟨stage,W,Φ,hWo,hS,hcd,hinj,_,hopen,hroom,_,hgerm,hmodel,_,hcount⟩ :=
    kinkyDisc_oai_stage_chart_balanced P.orient C.disc
      (fun u hu => C.bij_fderiv (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩))
      (fun u hu v hv hne he => C.dp_in_openD2_ST hu hv hne he) htr hno hbal hΩ hcore standardFramedCircle_A8 ψ (by rfl)
  refine ⟨R,hR,b,C,stage,W,Φ,hExt,hWo,hS,hcd,hinj,hopen,
    hroom.trans (fun _ hx => hx.1.1),?_,?_,?_,hgerm,hmodel,hcount⟩
  · exact disjoint_left.mpr (fun _ hx hy => (hroom hx).1.2 hy)
  · exact disjoint_left.mpr (fun _ hx hy => (hroom hx).2 (Or.inl hy))
  · intro l i
    exact disjoint_left.mpr (fun _ hx hy => (hroom hx).2 (Or.inr (mem_iUnion.mpr ⟨⟨l,i⟩,hy⟩)))

/-- Isometric identification of the prescribed Euc2 boundary with OAI's
unit circle. -/
def swarmBoundaryUnit (z : BoundaryS1) : unitCircle :=
  ⟨oaiEuc2Iso z.1, mem_sphere_zero_iff_norm.mpr
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp z.2)⟩

theorem continuous_swarmBoundaryUnit : Continuous swarmBoundaryUnit :=
  (oaiEuc2Iso.continuous.comp continuous_subtype_val).subtype_mk _

/-- At the actual three-level V2 model, its second outlet circles give
continuous controlled second-layer fillings without any common chart
extension assumption. The conclusion is deliberately continuous:
relative smoothing, disjointification and outlet-frame matching remain
additional manifold geometry. -/
theorem exists_secondLayer_controlledFills_of_threeLevel_v2_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ F : C.ct.tower.Terminal → C(ClosedD2,M),
      (∀ j z, F j (boundaryS1ToD2 z) = C.Φ ((C.ct.tower.terminalBoundary j).circle (swarmBoundaryUnit z))) ∧
      (∀ j, range (F j) ⊆ OG.obstacleWExtᶜ) ∧
      (∀ j, HasControlDiameter r η_fill (range (F j))) ∧
      HasControlDiameter r ε_T (N_sep k ∪ ⋃ j, range (F j)) := by
  let T := C.ct.tower.Terminal
  have hγ_cont (j : T) : Continuous (C.Φ ∘ (C.ct.tower.terminalBoundary j).circle) :=
    C.Φ_smooth.continuousOn.comp_continuous
      (C.ct.tower.terminalBoundary j).continuous_circle
      (fun t => C.ct.support_subset_ambient (C.ct.outlet_subset j
        (FramedCircle.circle_mem_image _ t)))
  let γ (j : T) : C(BoundaryS1,M) := ⟨(C.Φ ∘ (C.ct.tower.terminalBoundary j).circle) ∘ swarmBoundaryUnit,
    (hγ_cont j).comp continuous_swarmBoundaryUnit⟩
  have hs (j : T) : range (γ j) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨z,rfl⟩
    exact C.terminal_outlets_sub j (mem_image_of_mem _ (FramedCircle.circle_mem_image _ (swarmBoundaryUnit z)))
  exact exists_secondLayer_controlledFills_v2_ST E ε_T hδ hη k γ
    (fun j => (hs j).trans (inter_subset_left.trans interior_subset))
    (fun j => (hs j).trans inter_subset_right)

/-- Simultaneous cancellation on every free second generator of one
resolved surface. The corrected rank-two loops all contract, with one
smooth global gauge, while every first-generator germ and the base
chart remain fixed. This uses only the disjoint localization already
proved for a single generator. -/
theorem swarm_level4_secondGauge_cancels_all_frames
    (C : HandleSites) (A : ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ)
    (hA : ∀ p ∈ C.sites, Continuous (A p))
    (hi : ∀ p ∈ C.sites, ∀ x, (A p x).IsInvertible)
    (hpos : ∀ p ∈ C.sites, ∀ x, detSign (A p x) = 1) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ v, SmoothAt h v) ∧
      (∀ p ∈ C.sites, HomotopicOn (fun x => A p x ∘L planeRotation
        (h (C.generatingCircle p .second x))) (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) ∧
      (∀ v, v ∈ C.sphereChartSource → h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
      (∀ p ∈ C.sites, ∀ x, h =ᶠ[𝓝 (C.generatingCircle p .first x)] (fun _ => 1)) := by
  classical
  have aux (s : Finset ScaledDisk) (hs : ∀ p ∈ s, p ∈ C.sites) :
      ∃ h : C.ambientSurface → unitCircle,
        (∀ v, SmoothAt h v) ∧
        (∀ p ∈ s, HomotopicOn (fun x => A p x ∘L planeRotation
          (h (C.generatingCircle p .second x))) (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) ∧
        (∀ v, v ∈ C.sphereChartSource → h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
        (∀ p ∈ C.sites, ∀ a : TorusFactor, (p ∉ s ∨ a ≠ .second) →
          ∀ x, h =ᶠ[𝓝 (C.generatingCircle p a x)] (fun _ => 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1,fun v => SmoothAt.const _ _,by simp,fun _ _ => Filter.EventuallyEq.rfl,
        fun _ _ _ _ _ => Filter.EventuallyEq.rfl⟩
    | insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self _ _)
      obtain ⟨g,hg,hcancel,hbase,hother⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      obtain ⟨f,hf,hfc,hfb,hfo⟩ := swarm_level4_secondGauge_cancels_frame C p hp (A p) (hA p hp) (hi p hp) (hpos p hp)
      refine ⟨fun v => f v * g v, fun v => (hf v).circle_mul (hg v), ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with hqp | hqs
        · subst q
          apply hfc.congrNear (fun x _ => ?_) (fun _ _ => rfl)
          have he := (hother p hp .second (Or.inl hps) x).eq_of_nhds
          change g (C.generatingCircle p .second x) = 1 at he
          dsimp only
          rw [he,mul_one]
        · have hqC := hs q (Finset.mem_insert_of_mem hqs)
          have hpq : p ≠ q := fun he => hps (he ▸ hqs)
          apply (hcancel q hqs).congrNear (fun x _ => ?_) (fun _ _ => rfl)
          have he := (hfo q hqC .second (Or.inl hpq) x).eq_of_nhds
          change f (C.generatingCircle q .second x) = 1 at he
          dsimp only
          rw [he,one_mul]
      · intro v hv
        filter_upwards [hfb v hv,hbase v hv] with z hz1 hz2
        change f z = 1 at hz1
        change g z = 1 at hz2
        simp [hz1,hz2]
      · intro q hq a h x
        have hfq : p ≠ q ∨ TorusFactor.second ≠ a := by
          rcases h with hqnot | ha
          · exact Or.inl (fun he => hqnot (he ▸ Finset.mem_insert_self _ _))
          · exact Or.inr ha.symm
        have hgq : q ∉ s ∨ a ≠ .second := by
          rcases h with hqnot | ha
          · exact Or.inl (fun he => hqnot (Finset.mem_insert_of_mem he))
          · exact Or.inr ha
        filter_upwards [hfo q hq a hfq x,hother q hq a hgq x] with z hz1 hz2
        change f z = 1 at hz1
        change g z = 1 at hz2
        simp [hz1,hz2]
  obtain ⟨h,hs,hc,hb,ho⟩ := aux C.finite.toFinset (fun p hp => C.finite.mem_toFinset.mp hp)
  exact ⟨h,hs,fun p hp => hc p (C.finite.mem_toFinset.mpr hp),hb,
    fun p hp => ho p hp .first (Or.inr (by decide))⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_inward_neighborhood_avoiding
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.near_clear
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.exists_inward_fixedCollar

#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.carrier_compact
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.carrier_sub
#print axioms Poincare4DModern.Core.swarm_routeB_assembly_of_prepared_carriers

#print axioms Poincare4DModern.Core.exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_v2_ST

#print axioms Poincare4DModern.Core.exists_secondLayer_controlledFills_v2_ST

#print axioms Poincare4DModern.Core.swarm_level4_resolve_puncturedDual_ST

#print axioms Poincare4DModern.Core.continuous_swarmBoundaryUnit
#print axioms Poincare4DModern.Core.exists_secondLayer_controlledFills_of_threeLevel_v2_ST

#print axioms Poincare4DModern.Core.swarm_level4_secondGauge_cancels_all_frames
