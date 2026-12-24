import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedLevel4_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_SeamRoomObstruction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Correct seam-relative assembly: choose separated ambient neighborhoods
of compact carriers, then restrict only the open chart/disk room to the
allowed region. The fixed collar is included separately in the final
non-open carrier, as the frozen V2 target permits. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Local
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem swarm_exists_inward_fixedCollar_seamRelative {orient : SmoothOrientation4D M}
    {K : Set M} {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (P : SwarmRouteBLocalPreparation orient b oldInner A Obs)
    {U : Set M} (hU : IsOpen U)
    (hChart : P.ψ '' (P.tower.support ∪ P.L) ⊆ U)
    (hCore : ∀ t, range (P.F t).disc.disc.core ⊆ U) :
    ∃ C : OAIInwardTowerChart M, C.V ⊆ U ∧
      Nonempty (OAIWhitneyFixedCollar b (U ∪ range P.collar.collarMap) oldInner C) := by
  classical
  let W₀ := P.W₀ ∩ P.ψ ⁻¹' U
  have hWo : IsOpen W₀ := P.smooth.continuousOn.isOpen_inter_preimage P.openW hU
  have hBase : P.tower.support ∪ P.L ⊆ W₀ := fun z hz =>
    ⟨P.base_sub hz,hChart (mem_image_of_mem _ hz)⟩
  have hImage : P.ψ '' W₀ ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩; exact hz.2
  choose C hcount using fun t => swarm_level4_resolve_outlet (P.F t) hU (P.room_open t)
    (hCore t) (P.disk_interior t) (P.δ_pos t) (P.ε_pos t)
  obtain ⟨T,W,Φ,φ,ha,hl,hatt,hSupp,hInt,hWo,hVo,hSub,hΩ,hφ,hΦ,hEq,hgerm,hChild⟩ :=
    exists_swarm_level4_graft_chart P.tower P.admissible P.levels hWo P.ψ
      (P.smooth.mono inter_subset_left) (fun z hz => P.regular z hz.1) (P.inj.mono inter_subset_left)
      P.L P.compactL hBase U hImage P.D_o P.U_mod P.V_t P.model_open P.model_avoid P.model_pair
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
  obtain ⟨U_in,hUo,hUW,hUI,hIn,hDisj⟩ := swarm_inward_neighborhood_avoiding T ha hWo
    (subset_union_left.trans hSub) Φ hΦ.continuousOn B hB hClear hNear
  let X : OAIInwardTowerChart M :=
    ⟨Φ '' W,W,U_in,φ,hVo,hWo,hUo,hUW,T,ha,hl,hIn,hUI,
      fun p hp => hSub (Or.inl (T.inlet_subset (mem_image_of_mem _ hp)))⟩
  have hLift (z : X.W) : X.lift z = Φ z.1 := (hφ z).symm
  refine ⟨X,hΩ,⟨?_⟩⟩
  refine { innerBoundary := P.innerBoundary
           collar := P.collar
           collar_sub := subset_union_right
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



/-- All chart and second-layer core data can be put in open allowed
rooms while the compact fixed collar is included separately. -/
theorem swarm_routeB_assembly_of_seamRelative_carriers
    {r : M → HalfLine} {ε_int : ControlRadius} {K Obs : Set M} {J : Type}
    (orient : SmoothOrientation4D M)
    (b : J → FramedDiskBoundary M K) (oldInner N₀ Ω : J → Set M)
    (P : ∀ k, SwarmRouteBLocalPreparation orient (b k) (oldInner k) univ Obs)
    (hΩo : ∀ k, IsOpen (Ω k))
    (hChart : ∀ k, (P k).ψ '' ((P k).tower.support ∪ (P k).L) ⊆ Ω k)
    (hCore : ∀ k t, range ((P k).F t).disc.disc.core ⊆ Ω k)
    (hΩ_sub : ∀ k, Ω k ∪ range (P k).collar.collarMap ⊆ N₀ k ∪ Obsᶜ)
    (hΩ_small : ∀ k, HasControlDiameter r ε_int (Ω k ∪ range (P k).collar.collarMap))
    (hΩ_lf : LocallyFinite (fun k => Ω k ∪ range (P k).collar.collarMap))
    (hPair : Pairwise fun k l => Disjoint (P k).carrier (P l).carrier) :
    ∃ A : J → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ Obsᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : J → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (b k) (A k) (oldInner k) (C k))) := by
  have hSub (k : J) : (P k).carrier ⊆ Ω k ∪ range (P k).collar.collarMap := by
    exact union_subset (union_subset ((hChart k).trans subset_union_left) subset_union_right)
      (iUnion_subset fun t => (hCore k t).trans subset_union_left)
  obtain ⟨A,hAo,hPA,_,hAp,hALF⟩ := swarm_level4_separate_rooms
    (fun k => (P k).carrier) (fun _ => univ) (fun k => (P k).carrier_compact)
    (hΩ_lf.subset hSub) hPair (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let U (k : J) := Ω k ∩ A k
  have hU (k : J) : IsOpen (U k) := (hΩo k).inter (hAo k)
  have hChart' (k : J) : (P k).ψ '' ((P k).tower.support ∪ (P k).L) ⊆ U k :=
    fun x hx => ⟨hChart k hx,hPA k (Or.inl (Or.inl hx))⟩
  have hCore' (k : J) (t : (P k).tower.Terminal) : range ((P k).F t).disc.disc.core ⊆ U k :=
    fun x hx => ⟨hCore k t hx,hPA k (Or.inr (mem_iUnion.mpr ⟨t,hx⟩))⟩
  choose C hC hFixed using fun k =>
    swarm_exists_inward_fixedCollar_seamRelative (P k) (hU k) (hChart' k) (hCore' k)
  let R (k : J) := U k ∪ range (P k).collar.collarMap
  have hRA (k : J) : R k ⊆ A k := union_subset inter_subset_right
    (fun x hx => hPA k (Or.inl (Or.inr hx)))
  have hRΩ (k : J) : R k ⊆ Ω k ∪ range (P k).collar.collarMap :=
    union_subset_union inter_subset_left Subset.rfl
  exact ⟨R,fun i j h => (hAp h).mono ((hRA i).trans subset_closure) ((hRA j).trans subset_closure),
    fun k => (hRΩ k).trans (hΩ_sub k),fun k => (hΩ_small k).mono (hRΩ k),
    C,fun k => (hC k).trans subset_union_left,hFixed⟩

end Local
#print axioms swarm_exists_inward_fixedCollar_seamRelative
#print axioms swarm_routeB_assembly_of_seamRelative_carriers
end Poincare4DModern.Core
