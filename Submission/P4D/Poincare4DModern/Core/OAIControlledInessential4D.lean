import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D
import Submission.P4D.OAI.DifferentialTopology.Handles.RegularSheets

set_option maxSynthPendingDepth 3

noncomputable section


/-! The controlled complement-filling field implies relative OAI path-transport
inessentiality for the entire open interior of each admissible grope
neighborhood. This is relative to the larger exterior, not intrinsic
simple connectivity of a coordinate chart. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology Metric
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Transport a controlled disk extension on a subtype to OAI's abstract
relative inessentiality condition, with no ambient chart hypothesis. -/
theorem inessentialIn_of_controlled_filling
    {M : Type} [TopologicalSpace M] {r : M → HalfLine}
    {V A : Set M} {δ η : ControlRadius}
    (hfill : IsDeltaEtaOneConnected (fun x : V => r x.1) δ η)
    (hAV : A ⊆ V) (hsmall : HasControlDiameter r δ A) :
    InessentialIn V A := by
  intro G _ H hH p hp hpends
  let q : timeParameter → V :=
    fun t => ⟨p t, hAV (hp.mapsInto t)⟩
  have hq : Continuous q := hp.continuous.subtype_mk _
  have hqends : q 1 = q 0 := Subtype.ext hpends.symm
  obtain ⟨k,hk,hqk⟩ := exists_circle_factorization hq hqends
  let γ : C(BoundaryS1,V) := ⟨k,hk⟩
  have hγ : HasControlDiameter (fun x : V => r x.1) δ (range γ) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    obtain ⟨t,ht⟩ := planeCircleParam_surj x
    obtain ⟨s,hs⟩ := planeCircleParam_surj y
    have hx : (γ x : M) ∈ A := by
      change (k x : M) ∈ A
      rw [← ht, ← show q t = k (planeCircleParam t) from congrFun hqk t]
      exact hp.mapsInto t
    have hy : (γ y : M) ∈ A := by
      change (k y : M) ∈ A
      rw [← hs, ← show q s = k (planeCircleParam s) from congrFun hqk s]
      exact hp.mapsInto s
    exact hsmall _ hx _ hy
  obtain ⟨F,hF,_⟩ := hfill γ hγ
  have hd : HasDiskExtension k := ⟨F,F.continuous,funext hF⟩
  have hHV : IsPathTransport (univ : Set V) (fun p => H (Subtype.val ∘ p)) :=
    hH.pullback continuous_subtype_val.continuousOn (by intro x _; exact x.property)
  have he := hd.trivialForAllTransports _ hHV
  change H (Subtype.val ∘ (k ∘ planeCircleParam)) = 1 at he
  rw [← hqk] at he
  exact he

/-- Closed outer-half points not in its open outer half are precisely the
attaching seam, as far as containment is concerned. -/
theorem outerWhitney_closedHalf_subset_outer_or_seam
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b : FramedDiskBoundary M K'} {bf : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b bf) :
    C.collarMap '' outerCollarClosedHalf ⊆
      C.collarMap '' outerCollarOuterHalf ∪ range b.map := by
  rintro _ ⟨p,hp,rfl⟩
  change (1/2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ at hp
  by_cases h : (1/2 : ℝ) < ‖(p.1.1 : Euc2)‖
  · exact Or.inl ⟨p,h,rfl⟩
  · have heq : ‖(p.1.1 : Euc2)‖ = 1/2 := le_antisymm (le_of_not_gt h) hp
    let u : ClosedD2 := ⟨(2 : ℝ) • p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]
      norm_num⟩
    let q : attachingRegion := ⟨(u,p.1.2), mem_sphere_zero_iff_norm.mpr (by
      change ‖(2 : ℝ) • p.1.1.1‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]; norm_num)⟩
    refine Or.inr ⟨q,?_⟩
    have hs := C.seam_eq q
    symm
    convert hs using 1
    apply congrArg C.collarMap
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change p.1.1.1 = (1/2 : ℝ) • ((2 : ℝ) • p.1.1.1)
      rw [smul_smul]; norm_num
    · rfl

/-- The original handoff's collar exclusions ensure that any subset of N₀
away from its attaching region actually lies in the closed-obstacle
exterior used by the controlled complement-filling hypothesis. -/
theorem grope_nhd_sdiff_seam_subset_exterior
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) :
    N₀ k \ range (OG.b_W k).map ⊆ OG.obstacleWExtᶜ := by
  intro x hx h
  rcases h with h | h
  · exact Set.disjoint_left.mp (hN₀_disj k) hx.1 h
  · obtain ⟨l,hl⟩ := mem_iUnion.mp h
    by_cases heq : k = l
    · subst l
      rcases outerWhitney_closedHalf_subset_outer_or_seam (OG.outerCollar k) hl with h | h
      · exact Set.disjoint_left.mp (hN₀_outer k k) hx.1 h
      · exact hx.2 h
    · exact Set.disjoint_left.mp (hN₀_other k l heq) hx.1 ((image_subset_range _ _) hl)

/-- The actual grope minus the seam has an open neighborhood in the
exterior whose inclusion has trivial holonomy for every ambient path
transport. This part of the OAI exterior condition follows from V2. -/
theorem height2Grope_hasInessentialNeighborhood_exterior
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (G_W : ∀ k, SmoothModelHeight2Grope4D (OG.b_W k))
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) :
    HasInessentialNeighborhood OG.obstacleWExtᶜ
      ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map) := by
  let A := interior (N₀ k) ∩ OG.obstacleWExtᶜ
  have hA_sub : A ⊆ OG.obstacleWExtᶜ := inter_subset_right
  refine ⟨A,isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl, ?_,hA_sub,?_⟩
  · intro x hx
    exact ⟨hGW_int k hx,grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer
      hN₀_other k ⟨interior_subset (hGW_int k hx),hx.2⟩⟩
  · exact inessentialIn_of_controlled_filling OG.one_connected_compl_eta hA_sub
      (hasControlDiameter_mono_radius (gropeHeightRaisingRadius_le_self δ_out)
        ((hN₀_small k).mono (inter_subset_left.trans interior_subset)))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.inessentialIn_of_controlled_filling
#print axioms Poincare4DModern.Core.outerWhitney_closedHalf_subset_outer_or_seam
#print axioms Poincare4DModern.Core.grope_nhd_sdiff_seam_subset_exterior
#print axioms Poincare4DModern.Core.height2Grope_hasInessentialNeighborhood_exterior
