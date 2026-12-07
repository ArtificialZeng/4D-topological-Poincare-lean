import Poincare4DModern.Core.OAIV3BalancedCapSeparation4D
import Poincare4DModern.Core.BKKPR17_18FiniteCoreCapSeparation4D

/-! Apply the actual relative core separation to the top caps of a
selected V3 grope. All moves take place strictly away from the root
thickening, every foreign body, every geometric dual and the closed
exterior obstacle. Only the local upper-stage bodies can acquire
intersections at the exits. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The upper attaching regions are separated from the whole root
thickening, not just the root core. -/
theorem height2CapBoundary_disjoint_rootThickening
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    Disjoint (range (height2CapBoundary G i).map) G.stage1.toThickened.thickening := by
  let S := height2BranchStage G i.1
  have hRoot : S.toThickened.thickening ∩ G.stage1.toThickened.thickening =
      range (height2BranchBoundary G i.1).map := by
    rcases i with ⟨j,l⟩
    cases j with
    | inl j => exact G.stage2A_inter_stage1 j
    | inr j => exact G.stage2B_inter_stage1 j
  have hSeam : Disjoint (range (height2CapBoundary G i).map)
      (range (height2BranchBoundary G i.1).map) := by
    rcases i with ⟨j,l⟩
    cases l with
    | inl l =>
      exact (torusMap_disjoint_bdy (height2BranchStage G j) l).mono_left
        (((height2BranchStage G j).basisA_subset_bdry l).trans sdiff_subset)
    | inr l =>
      exact (torusMap_disjoint_bdy (height2BranchStage G j) l).mono_left
        (((height2BranchStage G j).basisB_subset_bdry l).trans sdiff_subset)
  rw [Set.disjoint_left]
  intro x hx hR
  have hh : x ∈ S.toThickened.thickening ∩ G.stage1.toThickened.thickening :=
    ⟨height2CapBoundary_subset_branch G i hx,hR⟩
  rw [hRoot] at hh
  exact Set.disjoint_left.mp hSeam hx hh

/-- Actual finite top-cap core separation within one V3 grope, keeping
the lower root and all foreign bodies and all geometric duals
untouched. This theorem does not assert that new intersections with
that grope's own *upper* stages have yet been removed. -/
theorem V3PreparedTripleFreeCaps.exists_localCoreSeparatedCaps
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    {T : V3PreparedTransverseCaps Q k} (F : V3PreparedTripleFreeCaps T)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ l l', Disjoint (N₀ l) ((OG.outerCollar l').collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ l l', l ≠ l' → Disjoint (N₀ l) (range (OG.outerCollar l').collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hLF : LocallyFinite N₀) :
    ∃ (E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
      (Φ : Height2CapIndex (G_W k) → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ interior (N₀ k)) ∧
      (∀ i, Disjoint (range (E i).disc.framing) OG.obstacleWExt) ∧
      (∀ i, Disjoint (range (E i).disc.framing) (G_W k).stage1.toThickened.thickening) ∧
      (∀ i l, k ≠ l → Disjoint (range (E i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (E i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i p, (E i).disc.framing p = Φ i ((F.cap i).disc.framing p)) ∧
      (∀ i u, (E i).disc.core u = Φ i ((F.cap i).disc.core u)) ∧
      (∀ i u v, (E i).disc.core u = (E i).disc.core v ↔ (F.cap i).disc.core u = (F.cap i).disc.core v) := by
  classical
  let G := G_W k
  let Body (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let R := G.stage1.toThickened.thickening
  let B := ⋃ l : {l : OG.κ // l ≠ k}, Body l.1
  let H := ⋃ l, range (Q.dual l).framing
  have hRc : IsClosed R := G.stage1.toThickened.isCompact_thickening.isClosed
  have hBc : IsClosed B := by
    have hl := hLF.subset fun l =>
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)
    exact (hl.comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hHc : IsClosed H := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact (hLF.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      (fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed)
  let V := interior (N₀ k) \ (OG.obstacleWExt ∪ R ∪ B ∪ H)
  have hVo : IsOpen V := isOpen_interior.sdiff (((OG.isClosed_obstacleWExt.union hRc).union hBc).union hHc)
  have hVK : Disjoint V OG.obstacleW := Set.disjoint_left.mpr fun x hx hK =>
    hx.2 (Or.inl (Or.inl (Or.inl (Or.inl hK))))
  have hF (i : Height2CapIndex G) : range (F.cap i).disc.framing ⊆ V := by
    rintro _ ⟨p,rfl⟩
    let x := (F.cap i).disc.framing p
    have hxFull : x ∈ range (F.cap i).disc.framing := ⟨p,rfl⟩
    have hxN := F.cap_sub i hxFull
    have hxIR : x ∈ interior (N₀ k) ∧ x ∉ R := by
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact ⟨F.cap_open_int i ⟨p,hp,rfl⟩,fun h =>
          Set.disjoint_left.mp (F.cap_open_body i k) ⟨p,hp,rfl⟩ (Or.inl (Or.inl h))⟩
      · have hn : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hn⟩
        have hb : x ∈ range (height2CapBoundary G i).map := ⟨q,((F.cap i).disc.agrees_boundary q).symm⟩
        have hnR : x ∉ R := fun h => Set.disjoint_left.mp (height2CapBoundary_disjoint_rootThickening G i) hb h
        have hxb : x ∉ range (OG.b_W k).map :=
          fun h => hnR (G.stage1.toThickened.bdry_subset h)
        exact ⟨hGW_int k ⟨G.toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
          (height2CapBoundary_subset_body G i hb),hxb⟩,hnR⟩
    have hxE : x ∉ OG.obstacleWExt := by
      apply grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
      exact ⟨hxN,fun h => hxIR.2 (G.stage1.toThickened.bdry_subset h)⟩
    have hxB : x ∉ B := by
      intro h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (F.cap_foreign_body i l.1 l.2.symm) hxFull hl
    have hxH : x ∉ H := by
      intro h
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (F.cap_dual i l) hxFull hl
    exact ⟨hxIR.1,fun h => h.elim (fun h => h.elim (fun h => h.elim hxE hxIR.2) hxB) hxH⟩
  obtain ⟨E,Φ,hPw,hEV,_,_,hFr,hCo⟩ :=
    exists_finite_coreSeparatedCaps (height2CapBoundary G) F.cap hVo hVK hF
      (fun i j hij => (F.cap_bdy_disjoint_other i j hij).mono_left (F.cap i).disc.range_core_subset)
      F.self_parameter_finite F.cross_parameter_finite F.mutual_crossing_simple
      (by
        intro i j l hij hil hjl
        rw [Set.disjoint_left]
        rintro _ ⟨⟨u,rfl⟩,⟨v,hv⟩⟩ ⟨w,hw⟩
        exact F.cap_no_triple i j l u v w (fun h => hij (congrArg Prod.fst h))
          (fun h => hil (congrArg Prod.fst h)) (fun h => hjl (congrArg Prod.fst h))
          hv.symm hw.symm)
  refine ⟨E,Φ,hPw,fun i => (hEV i).trans sdiff_subset,?_,?_,?_,?_,hFr,hCo,?_⟩
  · intro i
    exact Set.disjoint_left.mpr fun x hx h => (hEV i hx).2 (Or.inl (Or.inl (Or.inl h)))
  · intro i
    exact Set.disjoint_left.mpr fun x hx h => (hEV i hx).2 (Or.inl (Or.inl (Or.inr h)))
  · intro i l hl
    exact Set.disjoint_left.mpr fun x hx h => (hEV i hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,hl.symm⟩,h⟩)))
  · intro i l
    exact Set.disjoint_left.mpr fun x hx h => (hEV i hx).2 (Or.inr (mem_iUnion.mpr ⟨l,h⟩))
  · intro i u v
    rw [hCo i u,hCo i v]
    exact (Φ i).toHomeomorph.injective.eq_iff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.height2CapBoundary_disjoint_rootThickening
#print axioms Poincare4DModern.Core.V3PreparedTripleFreeCaps.exists_localCoreSeparatedCaps
