import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18Height2CapFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Apply simultaneous relative cap perturbation to the selected actual
V3 grope in open room chosen to preserve every body and geometric dual.
Larger cap separation is a separate operation. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Genuine selected top caps with fixed outer collars, generic
finite mutual and self intersections, and preserved V3 control. -/
structure V3PreparedTransverseCaps
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) where
  cap : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)
  r_col : Height2CapIndex (G_W k) → ℝ
  r_lt : ∀ i, r_col i < 1
  collar_eq : ∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ →
    (cap i).disc.framing p = (height2CapDisc (G_W k) i).framing p
  cap_sub : ∀ i, range (cap i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
    ⊆ interior (N₀ k)
  cap_open_ext : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
    ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ i l, Disjoint
    ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ i l, k ≠ l → Disjoint (range (cap i).disc.framing)
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ i l, Disjoint (range (cap i).disc.framing) (range (Q.dual l).framing)
  cap_self_transverse : ∀ i, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
    IsManifoldTransverseAt 4 (fun u => (cap i).disc.extMap (euc2ProdToEuc4 (u,0)))
      (fun u => (cap i).disc.extMap (euc2ProdToEuc4 (u,0))) x y
  cap_self_finite : ∀ i,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (cap i).disc.core p.1 = (cap i).disc.core p.2}.Finite
  cap_pair_transverse : ∀ i j : Height2CapIndex (G_W k), i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
    IsManifoldTransverseAt 4 (fun u => (cap i).disc.extMap (euc2ProdToEuc4 (u,0)))
      (fun u => (cap j).disc.extMap (euc2ProdToEuc4 (u,0))) x y
  cap_pair_finite : ∀ i j : Height2CapIndex (G_W k), i ≠ j →
    {p : ClosedD2 × ClosedD2 | (cap i).disc.core p.1 = (cap j).disc.core p.2}.Finite

/-- The selected V3 inputs produce this packet without any new
transversality, room, or cross-body hypothesis. -/
theorem P1BGeometricHandoffV3.exists_preparedTransverseCaps
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hCross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hlf : LocallyFinite N₀) (k : OG.κ) : Nonempty (V3PreparedTransverseCaps Q k) := by
  classical
  let Body (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let B := ⋃ l, Body l
  let Dual := ⋃ l, range (Q.dual l).framing
  have hB : IsClosed B := by
    have h := hlf.subset (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l))
    exact h.isClosed_iUnion fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  have hD : IsClosed Dual := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hl := hlf.subset (fun l => (Q.dual_sub l).trans interior_subset)
    exact hl.isClosed_iUnion fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let V := (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \ (B ∪ Dual)
  have hVo : IsOpen V :=
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff (hB.union hD)
  have hVB (l : OG.κ) : Disjoint V (Body l) :=
    Set.disjoint_left.mpr fun x hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))
  have hVD (l : OG.κ) : Disjoint V (range (Q.dual l).framing) :=
    Set.disjoint_left.mpr fun x hx hb => hx.2 (Or.inr (mem_iUnion.mpr ⟨l,hb⟩))
  have hVobs : Disjoint V OG.obstacleW := Set.disjoint_left.mpr fun x hx hb => hx.1.2 (Or.inl hb)
  have hVC (i : Height2CapIndex (G_W k)) :
      (height2CapDisc (G_W k) i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V := by
    intro x hx
    have hc := height2CapDisc_range_subset_caps (G_W k) i (image_subset_range _ _ hx)
    have hcar := (G_W k).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier hc
    have hbody := height2CapDisc_open_avoids_body (G_W k) i
    have hseam : x ∉ range (OG.b_W k).map := fun hs =>
      Set.disjoint_left.mp hbody hx
        ((G_W k).stage1.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left) hs)
    refine ⟨⟨hGW_int k ⟨hcar,hseam⟩,
      grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
        ⟨hGW k hcar,hseam⟩⟩,?_⟩
    rintro (hb|hd)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
      by_cases he : k = l
      · subst l
        exact Set.disjoint_left.mp hbody hx hl
      · exact Set.disjoint_left.mp (hCross k l he) hc hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hd
      exact Set.disjoint_left.mp (Q.dual_caps_clear l k) hl hc
  obtain ⟨C,rC,hr,hcol,hV,hstr,hfin,hptr,hpfin⟩ :=
    exists_height2_transverse_caps (G_W k) V hVo hVC hVobs (hVB k)
  have hRange (i : Height2CapIndex (G_W k)) :
      range (C i).disc.framing ⊆ V ∪ range (height2CapDisc (G_W k) i).framing := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Or.inl (hV i ⟨p,hp,rfl⟩)
    · have hn : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (norm_le_one_of_closedD2 p.1) (le_of_not_gt (fun h => hp (mem_ball_zero_iff.mpr h)))
      exact Or.inr ⟨p,(hcol i p (by rw [hn]; exact (hr i).le)).symm⟩
  refine ⟨⟨C,rC,hr,hcol,?_,?_,?_,?_,?_,?_,hstr,hfin,hptr,hpfin⟩⟩
  · intro i x hx
    rcases hRange i hx with h|h
    · exact interior_subset h.1.1
    · exact hGW k ((G_W k).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier
        (height2CapDisc_range_subset_caps (G_W k) i h))
  · exact fun i => (hV i).trans (fun _ h => h.1.1)
  · exact fun i => (hV i).trans (fun _ h => h.1.2)
  · exact fun i l => (hVB l).mono_left (hV i)
  · intro i l hl
    exact ((hVB l).union_left ((hCross k l hl).mono_left
      (height2CapDisc_range_subset_caps (G_W k) i))).mono_left (hRange i)
  · intro i l
    exact ((hVD l).union_left ((Q.dual_caps_clear l k).symm.mono_left
      (height2CapDisc_range_subset_caps (G_W k) i))).mono_left (hRange i)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_preparedTransverseCaps
