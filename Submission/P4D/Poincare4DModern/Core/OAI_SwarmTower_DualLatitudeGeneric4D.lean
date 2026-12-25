import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualPatchRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TripleFreeCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Genericity of a regular latitude cap in a prescribed open clearance
room. The actual boundary map is retained. This is not a closed-sphere
perturbation relative to the entire frozen product patch. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section GenericCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}

/-- A double point of a regular framed cap cannot have a boundary
preimage. This uses the actual open-base clearance and embedding of
the entire attaching region. -/
theorem swarm_latitude_cap_double_open (C : SmoothCap4D b)
    (x y : ClosedD2) (hne : x ≠ y) (heq : C.disc.core x = C.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → C.disc.core a = C.disc.core c → ‖(a : Euc2)‖ < 1 from
    ⟨h x y hne heq,h y x hne.symm heq.symm⟩
  intro a c hn he
  by_contra h
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
  have he' : C.zeroSheetPush a.1 = C.zeroSheetPush c.1 :=
    (C.zeroSheetPush_eq_core a).trans (he.trans (C.zeroSheetPush_eq_core c).symm)
  exact hn (Subtype.ext (C.zeroSheetPush_boundary_unique ha c.2 he').symm)

/-- Genericize a single regular cap in an arbitrary open clearance room,
keeping its full prescribed attaching boundary and retaining interior
framing clearance. The proof performs the compiled relative transverse
perturbation followed by the one-label triple-free perturbation.
The signed self-intersection sum is not set to zero by this theorem. -/
theorem swarm_latitude_exists_generic_cap
    (orient : SmoothOrientation4D M) (hK : IsClosed K)
    (C : SmoothCap4D b) {U : Set M} (hU : IsOpen U)
    (hCU : range C.disc.framing ⊆ U) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing ⊆ U ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = C.disc.framing p.1) ∧
      (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc)
          (discCoreMap4D C'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C'.disc.core x = C'.disc.core y → C'.disc.core x ≠ C'.disc.core z) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let V := (U ∩ Kᶜ) \ range b.map
  have hV : IsOpen V :=
    (hU.inter hK.isOpen_compl).sdiff (isCompact_range b.isEmbedding.continuous).isClosed
  have hC : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V := by
    intro x hx
    have hxr := image_subset_range _ _ hx
    exact ⟨⟨hCU hxr,fun hk => disjoint_left.mp C.disc.disjoint_K hxr hk⟩,
      fun hb => disjoint_left.mp C.open_disj_bdy hx hb⟩
  let E0 : Fin 0 → Euc2 → M := Fin.elim0
  obtain ⟨D,_,_,_,hDV,hDtrans,_,_,_⟩ :=
    exists_transverse_cap_perturbation C
      (E := E0) (KE := fun _ => ∅) (UE := fun _ => univ)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      V hV hC (disjoint_left.mpr fun _ hx hk => hx.1.2 hk)
      (disjoint_left.mpr fun _ hx hb => hx.2 hb)
  have hD_U : range D.disc.framing ⊆ U := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact (hDV ⟨p,hp,rfl⟩).1.1
    · have hn : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hn⟩
      have he : D.disc.framing p = C.disc.framing p :=
        (D.disc.agrees_boundary q).trans (C.disc.agrees_boundary q).symm
      rw [he]
      exact hCU (mem_range_self p)
  have hDsign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0 := by
    intro x y hne heq
    have he' : discCoreMap4D D.disc x.1 = discCoreMap4D D.disc y.1 :=
      (D.zeroSheetPush_eq_core x).trans (heq.trans (D.zeroSheetPush_eq_core y).symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient he').mpr
      (hDtrans x x.2 y y.2 (fun h => hne (Subtype.ext h)))
  obtain ⟨F,hFsub,hFint,hFbij,_,hFsign,hFfin,hFtriple⟩ :=
    exists_tripleFree_transverse_discFamily orient 1 (fun _ => b) (fun _ => D.disc)
      (fun _ p => D.bij_fderiv p)
      (fun _ => D.open_disj_bdy.mono_left (image_mono (by exact fun _ h => h.1)))
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun _ => swarm_latitude_cap_double_open D)
      (fun _ => hDsign)
  obtain ⟨d,hdsub,hdopen,hdbij,_,hdmap,hdcore⟩ :=
    (F 0).exists_coreFixed_strictNormalThinning (hFbij 0)
  have hdV : d.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V :=
    hdopen.trans ((hFint 0).trans ((image_mono (by exact fun _ h => h.1)).trans hDV))
  let C' : SmoothCap4D b := ⟨d,hdbij,disjoint_left.mpr (fun _ h hb => (hdV h).2 hb)⟩
  refine ⟨C',hdsub.trans ((hFsub 0).trans hD_U),
    fun p => (d.agrees_boundary p).trans (C.disc.agrees_boundary p).symm,?_,?_,?_⟩
  · intro x y hn he
    change d.core x = d.core y at he
    rw [hdcore, hdcore] at he
    change manifoldTransverseSign4D orient (discCoreMap4D d) (discCoreMap4D d) x.1 y.1 ≠ 0
    rw [hdmap]
    exact hFsign 0 0 x y (fun h => hn (congrArg Prod.snd h)) he
  · have heq : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | ((0 : Fin 1),p.1) ≠ (0,p.2) ∧ (F 0).core p.1 = (F 0).core p.2} := by
      ext p; change (p.1 ≠ p.2 ∧ d.core p.1 = d.core p.2) ↔ _
      rw [hdcore, hdcore]
      simp
    rw [heq]
    exact hFfin 0 0
  · intro x y z hxy hxz hyz he he'
    change d.core x = d.core y at he
    change d.core x = d.core z at he'
    rw [hdcore, hdcore] at he he'
    exact hFtriple 0 0 0 x y z (fun h => hxy (congrArg Prod.snd h))
      (fun h => hxz (congrArg Prod.snd h)) (fun h => hyz (congrArg Prod.snd h)) he he'

#print axioms swarm_latitude_cap_double_open
#print axioms swarm_latitude_exists_generic_cap

end GenericCap

section ActualLatitude

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- A genuinely generic regular latitude cap of the actual V3 dual.
The exact latitude attaching region is inherited from Q. The new cap is
contained in any prescribed open neighborhood of the dual framing, in
the original controlled room, and avoids the root core, every higher
stage, all foreign bodies, old and V2 cap framings, and all old collars.
The preserved object is the latitude attaching MAP, not the whole V3
product patch or a particular extension across the removed disc. -/
theorem swarm_dual_exists_genericLatitude
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) {U : Set M} (hU : IsOpen U) (hDU : range (Q.dual k).framing ⊆ U) :
    ∃ (R : ℝ) (_ : 0 < R) (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b),
      (∀ p : attachingRegion, b.map p =
        (Q.dual k).framing (v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1),p.1.2)) ∧
      range C.disc.framing ⊆ U ∩ interior (N₀ k) ∧
      Disjoint (range C.disc.framing) OG.obstacleWExt ∧
      Disjoint (range C.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l i, Disjoint (range C.disc.framing) (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint (range C.disc.framing) (range (OG.outerCollar l).collarMap)) ∧
      (∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) := by
  obtain ⟨R,hR,b,D,_,_,hFrame,hBdy,_,_,_,hRoot,hA,hB,hForeign,hCaps,hCol⟩ :=
    Q.exists_regularLatitudeCap k
  have hDsub : range D.disc.framing ⊆ range (Q.dual k).framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(puncturedSphereCap (Q.hitSphere k) hR p.1,p.2),(hFrame p).symm⟩
  obtain ⟨W,hWo,hWcontains,hWN,hWObs,hWcap⟩ :=
    E.exists_dualExteriorOpenRoom_ST (swarm_level4_v2_capFrame_locallyFinite E) k
  let B (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  let Caps (l : OG.κ) := (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  let Foreign := ⋃ l : {l : OG.κ // l ≠ k}, B l.1
  let AllCaps := ⋃ l, Caps l
  let Higher := (⋃ j, ((G_W k).stage2A j).toThickened.thickening) ∪
      (⋃ j, ((G_W k).stage2B j).toThickened.thickening)
  let Root := (G_W k).stage1.toThickened.coreSurface
  let Col := range (OG.outerCollar k).collarMap
  have hForeignClosed : IsClosed Foreign := by
    have hL : LocallyFinite B := hlf.subset
      (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l))
    exact (hL.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCapsClosed : IsClosed AllCaps := by
    have hL : LocallyFinite Caps := hlf.subset
      (fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier.trans (hGW l))
    apply hL.isClosed_iUnion
    intro l
    let G := G_W l
    have hC : IsCompact (Caps l) :=
      (isCompact_iUnion fun j =>
        (isCompact_iUnion fun i => isCompact_range (G.capAA j i).framing.continuous).union
          (isCompact_iUnion fun i => isCompact_range (G.capAB j i).framing.continuous)).union
        (isCompact_iUnion fun j =>
          (isCompact_iUnion fun i => isCompact_range (G.capBA j i).framing.continuous).union
            (isCompact_iUnion fun i => isCompact_range (G.capBB j i).framing.continuous))
    exact hC.isClosed
  have hHigherClosed : IsClosed Higher :=
    ((isCompact_iUnion fun j => ((G_W k).stage2A j).toThickened.isCompact_thickening).union
      (isCompact_iUnion fun j => ((G_W k).stage2B j).toThickened.isCompact_thickening)).isClosed
  have hRootClosed : IsClosed Root := (G_W k).stage1.toThickened.isCompact_coreSurface.isClosed
  have hColClosed : IsClosed Col := by
    let : CompactSpace StandardHandle := inferInstance
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const
        (continuous_subtype_val.comp continuous_fst).norm :
          IsClosed {q : StandardHandle | (1/4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
    exact (isCompact_range (OG.outerCollar k).isEmbedding.continuous).isClosed
  let V := (U ∩ W) \ (Root ∪ (Higher ∪ (Foreign ∪ (AllCaps ∪ Col))))
  have hV : IsOpen V :=
    (hU.inter hWo).sdiff (hRootClosed.union
      (hHigherClosed.union (hForeignClosed.union (hCapsClosed.union hColClosed))))
  have hD_V : range D.disc.framing ⊆ V := by
    intro x hx
    refine ⟨⟨hDU (hDsub hx),hWcontains (hDsub hx)⟩,?_⟩
    rintro (hr | (hh | (hf | (hc | hcol))))
    · exact disjoint_left.mp hRoot hx hr
    · rcases hh with ha | hb
      · obtain ⟨j,hj⟩ := mem_iUnion.mp ha
        exact disjoint_left.mp (hA j) hx hj
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
        exact disjoint_left.mp (hB j) hx hj
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hf
      exact disjoint_left.mp (hForeign l.1 (Ne.symm l.2)) hx hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp (hCaps l) hx hl
    · exact disjoint_left.mp hCol hx hcol
  obtain ⟨C,hCV,_,hSign,hFin,hTrip⟩ :=
    swarm_latitude_exists_generic_cap P.orient OG.isClosed_obstacleWExt D hV hD_V
  have hCN : range C.disc.framing ⊆ U ∩ interior (N₀ k) :=
    fun x hx => ⟨(hCV hx).1.1,hWN (hCV hx).1.2⟩
  refine ⟨R,hR,b,C,hBdy,hCN,C.disc.disjoint_K,?_,?_,?_,?_,?_,?_,?_,hSign,hFin,hTrip⟩
  · exact disjoint_left.mpr (fun x hx hr => (hCV hx).2 (Or.inl hr))
  · intro j
    exact disjoint_left.mpr (fun x hx hj => (hCV hx).2
      (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨j,hj⟩)))))
  · intro j
    exact disjoint_left.mpr (fun x hx hj => (hCV hx).2
      (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hj⟩)))))
  · intro l hkl
    exact disjoint_left.mpr (fun x hx hl => (hCV hx).2
      (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l,hkl.symm⟩,hl⟩)))))
  · intro l
    exact disjoint_left.mpr (fun x hx hl => (hCV hx).2
      (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨l,hl⟩))))))
  · intro l i
    exact (hWcap l i).mono_left (hCV.trans (sdiff_subset.trans inter_subset_right))
  · intro l
    by_cases hkl : k = l
    · subst l
      exact disjoint_left.mpr (fun x hx hc => (hCV hx).2
        (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
    · exact (hOther k l hkl).mono_left (hCN.trans (inter_subset_right.trans interior_subset))

#print axioms swarm_dual_exists_genericLatitude

end ActualLatitude

end Poincare4DModern.Core
