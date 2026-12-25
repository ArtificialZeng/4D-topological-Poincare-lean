import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIV3ControlledCapPerturbation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TripleFreeCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The selected finite V3 cap family can be made triple-free by the
compiled controlled perturbations, followed by core-fixed strict normal
thinning. The full open-base fibers remain off ALL old bodies and
geometric duals. The entire prescribed attaching regions are fixed.
An exact radial outer collar is not claimed after strict thinning. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section V3TripleFree
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
  {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}

/-- Actual selected smooth caps, with all old range/clearance controls
and triple-free oriented general position on the finite set of *tagged*
core parameters. The old radial collar is replaced by exact full
attaching-region agreement, as required by the later model seam. -/
structure V3PreparedTripleFreeCaps (T : V3PreparedTransverseCaps Q k) where
  cap : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)
  frame_subset : ∀ i, range (cap i).disc.framing ⊆ range (T.cap i).disc.framing
  open_subset : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    (T.cap i).disc.framing '' handleInterior
  attaching_eq : ∀ i (p : attachingRegion), (cap i).disc.framing p.1 = (T.cap i).disc.framing p.1
  cap_sub : ∀ i, range (cap i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  cap_open_ext : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ i l, Disjoint ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ i l, k ≠ l → Disjoint (range (cap i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ i l, Disjoint (range (cap i).disc.framing) (range (Q.dual l).framing)
  cap_bdy_disjoint_other : ∀ i j, i ≠ j → Disjoint (range (cap i).disc.framing) (range (height2CapBoundary (G_W k) j).map)
  cap_sign : ∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (cap i).disc.core x = (cap j).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (cap i).disc) (discCoreMap4D (cap j).disc) x.1 y.1 ≠ 0
  cap_finite : ∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
    (cap i).disc.core p.1 = (cap j).disc.core p.2}.Finite
  cap_no_triple : ∀ i j l (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (l,z) → (j,y) ≠ (l,z) →
    (cap i).disc.core x = (cap j).disc.core y → (cap i).disc.core x ≠ (cap l).disc.core z

omit [SecondCountableTopology M] in
private lemma cap_openDP_of_geometric_boundary
    {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b)
    (x y : ClosedD2) (hne : x ≠ y) (heq : C.disc.core x = C.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  suffices hs : ∀ a c : ClosedD2, a ≠ c → C.disc.core a = C.disc.core c → ‖(a : Euc2)‖ < 1 from
    ⟨hs x y hne heq,hs y x hne.symm heq.symm⟩
  intro a c hne' hEq
  by_contra h
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
  have hEq' : C.zeroSheetPush a.1 = C.zeroSheetPush c.1 :=
    (C.zeroSheetPush_eq_core a).trans (hEq.trans (C.zeroSheetPush_eq_core c).symm)
  exact hne' (Subtype.ext (C.zeroSheetPush_boundary_unique ha c.2 hEq').symm)

/-- Produce the triple-free preparation from the genuine selected V3
cap packet, with no new transversality or control hypothesis. -/
theorem V3PreparedTransverseCaps.exists_preparedTripleFreeCaps (T : V3PreparedTransverseCaps Q k) :
    Nonempty (V3PreparedTripleFreeCaps T) := by
  classical
  let G := G_W k
  have hFullDisj : ∀ i j : Height2CapIndex G, i ≠ j →
      Disjoint (range (T.cap i).disc.framing) (range (height2CapBoundary G j).map) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ h
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (T.cap_open_body i k) ⟨p,hp,rfl⟩ (height2CapBoundary_subset_body G j h)
    · have hnorm : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt (fun h' => hp (mem_ball_zero_iff.mpr h')))
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hnorm⟩
      exact Set.disjoint_left.mp (height2CapBoundaries_pairwise G hij)
        ⟨q,((T.cap i).disc.agrees_boundary q).symm⟩ h
  let e := Fintype.equivFin (Height2CapIndex G)
  let b' (i : Fin (Fintype.card (Height2CapIndex G))) := height2CapBoundary G (e.symm i)
  let D (i : Fin (Fintype.card (Height2CapIndex G))) : CInfFramedDisc (b' i) := (T.cap (e.symm i)).disc
  have hSign (i : Height2CapIndex G) (x y : ClosedD2) (hne : x ≠ y)
      (heq : (T.cap i).disc.core x = (T.cap i).disc.core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (T.cap i).disc) (discCoreMap4D (T.cap i).disc) x.1 y.1 ≠ 0 := by
    have heq' : discCoreMap4D (T.cap i).disc x.1 = discCoreMap4D (T.cap i).disc y.1 :=
      ((T.cap i).zeroSheetPush_eq_core x).trans (heq.trans ((T.cap i).zeroSheetPush_eq_core y).symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient heq').mpr (T.cap_self_transverse i x x.2 y y.2 (fun h => hne (Subtype.ext h)))
  obtain ⟨E,hEsub,hEint,hEbij,_,hEsign,hEfin,hEno3⟩ :=
    exists_tripleFree_transverse_discFamily P.orient (Fintype.card (Height2CapIndex G)) b' D
      (fun i => (T.cap (e.symm i)).bij_fderiv)
      (fun i => (T.cap (e.symm i)).open_disj_bdy.mono_left (image_mono (by exact fun _ h => h.1)))
      (fun i j h => hFullDisj (e.symm i) (e.symm j) (e.symm.injective.ne h))
      (fun i => cap_openDP_of_geometric_boundary (T.cap (e.symm i)))
      (fun i => hSign (e.symm i))
  choose R hRsub hRopen hRbij _hRatt hRzero hRcore using fun i =>
    (E i).exists_coreFixed_strictNormalThinning (hEbij i)
  have hRold_open (i : Fin (Fintype.card (Height2CapIndex G))) :
      (R i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ (D i).framing '' handleInterior :=
    (hRopen i).trans (hEint i)
  let A (i : Fin (Fintype.card (Height2CapIndex G))) : SmoothCap4D (b' i) :=
    ⟨R i,hRbij i, (T.cap (e.symm i)).open_disj_bdy.mono_left
      ((hRold_open i).trans (image_mono (by exact fun _ h => h.1)))⟩
  have transport (b₀ b₁ : FramedDiskBoundary M OG.obstacleW) (h : b₀ = b₁) (C₀ : SmoothCap4D b₀) :
      let C₁ : SmoothCap4D b₁ := h ▸ C₀
      C₁.disc.framing = C₀.disc.framing ∧ C₁.disc.extMap = C₀.disc.extMap ∧ C₁.disc.core = C₀.disc.core := by
    subst b₁
    exact ⟨rfl,rfl,rfl⟩
  let hEq (i : Height2CapIndex G) : b' (e i) = height2CapBoundary G i := by simp [b']
  let C (i : Height2CapIndex G) : SmoothCap4D (height2CapBoundary G i) := hEq i ▸ A (e i)
  have hFr (i : Height2CapIndex G) : (C i).disc.framing = (R (e i)).framing :=
    (transport _ _ (hEq i) (A (e i))).1
  have hExt (i : Height2CapIndex G) : (C i).disc.extMap = (R (e i)).extMap :=
    (transport _ _ (hEq i) (A (e i))).2.1
  have hCo (i : Height2CapIndex G) : (C i).disc.core = (R (e i)).core :=
    (transport _ _ (hEq i) (A (e i))).2.2
  have hCore (i : Height2CapIndex G) (x : ClosedD2) : (C i).disc.core x = (E (e i)).core x := by
    rw [hCo i,hRcore (e i) x]
  have hCoreMap (i : Height2CapIndex G) : discCoreMap4D (C i).disc = discCoreMap4D (E (e i)) := by
    funext u
    change (C i).disc.extMap (euc2ProdToEuc4 (u,0)) = _
    rw [hExt i]
    exact congrFun (hRzero (e i)) u
  have hCframe (i : Height2CapIndex G) : range (C i).disc.framing ⊆ range (T.cap i).disc.framing := by
    rw [hFr i]
    have h := (hRsub (e i)).trans (hEsub (e i))
    change range (R (e i)).framing ⊆ range (T.cap (e.symm (e i))).disc.framing at h
    rw [e.symm_apply_apply] at h
    exact h
  have hCopen (i : Height2CapIndex G) :
      (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ (T.cap i).disc.framing '' handleInterior := by
    rw [hFr i]
    have h := hRold_open (e i)
    change (R (e i)).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (T.cap (e.symm (e i))).disc.framing '' handleInterior at h
    rw [e.symm_apply_apply] at h
    exact h
  have hCopenOld (i : Height2CapIndex G) :
      (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (T.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (hCopen i).trans (image_mono (by exact fun _ h => h.1))
  have hlabel : Function.Injective (fun z : Height2CapIndex G × ClosedD2 => (e z.1,z.2)) := by
    intro x y h
    exact Prod.ext
      (e.injective (congrArg (fun z : Fin (Fintype.card (Height2CapIndex G)) × ClosedD2 => z.1) h))
      (congrArg (fun z : Fin (Fintype.card (Height2CapIndex G)) × ClosedD2 => z.2) h)
  refine ⟨⟨C,hCframe,hCopen,?_,fun i => (hCframe i).trans (T.cap_sub i),
    fun i => (hCopenOld i).trans (T.cap_open_int i),fun i => (hCopenOld i).trans (T.cap_open_ext i),
    fun i l => (T.cap_open_body i l).mono_left (hCopenOld i),
    fun i l h => (T.cap_foreign_body i l h).mono_left (hCframe i),
    fun i l => (T.cap_dual i l).mono_left (hCframe i),
    fun i j h => (hFullDisj i j h).mono_left (hCframe i),?_,?_,?_⟩⟩
  · intro i p
    exact ((C i).disc.agrees_boundary p).trans ((T.cap i).disc.agrees_boundary p).symm
  · intro i j x y hne heq
    rw [hCoreMap i,hCoreMap j]
    exact hEsign (e i) (e j) x y (hlabel.ne hne) ((hCore i x).symm.trans (heq.trans (hCore j y)))
  · intro i j
    apply (hEfin (e i) (e j)).subset
    intro p hp
    exact ⟨hlabel.ne hp.1,(hCore i p.1).symm.trans (hp.2.trans (hCore j p.2))⟩
  · intro i j l x y z hxy hxz hyz heq hthird
    exact hEno3 (e i) (e j) (e l) x y z (hlabel.ne hxy) (hlabel.ne hxz) (hlabel.ne hyz)
      ((hCore i x).symm.trans (heq.trans (hCore j y)))
      ((hCore i x).symm.trans (hthird.trans (hCore l z)))

namespace V3PreparedTripleFreeCaps
variable {T : V3PreparedTransverseCaps Q k} (C : V3PreparedTripleFreeCaps T)

/-- The no-three-label result yields transversality of all distinct
self-preimages in the usual manifold form. -/
theorem self_transverse (i : Height2CapIndex (G_W k)) (x y : ClosedD2) (hne : x ≠ y) :
    IsManifoldTransverseAt 4 (discCoreMap4D (C.cap i).disc) (discCoreMap4D (C.cap i).disc) x.1 y.1 := by
  intro heq
  have hEq : (C.cap i).disc.core x = (C.cap i).disc.core y :=
    ((C.cap i).zeroSheetPush_eq_core x).symm.trans (heq.trans ((C.cap i).zeroSheetPush_eq_core y))
  exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient heq).mp
    (C.cap_sign i i x y (fun h => hne (congrArg Prod.snd h)) hEq)) heq

/-- Transversality for every two distinct cap labels. -/
theorem pair_transverse (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) (x y : ClosedD2) :
    IsManifoldTransverseAt 4 (discCoreMap4D (C.cap i).disc) (discCoreMap4D (C.cap j).disc) x.1 y.1 := by
  intro heq
  have hEq : (C.cap i).disc.core x = (C.cap j).disc.core y :=
    ((C.cap i).zeroSheetPush_eq_core x).symm.trans (heq.trans ((C.cap j).zeroSheetPush_eq_core y))
  exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient heq).mp
    (C.cap_sign i j x y (fun h => hij (congrArg Prod.fst h)) hEq)) heq

/-- Finite self-double-point pair set of the prepared cap. -/
theorem self_core_pair_finite (i : Height2CapIndex (G_W k)) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C.cap i).disc.core p.1 = (C.cap i).disc.core p.2}.Finite := by
  apply (C.cap_finite i i).subset
  intro p hp
  exact ⟨fun h => hp.1 (congrArg Prod.snd h),hp.2⟩

/-- Finite crossing pair set for any two different cap labels. -/
theorem mutual_core_pair_finite (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    {p : ClosedD2 × ClosedD2 | (C.cap i).disc.core p.1 = (C.cap j).disc.core p.2}.Finite := by
  apply (C.cap_finite i j).subset
  intro p hp
  exact ⟨fun h => hij (congrArg Prod.fst h),hp⟩

/-- Finite self-double-point *parameter* set, in the exact form used by
the geometric arc push-down. -/
theorem self_parameter_finite (i : Height2CapIndex (G_W k)) :
    {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C.cap i).zeroSheetPush u = (C.cap i).zeroSheetPush v}.Finite := by
  apply ((C.cap_finite i i).image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset
  rintro u ⟨hu,v,hv,hne,heq⟩
  let a : ClosedD2 := ⟨u,hu⟩
  let d : ClosedD2 := ⟨v,hv⟩
  refine ⟨(a,d),⟨?_,?_⟩,rfl⟩
  · intro h
    exact hne (congrArg (fun p : Height2CapIndex (G_W k) × ClosedD2 => (p.2 : Euc2)) h).symm
  · exact ((C.cap i).zeroSheetPush_eq_core a).symm.trans (heq.trans ((C.cap i).zeroSheetPush_eq_core d))

/-- Finite mutual-crossing *target parameter* set. -/
theorem cross_parameter_finite (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    {u : Euc2 | u ∈ ClosedD2 ∧ (C.cap i).zeroSheetPush u ∈ range (C.cap j).disc.core}.Finite := by
  apply ((C.cap_finite i j).image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset
  rintro u ⟨hu,y,hy⟩
  let a : ClosedD2 := ⟨u,hu⟩
  refine ⟨(a,y),⟨fun h => hij (congrArg Prod.fst h),?_⟩,rfl⟩
  exact ((C.cap i).zeroSheetPush_eq_core a).symm.trans hy.symm

/-- At a mutual crossing every target parameter has no second
preimage on its own cap: exactly `hSingle` of the iterated core push-down. -/
theorem mutual_crossing_simple (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    ∀ u ∈ ClosedD2, (C.cap i).zeroSheetPush u ∈ range (C.cap j).disc.core →
      ∀ v ∈ ClosedD2, (C.cap i).zeroSheetPush u = (C.cap i).zeroSheetPush v → v = u := by
  intro u hu hcross v hv heq
  obtain ⟨y,hy⟩ := hcross
  by_contra hne
  let a : ClosedD2 := ⟨u,hu⟩
  let d : ClosedD2 := ⟨v,hv⟩
  have heq₁ : (C.cap i).disc.core a = (C.cap j).disc.core y :=
    ((C.cap i).zeroSheetPush_eq_core a).symm.trans hy.symm
  have heq₂ : (C.cap i).disc.core a = (C.cap i).disc.core d :=
    ((C.cap i).zeroSheetPush_eq_core a).symm.trans (heq.trans ((C.cap i).zeroSheetPush_eq_core d))
  exact C.cap_no_triple i j i a y d (fun h => hij (congrArg Prod.fst h))
    (fun h => hne (congrArg (fun z : Height2CapIndex (G_W k) × ClosedD2 => (z.2 : Euc2)) h).symm)
    (fun h => hij (congrArg Prod.fst h).symm) heq₁ heq₂

/-- Every target boundary point is disjoint from a different cap's
whole core, giving the endpoint avoidance for the iterated push-down. -/
theorem boundary_avoids_other_core (i j : Height2CapIndex (G_W k)) (hij : i ≠ j) :
    ∀ u ∈ BoundaryS1, (C.cap i).zeroSheetPush u ∉ range (C.cap j).disc.core := by
  intro u hu h
  let x : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu).le⟩
  let p : attachingRegion := ⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),hu⟩
  have heq : (C.cap i).zeroSheetPush u = (height2CapBoundary (G_W k) i).map p :=
    ((C.cap i).zeroSheetPush_eq_core x).trans ((C.cap i).disc.agrees_boundary p)
  exact Set.disjoint_left.mp (C.cap_bdy_disjoint_other j i hij.symm)
    ((C.cap j).disc.range_core_subset h) ⟨p,heq.symm⟩

end V3PreparedTripleFreeCaps
end V3TripleFree
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.V3PreparedTransverseCaps.exists_preparedTripleFreeCaps
#print axioms Poincare4DModern.Core.V3PreparedTripleFreeCaps.mutual_crossing_simple
#print axioms Poincare4DModern.Core.V3PreparedTripleFreeCaps.self_parameter_finite
#print axioms Poincare4DModern.Core.V3PreparedTripleFreeCaps.cross_parameter_finite
