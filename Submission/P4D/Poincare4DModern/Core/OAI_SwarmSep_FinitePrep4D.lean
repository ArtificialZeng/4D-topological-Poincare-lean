import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Assemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Joint triple-free preparation of arbitrary finite batches of selected
V3 top caps, including multiple grope labels in one shell and its neighbors.
All full-frame and open-base supports are inherited from the original
individual cap packets. No mutual general-position premise across labels
is needed. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Generic

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Upgrade any finite family of self-transverse smooth caps to a jointly
transverse, finite and triple-free family, while shrinking each individual
frame and open-base support and preserving the prescribed attaching map. -/
theorem sepFiniteTripleFreeCaps
    (orient : SmoothOrientation4D M)
    {J : Type} [Finite J] (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (hSelf : ∀ i (x y : ClosedD2), x ≠ y → (C i).disc.core x = (C i).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc)
        (discCoreMap4D (C i).disc) x.1 y.1 ≠ 0) :
    ∃ E : ∀ j, SmoothCap4D (b j),
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      (∀ j, (E j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C j).disc.framing '' handleInterior) ∧
      (∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (E i).disc.core x = (E j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (E i).disc)
          (discCoreMap4D (E j).disc) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
        (E i).disc.core p.1 = (E j).disc.core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (k,z) → (j,y) ≠ (k,z) →
        (E i).disc.core x = (E j).disc.core y → (E i).disc.core x ≠ (E k).disc.core z) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let b' (i : Fin (Fintype.card J)) := b (e.symm i)
  let D (i : Fin (Fintype.card J)) : CInfFramedDisc (b' i) := (C (e.symm i)).disc
  have hOpen (i : J) (x y : ClosedD2) (hne : x ≠ y) (heq : (C i).disc.core x = (C i).disc.core y) :
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    suffices hs : ∀ a c : ClosedD2, a ≠ c → (C i).disc.core a = (C i).disc.core c → ‖(a : Euc2)‖ < 1 from
      ⟨hs x y hne heq,hs y x hne.symm heq.symm⟩
    intro a c hne' heq'
    by_contra h
    have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
    have hh : (C i).zeroSheetPush a.1 = (C i).zeroSheetPush c.1 :=
      ((C i).zeroSheetPush_eq_core a).trans (heq'.trans ((C i).zeroSheetPush_eq_core c).symm)
    exact hne' (Subtype.ext ((C i).zeroSheetPush_boundary_unique ha c.2 hh).symm)
  obtain ⟨E,hEsub,hEint,hEbij,_,hEsign,hEfin,hEno3⟩ :=
    exists_tripleFree_transverse_discFamily orient (Fintype.card J) b' D
      (fun i => (C (e.symm i)).bij_fderiv)
      (fun i => (C (e.symm i)).open_disj_bdy.mono_left (image_mono (by exact fun _ h => h.1)))
      (fun i j h => hBdy (e.symm i) (e.symm j) (e.symm.injective.ne h))
      (fun i => hOpen (e.symm i)) (fun i => hSelf (e.symm i))
  choose R hRsub hRopen hRbij _hRatt hRzero hRcore using fun i =>
    (E i).exists_coreFixed_strictNormalThinning (hEbij i)
  have hRold_open (i : Fin (Fintype.card J)) :
      (R i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D i).framing '' handleInterior := (hRopen i).trans (hEint i)
  let A (i : Fin (Fintype.card J)) : SmoothCap4D (b' i) :=
    ⟨R i,hRbij i, (C (e.symm i)).open_disj_bdy.mono_left
      ((hRold_open i).trans (image_mono (by exact fun _ h => h.1)))⟩
  have transport (b₀ b₁ : FramedDiskBoundary M K) (h : b₀ = b₁) (C₀ : SmoothCap4D b₀) :
      let C₁ : SmoothCap4D b₁ := h ▸ C₀
      C₁.disc.framing = C₀.disc.framing ∧ C₁.disc.extMap = C₀.disc.extMap ∧ C₁.disc.core = C₀.disc.core := by
    subst b₁
    exact ⟨rfl,rfl,rfl⟩
  let hEq (i : J) : b' (e i) = b i := by simp [b']
  let F (i : J) : SmoothCap4D (b i) := hEq i ▸ A (e i)
  have hFr (i : J) : (F i).disc.framing = (R (e i)).framing :=
    (transport _ _ (hEq i) (A (e i))).1
  have hExt (i : J) : (F i).disc.extMap = (R (e i)).extMap :=
    (transport _ _ (hEq i) (A (e i))).2.1
  have hCo (i : J) : (F i).disc.core = (R (e i)).core :=
    (transport _ _ (hEq i) (A (e i))).2.2
  have hCore (i : J) (x : ClosedD2) : (F i).disc.core x = (E (e i)).core x := by
    rw [hCo i,hRcore (e i) x]
  have hCoreMap (i : J) : discCoreMap4D (F i).disc = discCoreMap4D (E (e i)) := by
    funext u
    change (F i).disc.extMap (euc2ProdToEuc4 (u,0)) = _
    rw [hExt i]
    exact congrFun (hRzero (e i)) u
  have hFframe (i : J) : range (F i).disc.framing ⊆ range (C i).disc.framing := by
    rw [hFr i]
    have h := (hRsub (e i)).trans (hEsub (e i))
    change range (R (e i)).framing ⊆ range (C (e.symm (e i))).disc.framing at h
    rwa [e.symm_apply_apply] at h
  have hFopen (i : J) :
      (F i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C i).disc.framing '' handleInterior := by
    rw [hFr i]
    have h := hRold_open (e i)
    change (R (e i)).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C (e.symm (e i))).disc.framing '' handleInterior at h
    rwa [e.symm_apply_apply] at h
  have hlabel : Function.Injective (fun z : J × ClosedD2 => (e z.1,z.2)) := by
    intro x y h
    exact Prod.ext (e.injective (congrArg (fun z : Fin (Fintype.card J) × ClosedD2 => z.1) h))
      (congrArg (fun z : Fin (Fintype.card J) × ClosedD2 => z.2) h)
  refine ⟨F,hFframe,hFopen,?_,?_,?_⟩
  · intro i j x y hne heq
    rw [hCoreMap i,hCoreMap j]
    exact hEsign (e i) (e j) x y (hlabel.ne hne) ((hCore i x).symm.trans (heq.trans (hCore j y)))
  · intro i j
    apply (hEfin (e i) (e j)).subset
    intro p hp
    exact ⟨hlabel.ne hp.1,(hCore i p.1).symm.trans (hp.2.trans (hCore j p.2))⟩
  · intro i j k x y z hxy hxz hyz heq hthird
    exact hEno3 (e i) (e j) (e k) x y z (hlabel.ne hxy) (hlabel.ne hxz) (hlabel.ne hyz)
      ((hCore i x).symm.trans (heq.trans (hCore j y)))
      ((hCore i x).symm.trans (hthird.trans (hCore k z)))

end Generic

section V3Batch
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
  {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- Distinct tagged top-cap attaching regions are disjoint even across
different original gropes, by pairwise body disjointness. -/
theorem sepHeight2_boundaries_pairwise
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)) :
    Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (height2CapBoundary (G_W j.1) j.2).map)
        (range (height2CapBoundary (G_W j'.1) j'.2).map)) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  by_cases hkl : k = l
  · subst l
    exact height2CapBoundaries_pairwise (G_W k) (fun e => h (by cases e; rfl))
  · exact (hBody hkl).mono (height2CapBoundary_subset_body (G_W k) i)
      (height2CapBoundary_subset_body (G_W l) j)

/-- Selected caps avoid all other full attaching regions, not merely the
other boundary circles. -/
theorem sepPrepared_caps_disjoint_other_boundary
    (T : ∀ k, V3PreparedTransverseCaps Q k)
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (j j' : Σ k, Height2CapIndex (G_W k)) (h : j ≠ j') :
    Disjoint (range ((T j.1).cap j.2).disc.framing)
      (range (height2CapBoundary (G_W j'.1) j'.2).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ hx
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp ((T j.1).cap_open_body j.2 j'.1)
      ⟨p,hp,rfl⟩ (height2CapBoundary_subset_body (G_W j'.1) j'.2 hx)
  · have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun hh => hp (mem_ball_zero_iff.mpr hh))
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    exact Set.disjoint_left.mp (sepHeight2_boundaries_pairwise hBody h)
      ⟨q,((T j.1).cap j.2).disc.agrees_boundary q |>.symm⟩ hx

/-- Finite tagged V3 batches (one shell, neighboring shells, or any
finite subset) have actual joint preparation preserving all old
support and body/dual exclusions by subset. -/
theorem sepFiniteV3_jointPreparation
    (T : ∀ k, V3PreparedTransverseCaps Q k)
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (J : Type) [Finite J] (tag : J → Σ k, Height2CapIndex (G_W k))
    (htag : Injective tag) :
    ∃ E : ∀ j, SmoothCap4D (height2CapBoundary (G_W (tag j).1) (tag j).2),
      (∀ j, range (E j).disc.framing ⊆ range ((T (tag j).1).cap (tag j).2).disc.framing) ∧
      (∀ j, (E j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((T (tag j).1).cap (tag j).2).disc.framing '' handleInterior) ∧
      (∀ i j (x y : ClosedD2), (i,x) ≠ (j,y) → (E i).disc.core x = (E j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc)
          (discCoreMap4D (E j).disc) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i,p.1) ≠ (j,p.2) ∧
        (E i).disc.core p.1 = (E j).disc.core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i,x) ≠ (j,y) → (i,x) ≠ (k,z) → (j,y) ≠ (k,z) →
        (E i).disc.core x = (E j).disc.core y → (E i).disc.core x ≠ (E k).disc.core z) := by
  apply sepFiniteTripleFreeCaps P.orient
    (fun j => height2CapBoundary (G_W (tag j).1) (tag j).2)
    (fun j => (T (tag j).1).cap (tag j).2)
  · intro i j h
    exact sepPrepared_caps_disjoint_other_boundary T hBody _ _ (htag.ne h)
  · intro i x y hne heq
    let C := (T (tag i).1).cap (tag i).2
    have heq' : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 :=
      (C.zeroSheetPush_eq_core x).trans (heq.trans (C.zeroSheetPush_eq_core y).symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient heq').mpr
      ((T (tag i).1).cap_self_transverse (tag i).2 x x.2 y y.2 (fun h => hne (Subtype.ext h)))

end V3Batch

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepFiniteTripleFreeCaps

#print axioms Poincare4DModern.Core.sepFiniteV3_jointPreparation
