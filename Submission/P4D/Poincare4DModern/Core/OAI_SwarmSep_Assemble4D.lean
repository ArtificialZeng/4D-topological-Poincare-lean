import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ShellBatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite-range assembly for the adaptive shell cover. This module only
assembles actual cap families; it does not assume or assert that the geometric
two-round cap surgery has already been carried out. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- First and last even working bands met by the assigned shell band. -/
def sepShellFirst (m : ℕ) : ℕ := m / 2

def sepShellLast (m : ℕ) : ℕ := m / 2 + m % 2

lemma sepEvenBand_right_lt_left (δ : ControlRadius) {a b : ℕ} (hab : a < b) :
    (sepShellPt δ (2 * a + 1)).1 + sepShellWidth δ (2 * a) / 4 <
      (sepShellPt δ (2 * b)).1 - sepShellWidth δ (2 * b) / 4 := by
  have hmono : ∀ i j : ℕ, i ≤ j →
      (sepShellPt δ i).1 - sepShellWidth δ i / 4 ≤
        (sepShellPt δ j).1 - sepShellWidth δ j / 4 := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hp := sepShellPt_succ δ k
      have hw := sepShellWidth_step_bounds δ k
      have hz := sepShellWidth_pos δ k
      linarith
  have hstep : 2 * a + 2 ≤ 2 * b := by omega
  have h1 := sepShellPt_succ δ (2 * a + 1)
  have hw1 := sepShellWidth_step_bounds δ (2 * a)
  have hw2 := sepShellWidth_step_bounds δ (2 * a + 1)
  have hwp := sepShellWidth_pos δ (2 * a)
  linarith [hmono (2 * a + 2) (2 * b) hstep]

lemma sepShellBand_endpoints (δ : ControlRadius) (m : ℕ) {z : HalfLine}
    (hz : z ∈ sepShellBand δ m) :
    (sepShellPt δ (2 * sepShellFirst m)).1 -
        sepShellWidth δ (2 * sepShellFirst m) / 4 < z.1 ∧
    z.1 < (sepShellPt δ (2 * sepShellLast m + 1)).1 +
        sepShellWidth δ (2 * sepShellLast m) / 4 := by
  unfold sepShellBand at hz
  unfold sepShellFirst sepShellLast
  split_ifs at hz with hm
  · simpa only [sepEvenBand, mem_ofPred_eq, hm, Nat.add_zero] using hz
  · have hmod : m % 2 = 1 := by omega
    have ha : 2 * (m / 2 + m % 2) = 2 * (m / 2) + 2 := by omega
    have hb : 2 * (m / 2 + m % 2) + 1 = 2 * (m / 2) + 3 := by omega
    rw [hb, ha]
    exact hz

/-- Two shell bands with no shared even working band are disjoint. In
particular, even/even distinct labels, and non-neighboring odd/odd labels,
need no geometric clearance proof. -/
lemma sepShellBand_disjoint_of_last_lt_first (δ : ControlRadius) {m n : ℕ}
    (h : sepShellLast m < sepShellFirst n) :
    Disjoint (sepShellBand δ m) (sepShellBand δ n) := by
  rw [Set.disjoint_left]
  intro z hm hn
  have h1 := (sepShellBand_endpoints δ m hm).2
  have h2 := (sepShellBand_endpoints δ n hn).1
  linarith [sepEvenBand_right_lt_left δ h]

section Assembly
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

lemma sepEnlargedNhd_subset_band
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) :
    sepEnlargedNhd OG N₀ G_W k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
  union_subset
    (small_set_subset_sepShellBand (hNsmall k) (hGW k (sepGropeAnchor_mem_carrier G_W k)))
    inter_subset_right

/-- Each enlarged neighborhood can meet only a finite set of grope labels.
An explicit (deliberately slightly oversized) radius-four window of shell
indices suffices. -/
theorem sepEnlargedNhd_finite_neighbors
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (k : OG.κ) :
    {l | (sepEnlargedNhd OG N₀ G_W k ∩ sepEnlargedNhd OG N₀ G_W l).Nonempty}.Finite := by
  let m := sepGropeShell OG k
  apply ((Finset.range (m + 5)).finite_toSet.biUnion fun n _ =>
    sepGropeShell_fiber_finite hGW hNlf n).subset
  rintro l ⟨x, hxk, hxl⟩
  let n := sepGropeShell OG l
  have hm := sepEnlargedNhd_subset_band hNsmall hGW k hxk
  have hn := sepEnlargedNhd_subset_band hNsmall hGW l hxl
  have hle : n < m + 5 := by
    by_contra h
    have hlt : sepShellLast m < sepShellFirst n := by
      unfold sepShellLast sepShellFirst
      omega
    exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out hlt) hm hn
  exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hle, rfl⟩

/-- Core separation and open-body avoidance automatically supply the
stronger core-plus-full-attaching-region separation required by V2. -/
theorem sepCoreBoundary_pair_of_core_pair
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hOpen : ∀ k i l, Disjoint
      ((C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hCore : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (C j.1 j.2).disc.core) (range (C j'.1 j'.2).disc.core))) :
    Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (C j.1 j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map)
        (range (C j'.1 j'.2).disc.core ∪ range (height2CapBoundary (G_W j'.1) j'.2).map)) := by
  have hb : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (height2CapBoundary (G_W j.1) j.2).map)
        (range (height2CapBoundary (G_W j'.1) j'.2).map)) := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    by_cases hkl : k = l
    · subst l
      exact height2CapBoundaries_pairwise (G_W k) (fun e => h (by cases e; rfl))
    · exact (hBody hkl).mono (height2CapBoundary_subset_body (G_W k) i)
        (height2CapBoundary_subset_body (G_W l) j)
  have hcb : ∀ j j' : Σ k, Height2CapIndex (G_W k), j ≠ j' →
      Disjoint (range (C j.1 j.2).disc.core)
        (range (height2CapBoundary (G_W j'.1) j'.2).map) := by
    intro j j' h
    rw [Set.disjoint_left]
    rintro x ⟨u, rfl⟩ hx
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hOpen j.1 j.2 j'.1)
        ⟨p, hu, rfl⟩ (height2CapBoundary_subset_body (G_W j'.1) j'.2 hx)
    · have he : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun hh => hu (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
      exact Set.disjoint_left.mp (hb h) ⟨q, ((C j.1 j.2).disc.agrees_boundary q).symm⟩ hx
  intro j j' h
  exact (Disjoint.union_right (hCore h) (hcb j j' h)).union_left
    (Disjoint.union_right (hcb j' j h.symm).symm (hb h))

/-- Local core disjointness on overlapping shell windows implies global
core disjointness; all far-away pairs are discharged by radial control. -/
theorem sepCore_pair_of_shell_neighbors
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hSub : ∀ k i, range (C k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k)
    (hNear : ∀ j j' : Σ k, Height2CapIndex (G_W k), j ≠ j' →
      sepShellFirst (sepGropeShell OG j.1) ≤ sepShellLast (sepGropeShell OG j'.1) →
      sepShellFirst (sepGropeShell OG j'.1) ≤ sepShellLast (sepGropeShell OG j.1) →
      Disjoint (range (C j.1 j.2).disc.core) (range (C j'.1 j'.2).disc.core)) :
    Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (C j.1 j.2).disc.core) (range (C j'.1 j'.2).disc.core)) := by
  intro j j' hne
  by_cases h1 : sepShellLast (sepGropeShell OG j.1) < sepShellFirst (sepGropeShell OG j'.1)
  · have hd := sepShellBand_disjoint_of_last_lt_first δ_out h1
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp hd
      (sepEnlargedNhd_subset_band hNsmall hGW j.1 (hSub j.1 j.2 ((C j.1 j.2).disc.range_core_subset hx)))
      (sepEnlargedNhd_subset_band hNsmall hGW j'.1 (hSub j'.1 j'.2 ((C j'.1 j'.2).disc.range_core_subset hy)))
  · by_cases h2 : sepShellLast (sepGropeShell OG j'.1) < sepShellFirst (sepGropeShell OG j.1)
    · have hd := sepShellBand_disjoint_of_last_lt_first δ_out h2
      rw [Set.disjoint_left]
      intro x hx hy
      exact Set.disjoint_left.mp hd
        (sepEnlargedNhd_subset_band hNsmall hGW j'.1 (hSub j'.1 j'.2 ((C j'.1 j'.2).disc.range_core_subset hy)))
        (sepEnlargedNhd_subset_band hNsmall hGW j.1 (hSub j.1 j.2 ((C j.1 j.2).disc.range_core_subset hx)))
    · exact hNear j j' hne (le_of_not_gt h2) (le_of_not_gt h1)

/-- Package the actual surgery output.  Only the open-base frames need to
be proved to lie in clean controlled bands; the entire attaching region
is handled automatically.  Pairwise core disjointness need only be
checked within overlapping shell windows. -/
theorem sepBalancedCaps_of_local_surgery
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hNdisj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNouter : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hNother : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hBand : ∀ k i, (C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
      ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))
    (hExt : ∀ k i, (C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
      ⊆ OG.obstacleWExtᶜ)
    (hOpen : ∀ k i l, Disjoint
      ((C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual : ∀ k i l, Disjoint
      ((C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range (Q.dual l).framing))
    (hNear : ∀ j j' : Σ k, Height2CapIndex (G_W k), j ≠ j' →
      sepShellFirst (sepGropeShell OG j.1) ≤ sepShellLast (sepGropeShell OG j'.1) →
      sepShellFirst (sepGropeShell OG j'.1) ≤ sepShellLast (sepGropeShell OG j.1) →
      Disjoint (range (C j.1 j.2).disc.core) (range (C j'.1 j'.2).disc.core))
    (hSign : ∀ k i (u v : ClosedD2), u ≠ v → (C k i).disc.core u = (C k i).disc.core v →
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (C k i).disc) (discCoreMap4D (C k i).disc) u.1 v.1 ≠ 0)
    (hFin : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (C k i).disc.core p.1 = (C k i).disc.core p.2}.Finite)
    (hTriple : ∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C k i).disc.core x = (C k i).disc.core y → (C k i).disc.core x ≠ (C k i).disc.core z)
    (hBal : ∀ k i, discSelfInterSignSum P.orient (C k i).disc = 0) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  obtain ⟨hsup, hdisj, houter, hother, hsmall, hlf, hint⟩ :=
    sepEnlargedNhd_axioms hNdisj hNsmall hGW hNouter hNother hInner hNlf
  have hcapClean (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      (C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        sepCleanOpen OG G_W k ∩ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := by
    intro x hx
    refine ⟨⟨hExt k i hx, ?_⟩, hBand k i hx⟩
    rintro h
    obtain ⟨l, hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hOpen k i l.1) hx hl
  have hsplit (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      range (C k i).disc.framing ⊆
        ((C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          range (height2CapBoundary (G_W k) i).map := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Or.inl ⟨p,hp,rfl⟩
    · have he : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun hh => hp (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
      exact Or.inr ⟨q,((C k i).disc.agrees_boundary q).symm⟩
  have hsub (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      range (C k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k :=
    (hsplit k i).trans (union_subset ((hcapClean k i).trans subset_union_right)
      ((height2CapBoundary_subset_body (G_W k) i).trans
        ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
          ((hGW k).trans (hsup k)))))
  have hBdDual (k : OG.κ) (i : Height2CapIndex (G_W k)) (l : OG.κ) :
      Disjoint (range (height2CapBoundary (G_W k) i).map) (range (Q.dual l).framing) := by
    by_cases hkl : k = l
    · subst l
      rcases i with ⟨j,a⟩
      cases j with
      | inl j =>
        exact ((Q.dual_higherA_clear k j).symm).mono_left
          (height2CapBoundary_subset_branch (G_W k) ⟨Sum.inl j,a⟩)
      | inr j =>
        exact ((Q.dual_higherB_clear k j).symm).mono_left
          (height2CapBoundary_subset_branch (G_W k) ⟨Sum.inr j,a⟩)
    · exact ((Q.dual_foreign_body_clear l k (Ne.symm hkl)).symm).mono_left
        (height2CapBoundary_subset_body (G_W k) i)
  exact ⟨{
    N_sep_sup := hsup
    N_sep_disj := hdisj
    N_sep_outer := houter
    N_sep_other := hother
    N_sep_small := hsmall
    N_sep_lf := hlf
    cap := C
    cap_sub := hsub
    cap_open_int := fun k i => (hcapClean k i).trans (hint k)
    cap_open_ext := hExt
    cap_open_body := hOpen
    cap_foreign_body := fun k i l h => ((hOpen k i l).union_left
      ((hBody h).mono_left (height2CapBoundary_subset_body (G_W k) i))).mono_left (hsplit k i)
    cap_dual := fun k i l => ((hDual k i l).union_left (hBdDual k i l)).mono_left (hsplit k i)
    coreBoundary_pair := sepCoreBoundary_pair_of_core_pair C hBody hOpen
      (sepCore_pair_of_shell_neighbors hNsmall hGW C hsub hNear)
    cap_sign := hSign
    cap_finite := hFin
    cap_no_triple := hTriple
    cap_balance := hBal }⟩


end Assembly
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepEnlargedNhd_finite_neighbors
#print axioms Poincare4DModern.Core.sepCoreBoundary_pair_of_core_pair
#print axioms Poincare4DModern.Core.sepCore_pair_of_shell_neighbors

#print axioms Poincare4DModern.Core.sepBalancedCaps_of_local_surgery
