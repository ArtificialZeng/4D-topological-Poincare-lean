import I3CPlanarArcCap

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology

private theorem connected_piece_in_unique_closed_side {K R S P : Set (Disk 2)}
    (hK : IsPreconnected K) (hR : IsClosed R) (hS : IsClosed S)
    (hCover : K ⊆ R ∪ S) (hInter : R ∩ S = P) (hAvoid : Disjoint K P)
    (hHit : (K ∩ R).Nonempty) : K ⊆ R := by
  obtain ⟨x,hxK,hxR⟩ := hHit
  have hsub : K ⊆ Sᶜ ∪ Rᶜ := by
    intro y hy
    by_cases hyR : y ∈ R
    · exact Or.inl fun hyS => disjoint_left.mp hAvoid hy (hInter ▸ ⟨hyR,hyS⟩)
    · exact Or.inr hyR
  intro y hy
  by_contra hyR
  have hxS : x ∉ S := fun h => disjoint_left.mp hAvoid hxK (hInter ▸ ⟨hxR,h⟩)
  obtain ⟨z,hzK,hzS,hzR⟩ :=
    hK Sᶜ Rᶜ hS.isOpen_compl hR.isOpen_compl hsub ⟨x,hxK,hxS⟩ ⟨y,hy,hyR⟩
  exact (hCover hzK).elim hzR hzS

private theorem UpperCutArc.curve_in_disk {edge : unitInterval → Disk 2}
    (C : UpperCutArc edge) (hCircle : ∀ t, edge t ∈ cutCircle) :
    range C.curve ⊆ cutDisk := by
  rintro _ ⟨t,rfl⟩
  by_cases h₀ : t = 0
  · subst t
    rw [C.curve.source]
    exact sphere_subset_closedBall (hCircle C.left)
  by_cases h₁ : t = 1
  · subst t
    rw [C.curve.target]
    exact sphere_subset_closedBall (hCircle C.right)
  exact ball_subset_closedBall (C.inside t h₀ h₁)

/-- The arc with shortest upper interval cuts off a cap containing no other
contour. A disjoint arc touching that cap would have both endpoints on
its upper edge and a strictly shorter upper interval. -/
theorem innermost_upper_arc_cap {edge : unitInterval → Disk 2} (he : IsEmbedding edge)
    (hCircle : ∀ t, edge t ∈ cutCircle) {k : ℕ} (hk : 0 < k)
    (C : Fin k → UpperCutArc edge)
    (hSep : Pairwise fun i j => Disjoint (range (C i).curve) (range (C j).curve)) :
    ∃ (i : Fin k) (R : Set (Disk 2)), IsCompact R ∧ R ⊆ cutDisk ∧
      frontier R = range (C i).curve ∪ (C i).wall ∧
      Disjoint (interior R) (⋃ j, range (C j).curve) ∧
      ∀ t ∈ Ioo (C i).left (C i).right, edge t ∉ ⋃ j, range (C j).curve := by
  classical
  let span (j : Fin k) := (C j).right.val-(C j).left.val
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ span
    (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,Finset.mem_univ _⟩)
  obtain ⟨R,S,hR,hS,hCover,hInter,hTrace,hFr⟩ := upper_crosscut_cap he hCircle (C i)
  have hRD : R ⊆ cutDisk := hCover ▸ subset_union_left
  have hOther (j : Fin k) (hji : j ≠ i) : Disjoint (range (C j).curve) R := by
    apply disjoint_left.mpr
    intro z hz hZR
    have hSub := connected_piece_in_unique_closed_side
      ((isConnected_range (C j).curve.continuous).2) hR.isClosed hS
      (hCover.symm ▸ (C j).curve_in_disk hCircle) hInter (hSep hji) ⟨z,hz,hZR⟩
    have hl : edge (C j).left ∈ R ∩ cutCircle :=
      ⟨hSub ⟨0,(C j).curve.source⟩,hCircle _⟩
    have hr : edge (C j).right ∈ R ∩ cutCircle :=
      ⟨hSub ⟨1,(C j).curve.target⟩,hCircle _⟩
    rw [hTrace] at hl hr
    obtain ⟨a,ha,he₁⟩ := hl
    obtain ⟨d,hd,he₂⟩ := hr
    rw [he.injective he₁] at ha
    rw [he.injective he₂] at hd
    have hne : (C j).left ≠ (C i).left := by
      intro h
      exact disjoint_left.mp (hSep hji) ⟨0,(C j).curve.source⟩
        ⟨0,(C i).curve.source.trans (congrArg edge h).symm⟩
    have hlt : (C i).left.val < (C j).left.val := lt_of_le_of_ne ha.1 (fun e => hne (Subtype.ext e.symm))
    have hle : (C j).right.val ≤ (C i).right.val := hd.2
    have hmin := hi j (Finset.mem_univ j)
    change (C i).right.val-(C i).left.val ≤ (C j).right.val-(C j).left.val at hmin
    linarith
  refine ⟨i,R,hR,hRD,hFr,?_,?_⟩
  · rw [disjoint_left]
    intro z hz hzLevel
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzLevel
    by_cases h : j = i
    · subst j
      have hf : z ∈ frontier R := hFr ▸ Or.inl hj
      exact hf.2 hz
    · exact disjoint_left.mp (hOther j h) hj (interior_subset hz)
  · intro t ht hLevel
    obtain ⟨j,hj⟩ := mem_iUnion.mp hLevel
    by_cases h : j = i
    · subst j
      obtain ⟨u,hu⟩ := hj
      by_cases h₀ : u = 0
      · subst u
        rw [(C i).curve.source] at hu
        exact ht.1.ne (he.injective hu)
      by_cases h₁ : u = 1
      · subst u
        rw [(C i).curve.target] at hu
        exact ht.2.ne (he.injective hu).symm
      have hIn := (C i).inside u h₀ h₁
      rw [hu,mem_ball_zero_iff] at hIn
      exact hIn.ne (mem_sphere_zero_iff_norm.mp (hCircle t))
    · have hWall : edge t ∈ (C i).wall := ⟨t,Ioo_subset_Icc_self ht,rfl⟩
      rw [← hTrace] at hWall
      exact disjoint_left.mp (hOther j h) hj hWall.1

end Poincare4D.H1.Handle.I3C
