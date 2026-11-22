import I4SFiniteControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace Poincare4D.H1.Handle.I4S
open Path.Homotopic.Quotient

variable {A : Type*} [TopologicalSpace A]

/-- Compact clipping leaves finitely many entrance components in the side.
Representatives reduce the endpoint quantifiers to finitely many pairs. -/
theorem uniform_compact_side_paths {K S : Set A} {B : ℕ → Set A}
    [LocallyPathConnectedSpace (K ∩ S : Set A)] [CompactSpace (K ∩ S : Set A)]
    (hMono : Monotone B) (hCatch : ∀ C : Set A, IsCompact C → ∃ b, C ⊆ B b)
    {b₀ : ℕ} (hK : K ⊆ B b₀)
    (hRel : ∀ {a b : K}, ∀ (ha : a.val ∈ S) (hb : b.val ∈ S) (p : Path a b),
      ∃ δ : Path (⟨a.val,ha⟩ : S) ⟨b.val,hb⟩,
        (p.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val))
    (hFg : ∀ x : K, ∃ g : Finset (FundamentalGroup K x),
      Subgroup.closure (g : Set (FundamentalGroup K x)) = ⊤) :
    ∃ b, ∃ hb : b₀ ≤ b, ∀ (x y : K) (hx : x.val ∈ S) (hy : y.val ∈ S) (p : Path x y),
      SidePaths S K (B b) (hK.trans (hMono hb)) hx hy p := by
  classical
  let L := K ∩ S
  let C := ConnectedComponents L
  letI : Finite C := finite_components_of_compact L
  letI : Fintype C := Fintype.ofFinite C
  have hPick (c : C) : ∃ z : L, ConnectedComponents.mk z = c := Quot.exists_rep c
  choose a ha using hPick
  let f : C(L,K) := subMap inter_subset_left
  have hbound (ij : C × C) : ∃ b, ∃ hb : b₀ ≤ b, ∀ p : Path (f (a ij.1)) (f (a ij.2)),
      SidePaths S K (B b) (hK.trans (hMono hb)) (a ij.1).property.2 (a ij.2).property.2 p := by
    by_cases h : Nonempty (Path (f (a ij.1)) (f (a ij.2)))
    · obtain ⟨q⟩ := h
      obtain ⟨g,hg⟩ := hFg (f (a ij.1))
      exact uniform_fixed_endpoints hMono hCatch hK (a ij.1).property.2
        (a ij.2).property.2 q hRel g hg
    · exact ⟨b₀,le_rfl,fun p => (h ⟨p⟩).elim⟩
  choose j hj hJ using hbound
  let b := max b₀ (Finset.univ.sup j)
  have hb : b₀ ≤ b := le_max_left _ _
  have hle (ij : C × C) : j ij ≤ b :=
    (Finset.le_sup (f := j) (Finset.mem_univ ij)).trans (le_max_right _ _)
  let hKB : K ⊆ B b := hK.trans (hMono hb)
  refine ⟨b,hb,?_⟩
  intro x y hx hy p
  let xl : L := ⟨x.val,x.property,hx⟩
  let yl : L := ⟨y.val,y.property,hy⟩
  let i : C := ConnectedComponents.mk xl
  let k : C := ConnectedComponents.mk yl
  let ax := a i
  let ay := a k
  have hax : Joined ax xl :=
    (connectedComponent_eq_iff_joined _ _).mp (ConnectedComponents.coe_eq_coe.mp (ha i))
  have hay : Joined yl ay :=
    (connectedComponent_eq_iff_joined _ _).mp (ConnectedComponents.coe_eq_coe.mp (ha k).symm)
  obtain ⟨α⟩ := hax
  obtain ⟨β⟩ := hay
  let P := (α.map f.continuous).trans (p.trans (β.map f.continuous))
  obtain ⟨δ,hδ⟩ := hJ (i,k) P
  obtain ⟨δ',hδ'⟩ := confined_side_path_mono (S := S) (K := K)
    (hK.trans (hMono (hj (i,k)))) (hMono (hle (i,k)))
    (hx := ax.property.2) (hy := ay.property.2) P δ hδ
  let hS : L ⊆ S ∩ B b := fun _ z => ⟨z.2,hKB z.1⟩
  let U := subMap hS
  let V := subMap hKB
  let W := subMap (inter_subset_right : S ∩ B b ⊆ B b)
  let αS := α.map U.continuous
  let βS := β.map U.continuous
  let αB := αS.map W.continuous
  let βB := βS.map W.continuous
  refine ⟨αS.symm.trans (δ'.trans βS.symm), Path.Homotopic.Quotient.eq.mp ?_⟩
  have he : pmk (P.map V.continuous) =
      (pmk αB).trans ((pmk (p.map V.continuous)).trans (pmk βB)) := by
    rw [show P = (α.map f.continuous).trans (p.trans (β.map f.continuous)) from rfl,
      Path.map_trans, Path.map_trans] <;> rfl
  have hq : pmk (P.map V.continuous) = pmk (δ'.map W.continuous) :=
    Path.Homotopic.Quotient.eq.mpr hδ'
  rw [he] at hq
  have hleft : (pmk αB).symm.trans
      ((pmk αB).trans ((pmk (p.map V.continuous)).trans (pmk βB))) =
      (pmk (p.map V.continuous)).trans (pmk βB) := by
    rw [← trans_assoc, symm_trans, refl_trans]
  have hright : ((pmk (p.map V.continuous)).trans (pmk βB)).trans (pmk βB).symm =
      pmk (p.map V.continuous) := by
    rw [trans_assoc, trans_symm, trans_refl]
  have hh := congrArg (fun q => ((pmk αB).symm.trans q).trans (pmk βB).symm) hq
  rw [hleft,hright,trans_assoc] at hh
  change pmk (p.map V.continuous) = pmk ((αS.symm.trans (δ'.trans βS.symm)).map W.continuous)
  rw [Path.map_trans,Path.map_trans]
  exact hh

/-- Finite generation on the connected component suffices for the based
group in an arbitrary compact space. The inclusion is surjective on loops. -/
theorem fg_of_connected_component {X : Type*} [TopologicalSpace X] (x : X)
    (s : Finset (FundamentalGroup (connectedComponent x) ⟨x,mem_connectedComponent⟩))
    (hs : Subgroup.closure
      (s : Set (FundamentalGroup (connectedComponent x) ⟨x,mem_connectedComponent⟩)) = ⊤) :
    ∃ t : Finset (FundamentalGroup X x), Subgroup.closure (t : Set (FundamentalGroup X x)) = ⊤ := by
  classical
  let F := subVal (connectedComponent x)
  let f : FundamentalGroup (connectedComponent x) ⟨x,mem_connectedComponent⟩ →* FundamentalGroup X x :=
    FundamentalGroup.map F ⟨x,mem_connectedComponent⟩
  have hsur : Surjective f := by
    intro g
    obtain ⟨p,hp⟩ := Quotient.exists_rep g.toPath
    let p' := restrictPath p (path_in_connectedComponent p)
      (hx := mem_connectedComponent) (hy := mem_connectedComponent)
    refine ⟨FundamentalGroup.fromPath (pmk p'), ?_⟩
    exact congrArg FundamentalGroup.fromPath hp
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective f hsur]

end Poincare4D.H1.Handle.I4S
