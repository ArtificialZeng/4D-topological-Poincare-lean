import BoundaryWhitneyMove

/-! Simultaneous weak Whitney cancellation on disjoint source patches. The
Whitney disks and their ambient images need not be disjoint: the auxiliary map
may be singular, and the gluing takes place on its source. Every boundary datum
is consumed by the constructed singular Whitney operation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.FiniteWhitneyCancellation
open Set Filter Metric Topology
open BoundaryWhitneyMove SingularWhitneyMove

variable {X M ι : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]

/-- Explicit boundary-normal data for one pair, before performing any move.
These are geometric hypotheses, not an encoded homotopy or endpoint claim. -/
structure BoundaryData (S : Set M) (f : C(X,M)) where
  η : ℝ
  positive : 0 < η
  U : Set (Base η)
  open_U : IsOpen U
  contains_boundary : boundaryRegion η ⊆ U
  disk : C(Base η,M)
  collar : C(U × ball (0 : ℂ) (2*η),M)
  zero : ∀ p : U, collar (p,⟨0,mem_ball_self (mul_pos (by norm_num) positive)⟩) = disk p.val
  stationary : ∀ p : U, ∀ z, collar (p,z) ∈ S ↔ p.val ∈ fixedArc η ∧ z.val.re = 0
  interior : ∀ p, p ∉ U → disk p ∉ S
  patch : Patch η → X
  open_patch : IsOpenEmbedding patch
  moving : ∀ y : Patch η, f (patch y) = collar
    (⟨basePoint positive ⟨y.val,y.property.2⟩,contains_boundary (patch_base_mem positive y)⟩,
      normalPoint positive ⟨y.val,y.property.2⟩)

theorem BoundaryData.exists_move {S : Set M} {f : C(X,M)} (d : BoundaryData S f) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ range d.patch ∧ ∃ G : C(ℝ × X,M),
      (∀ t x, t ≤ 0 → G (t,x) = f x) ∧
      (∀ t x, x ∉ C → G (t,x) = f x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
      ∀ x, G (1,x) ∈ S ↔ x ∉ range d.patch ∧ f x ∈ S :=
  exists_move_from_boundary_data d.positive d.open_U d.contains_boundary S d.disk d.collar
    d.zero d.stationary d.interior f d.open_patch d.moving

theorem exists_finite_moves [Finite ι] (S : Set M) (f : C(X,M))
    (d : ι → BoundaryData S f)
    (hdisjoint : Pairwise (fun i k => Disjoint (range (d i).patch) (range (d k).patch))) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ ⋃ i, range (d i).patch ∧ ∃ G : C(ℝ × X,M),
      (∀ t x, t ≤ 0 → G (t,x) = f x) ∧
      (∀ t x, x ∉ C → G (t,x) = f x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = G (1,x)) ∧
      ∀ x, G (1,x) ∈ S ↔ (∀ i, x ∉ range (d i).patch) ∧ f x ∈ S := by
  classical
  choose C hC hCU G hzero hfix hone hpre using fun i => (d i).exists_move
  let total : ℝ × X → M := fun p => if h : ∃ i, p.2 ∈ range (d i).patch
    then G h.choose (p.1,p.2) else f p.2
  have hlocal (t : ℝ) (x : X) (i : ι) (hx : x ∈ range (d i).patch) :
      total (t,x) = G i (t,x) := by
    dsimp only [total]
    have h : ∃ k, x ∈ range (d k).patch := ⟨i,hx⟩
    rw [dite_eq_left h]
    have he : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisjoint hne) h.choose_spec hx
    rw [he]
  have houtside (t : ℝ) (x : X) (hx : x ∉ ⋃ i, C i) : total (t,x) = f x := by
    dsimp only [total]
    split_ifs with h
    · exact hfix h.choose t x (fun hc => hx (mem_iUnion.mpr ⟨h.choose,hc⟩))
    · rfl
  have hcompact : IsCompact (⋃ i, C i) := isCompact_iUnion hC
  have hsubset : (⋃ i, C i) ⊆ ⋃ i, range (d i).patch := iUnion_mono hCU
  have hcont : Continuous total := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,x⟩
    by_cases hx : ∃ i, x ∈ range (d i).patch
    · obtain ⟨i,hi⟩ := hx
      apply (G i).continuous.continuousAt.congr_of_eventuallyEq
      filter_upwards [((d i).open_patch.isOpen_range.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' range (d i).patch from hi)] with p hp
      exact hlocal p.1 p.2 i hp
    · have hxC : x ∉ ⋃ i, C i := by
        intro hc
        exact hx (mem_iUnion.mp (hsubset hc))
      apply (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      filter_upwards [(hcompact.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' (⋃ i, C i)ᶜ from hxC)] with p hp
      exact houtside p.1 p.2 hp
  refine ⟨⋃ i, C i,hcompact,hsubset,⟨total,hcont⟩,?_,houtside,?_,?_⟩
  · intro t x ht
    change total (t,x) = _
    by_cases hx : ∃ i, x ∈ range (d i).patch
    · obtain ⟨i,hi⟩ := hx
      rw [hlocal t x i hi,hzero i t x ht]
    · dsimp only [total]
      rw [dite_eq_right hx]
  · intro t x ht
    change total (t,x) = total (1,x)
    by_cases hx : ∃ i, x ∈ range (d i).patch
    · obtain ⟨i,hi⟩ := hx
      rw [hlocal t x i hi,hlocal 1 x i hi,hone i t x ht]
    · dsimp only [total]
      rw [dite_eq_right hx,dite_eq_right hx]
  · intro x
    change total (1,x) ∈ S ↔ _
    by_cases hx : ∃ i, x ∈ range (d i).patch
    · obtain ⟨i,hi⟩ := hx
      rw [hlocal 1 x i hi]
      exact iff_of_false (fun h => ((hpre i x).mp h).1 hi) (fun h => h.1 i hi)
    · have hn : ∀ i, x ∉ range (d i).patch := fun i hi => hx ⟨i,hi⟩
      dsimp only [total]
      rw [dite_eq_right hx]
      exact (and_iff_right hn).symm

/-- A finite set of cleared weak Whitney disks leaves the single retained
intersection, with an actual homotopy fixed on an arbitrary protected set.
In the geometric-dual application this set is the whole normal disk patch. -/
theorem exists_single_intersection [Finite ι] (S : Set M) (f : C(X,M))
    (d : ι → BoundaryData S f)
    (hdisjoint : Pairwise (fun i k => Disjoint (range (d i).patch) (range (d k).patch)))
    (p : X) (hlast : ∀ x, ((∀ i, x ∉ range (d i).patch) ∧ f x ∈ S) ↔ x = p)
    (A : Set X) (hprotected : ∀ x ∈ A, ∀ i, x ∉ range (d i).patch) :
    ∃ g : C(X,M), Nonempty (f.HomotopyRel g A) ∧
      (∀ x, g x ∈ S ↔ x = p) ∧ ∀ x ∈ A, g x = f x := by
  obtain ⟨C,_,hC,G,hzero,hfix,_,hpre⟩ := exists_finite_moves S f d hdisjoint
  let g : C(X,M) := G.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hprotected' (t : ℝ) (x : X) (hx : x ∈ A) : G (t,x) = f x := by
    apply hfix t x
    intro hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hC hc)
    exact hprotected x hx i hi
  let H : f.HomotopyRel g A :=
    { toFun := fun q => G (q.1.val,q.2)
      continuous_toFun := G.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => hzero 0 x le_rfl
      map_one_left := fun _ => rfl
      prop' := fun t x hx => hprotected' t.val x hx }
  refine ⟨g,⟨H⟩,?_,?_⟩
  · intro x
    exact (hpre x).trans (hlast x)
  · intro x hx
    exact hprotected' 1 x hx

end Poincare4D.CoreReembedding.FiniteWhitneyCancellation
