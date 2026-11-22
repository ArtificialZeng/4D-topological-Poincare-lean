import ActualRimModelQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Filter
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualDesignComplement (standardEnds)
open ActualDepthDesign (stdPath stdTubes continuous_stdPath disjoint_stdPath)
open ActualDesignComponents (componentRel std_nested_tubes std_child_interior endRel_iff_componentRel)
open ActualDesignDecomposition (endRel)
open ActualSignedRamifiedDesignBridge (Parameters)
open CassonGeometricControl (End parent)

abbrev StandardFrontier (T : LevelTree) := Quot (componentRel (standardEnds T))

def signedTube (T : LevelTree) (b : End T) (n : ℕ) : Set Parameters :=
  range (stdPath T n (b.val n))

def signedFrontierNeighborhood (T : LevelTree) (b : End T) (n : ℕ) : Set (StandardFrontier T) :=
  Quot.mk (componentRel (standardEnds T)) '' interior (signedTube T b n)

theorem signedTube_succ_interior (T : LevelTree) (b : End T) (n : ℕ) :
    signedTube T b (n+1) ⊆ interior (signedTube T b n) := by
  have h := std_child_interior T n (b.val (n+1))
  have hparent : (T.children n (b.val (n+1))).1 = b.val n := b.property n
  rw [hparent] at h
  exact h

private theorem endRel_of_eqvGen (T : LevelTree) {x y : Parameters}
    (h : Relation.EqvGen (componentRel (standardEnds T)) x y) :
    endRel (standardEnds T) (fun n v => range (stdPath T n v)) x y := by
  induction h with
  | rel a b h => exact (endRel_iff_componentRel (std_nested_tubes T) a b).mpr h
  | refl a => exact Or.inl rfl
  | symm a b _ h =>
    rcases h with rfl | ⟨ha,hb,h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb,ha,fun n w => (h n w).symm⟩
  | trans a b c _ _ h₁ h₂ =>
    rcases h₁ with rfl | ⟨ha,hb,hab⟩
    · exact h₂
    rcases h₂ with rfl | ⟨_,hc,hbc⟩
    · exact Or.inr ⟨ha,hb,hab⟩
    · exact Or.inr ⟨ha,hc,fun n w => (hab n w).trans (hbc n w)⟩

private theorem end_mem_signedTube_interior {T : LevelTree} {b : End T} {n : ℕ} {x : Parameters}
    (hx : x ∈ standardEnds T) (ht : x ∈ signedTube T b n) : x ∈ interior (signedTube T b n) := by
  have hx' : x ∈ stdTubes T (n+1) := mem_iInter.mp hx (n+1)
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx'
  have hi := std_child_interior T n w hw
  have he : (T.children n w).1 = b.val n := by
    by_contra hne
    exact disjoint_left.mp (disjoint_stdPath T n hne) (interior_subset hi) ht
  rwa [he] at hi

theorem preimage_signedFrontierNeighborhood (T : LevelTree) (b : End T) (n : ℕ) :
    Quot.mk (componentRel (standardEnds T)) ⁻¹' signedFrontierNeighborhood T b n =
      interior (signedTube T b n) := by
  ext x
  constructor
  · rintro ⟨a,ha,he⟩
    rcases endRel_of_eqvGen T (Quot.eqvGen_exact he) with rfl | ⟨_,hx,h⟩
    · exact ha
    · exact end_mem_signedTube_interior hx ((h n (b.val n)).mp (interior_subset ha))
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem isOpen_signedFrontierNeighborhood (T : LevelTree) (b : End T) (n : ℕ) :
    IsOpen (signedFrontierNeighborhood T b n) := by
  apply (isQuotientMap_quot_mk (r := componentRel (standardEnds T))).isCoinducing.isOpen_preimage.mp
  rw [preimage_signedFrontierNeighborhood]
  exact isOpen_interior

theorem mem_signedFrontierNeighborhood {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ d, a ∈ signedTube T b d) (n : ℕ) :
    Quot.mk (componentRel (standardEnds T)) a ∈ signedFrontierNeighborhood T b n :=
  ⟨a,signedTube_succ_interior T b n (ha (n+1)),rfl⟩

/-- The fiber over the original marked branch point is exactly the
intersection of the whole signed tubes at its original addresses. -/
theorem standardEnd_fiber_eq {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ n, a ∈ signedTube T b n) :
    {x | Quot.mk (componentRel (standardEnds T)) x = Quot.mk (componentRel (standardEnds T)) a} =
      ⋂ n, signedTube T b n := by
  ext x
  constructor
  · intro he
    rcases endRel_of_eqvGen T (Quot.eqvGen_exact he) with h | ⟨_,_,h⟩
    · exact mem_iInter.mpr (fun n => h.symm ▸ ha n)
    · exact mem_iInter.mpr (fun n => (h n (b.val n)).mpr (ha n))
  · intro hx
    have hE (z : Parameters) (hz : ∀ n, z ∈ signedTube T b n) : z ∈ standardEnds T :=
      mem_iInter.mpr fun n => mem_iUnion.mpr ⟨b.val n,hz n⟩
    have hread (z : Parameters) (hz : ∀ n, z ∈ signedTube T b n) (n : ℕ) (v : Vertex T n) :
        z ∈ range (stdPath T n v) ↔ v = b.val n := by
      constructor
      · intro h
        by_contra hne
        exact disjoint_left.mp (disjoint_stdPath T n hne) h (hz n)
      · rintro rfl
        exact hz n
    change Quot.mk (componentRel (standardEnds T)) x = Quot.mk (componentRel (standardEnds T)) a
    apply Quot.sound
    apply (endRel_iff_componentRel (std_nested_tubes T) x a).mp
    exact Or.inr ⟨hE x (mem_iInter.mp hx),hE a ha,
      fun n v => (hread x (mem_iInter.mp hx) n v).trans (hread a ha n v).symm⟩

/-- Arbitrarily small quotient neighborhoods actually contain a whole
tube interior of the same marked branch, without shrinking its fiber. -/
theorem signedFrontierNeighborhood_cofinal {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ d, a ∈ signedTube T b d) {U : Set (StandardFrontier T)} (hU : IsOpen U)
    (hp : Quot.mk (componentRel (standardEnds T)) a ∈ U) :
    ∃ n, signedFrontierNeighborhood T b n ⊆ U := by
  let A : Set Parameters := Quot.mk (componentRel (standardEnds T)) ⁻¹' U
  have hA : IsOpen A := hU.preimage continuous_quot_mk
  have hsub : (⋂ n, signedTube T b n) ⊆ A := by
    rw [← standardEnd_fiber_eq ha]
    intro x hx
    change Quot.mk (componentRel (standardEnds T)) x ∈ U
    rw [hx]
    exact hp
  have hc (n : ℕ) : IsCompact (signedTube T b n) := isCompact_range (continuous_stdPath T n _)
  have hanti : Antitone (signedTube T b) :=
    antitone_nat_of_succ_le fun n => (signedTube_succ_interior T b n).trans interior_subset
  obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact' (V := signedTube T b)
    (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩) hc
    (fun n => (hc n).isClosed) (hA.mem_nhdsSet.mpr hsub)
  refine ⟨n, ?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hz
  exact hn (interior_subset hx)

end Poincare4D.ActualFrontier
