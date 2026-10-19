import DesignSubtree
import DesignAmbientEquivalence
import BoxChartShrinking

/-!
# Lemma 8.1 at the plane disk of every torus of a design (successor named by CL-003-DESIGNSUBTREE)

Freedman 1982, Lemma 8.1 (p. 427): the projection is approximated by maps that agree with it on the threading disk
`d` and near `∂d`; the shrinking homeomorphisms are "an unclasping (away from `d`) followed by an ambient isotopy
which may be taken to be the identity near `d`". For a design tree `D` in a root chart `e`, a depth `k` and a torus
`a : D.N k`, with `d = D.disk e k a = ((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)`:

* `shrinksInside_rel_disk : ShrinksInside (fun i => D.stage e (k + i)) (D.disk e k a)`. The subtree shrinking
  `shrinksInside_rel_sub` of each depth-`k` torus is glued over the pairwise disjoint depth-`k` tori
  (`exists_homeomorph_of_pairwise_disjoint_supports`). The stage index is the maximum over these finitely many
  tori, and each component stays inside one torus (`connectedComponentIn_stage`);
* `diskBoundary_disjoint_stage`: the boundary circle of `d` avoids `D.stage e (k + 1)`. It lies in the frontier of
  the torus `a`, while the depth-one subtree stage lies in its interior;
* `lemma81_disk`: on the compact core, the actual design quotient map is approximated by homeomorphisms agreeing
  with it on `d` and on an open neighbourhood of `∂d`;
* `exists_ambient_homeomorph_disk`: on all of `X`, by homeomorphisms `X ≃ₜ D.DesignQuot e he` that equal the map
  off the core and on `d`.

Not claimed: the disjoint threading-disk family (proposal `8973c9a0`, item 4), nullity, flatness of the images,
the rest of Step 2, Theorem 8.1, Casson-handle identification, DET, the main theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

/-- A defining sequence shifted by a fixed depth. -/
theorem DefiningSequenceData.shiftAdd {X Y : Type*} [MetricSpace X] [MetricSpace Y] {π : X → Y}
    {T : ℕ → Set X} (hT : DefiningSequenceData π T) (hnest : ∀ i, T (i + 1) ⊆ T i) (k : ℕ) :
    DefiningSequenceData π (fun i => T (k + i)) where
  fibre_subset i x hx := hT.fibre_subset (k + i) x hx
  singleton_of_notMem i x hx := hT.singleton_of_notMem (k + i) x hx
  small ε hε := by
    have hanti : Antitone T := antitone_nat_of_succ_le hnest
    obtain ⟨i, hi⟩ := hT.small ε hε
    exact ⟨i, fun x hx x' hx' => hi x (hanti (Nat.le_add_left i k) hx) x'
      (connectedComponentIn_mono x (hanti (Nat.le_add_left i k)) hx')⟩

namespace Whitehead.DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

/-- The plane disk of the torus `a` of depth `k`. -/
def disk (k : ℕ) (a : D.N k) : Set X := ((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)

/-- The boundary circle of the plane disk of the torus `a`. -/
def diskBoundary (k : ℕ) (a : D.N k) : Set X := ((D.χ k a).trans e) '' (relPlane ∩ {p : Ambient | ‖p.2‖ = 2})

theorem disk_subset_torus (k : ℕ) (a : D.N k) : D.disk e k a ⊆ D.torus e k a :=
  image_mono inter_subset_right

theorem stage_add_subset (k i : ℕ) : D.stage e (k + i) ⊆ D.stage e k :=
  antitone_nat_of_succ_le (D.stage_succ_subset e) (Nat.le_add_right k i)

include he

/-- **Lemma 8.1 for the disk of any torus, shrinking form**: the stages from depth `k` on shrink inside each other
by homeomorphisms of `X` fixing the plane disk of `a`. -/
theorem shrinksInside_rel_disk (k : ℕ) (a : D.N k) :
    ShrinksInside (fun i => D.stage e (k + i)) (D.disk e k a) := by
  classical
  intro i ε hε
  choose j h hA hsupp hcomp hsmall using fun b : D.N k => D.shrinksInside_rel_sub e he k b i ε hε
  have hmaps : ∀ b, ∀ x ∈ D.torus e k b, h b x ∈ D.torus e k b := fun b x hx => by
    by_cases hxi : x ∈ D.stage e (k + i) ∩ D.torus e k b
    · exact (connectedComponentIn_subset _ _ (hcomp b x hxi)).2
    · rw [hsupp b x hxi]
      exact hx
  have hid : ∀ b, ∀ x, x ∉ D.torus e k b → h b x = x := fun b x hx =>
    hsupp b x fun hx' => hx hx'.2
  let σ : Fin (Fintype.card (D.N k)) ≃ D.N k := (Fintype.equivFin (D.N k)).symm
  obtain ⟨G, hG, hG0⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun m => D.torus e k (σ m))
    (fun m => h (σ m)) (fun m m' hmm' => D.torus_disjoint e he k (σ.injective.ne hmm'))
    (fun m => hmaps (σ m)) (fun m => hid (σ m))
  have hGb : ∀ b, ∀ x ∈ D.torus e k b, G x = h b x := fun b x hx => by
    have hx' : x ∈ D.torus e k (σ (σ.symm b)) := by rwa [Equiv.apply_symm_apply]
    have := hG (σ.symm b) x hx'
    rwa [Equiv.apply_symm_apply] at this
  have hGout : ∀ x, (∀ b, x ∉ D.torus e k b) → G x = x := fun x hx => hG0 x fun m => hx (σ m)
  refine ⟨Finset.univ.sup j, G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hGb a x (D.disk_subset_torus e k a hx)]
    exact hA a x hx
  · intro x hx
    by_cases hxt : ∃ b, x ∈ D.torus e k b
    · obtain ⟨b, hb⟩ := hxt
      rw [hGb b x hb]
      exact hsupp b x fun hx' => hx hx'.1
    · simp only [not_exists] at hxt
      exact hGout x hxt
  · intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 (D.stage_add_subset e k i hx)
    rw [hGb b x hb]
    exact connectedComponentIn_mono x inter_subset_left (hcomp b x ⟨hx, hb⟩)
  · intro x hx x' hx'
    obtain ⟨b, hb⟩ := mem_iUnion.1 (D.stage_add_subset e k _ hx)
    have hjb : j b ≤ Finset.univ.sup j := Finset.le_sup (Finset.mem_univ b)
    have hCb : connectedComponentIn (D.stage e (k + Finset.univ.sup j)) x ⊆ D.torus e k b := by
      calc connectedComponentIn (D.stage e (k + Finset.univ.sup j)) x
          ⊆ connectedComponentIn (D.stage e k) x := connectedComponentIn_mono x (D.stage_add_subset e k _)
        _ = D.torus e k b := D.connectedComponentIn_stage e he hb
    have hx'b : x' ∈ D.torus e k b := hCb hx'
    have hdeep : D.stage e (k + Finset.univ.sup j) ⊆ D.stage e (k + j b) :=
      antitone_nat_of_succ_le (D.stage_succ_subset e) (Nat.add_le_add_left hjb k)
    have hsub : connectedComponentIn (D.stage e (k + Finset.univ.sup j)) x ⊆
        connectedComponentIn (D.stage e (k + j b) ∩ D.torus e k b) x := by
      have h1 : connectedComponentIn (D.stage e (k + Finset.univ.sup j)) x ⊆
          connectedComponentIn (D.stage e (k + Finset.univ.sup j) ∩ D.torus e k b) x :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
          (subset_inter (connectedComponentIn_subset _ _) hCb)
      exact h1.trans (connectedComponentIn_mono x (inter_subset_inter_left _ hdeep))
    rw [hGb b x hb, hGb b x' hx'b]
    exact hsmall b x ⟨hdeep hx, hb⟩ x' (hsub hx')

/-- The boundary circle of the disk of `a` avoids the stage of depth `k + 1`. -/
theorem diskBoundary_disjoint_stage (k : ℕ) (a : D.N k) : ∀ x ∈ D.diskBoundary e k a, x ∉ D.stage e (k + 1) := by
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hx1
  have he' : solidTorus 2 ⊆ ((D.χ k a).trans e).source := D.sub_root_source e he k a
  have hfr := (D.sub k a).mem_frontier_of_norm_eq ((D.χ k a).trans e) he' hp
  rw [D.sub_stage_zero e he k a] at hfr
  have hpS : p ∈ solidTorus 2 := show ‖p.2‖ ≤ 2 from hp.le
  have hin : ((D.χ k a).trans e) p ∈ (D.sub k a).stage ((D.χ k a).trans e) 1 := by
    rw [D.sub_stage e he k a 1]
    exact ⟨hx1, p, hpS, rfl⟩
  have hint := (D.sub k a).stage_one_subset_interior ((D.χ k a).trans e) he' hin
  rw [D.sub_stage_zero e he k a] at hint
  exact hfr.2 hint

/-- **Freedman's Lemma 8.1 at the disk of any torus** (p. 427), on the compact core of the actual design quotient:
approximations by homeomorphisms that agree with the quotient map on the disk and on an open neighbourhood of its
boundary circle. -/
theorem lemma81_disk (k : ℕ) (a : D.N k) : ∃ U : Set X, IsOpen U ∧ D.diskBoundary e k a ⊆ U ∧
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ D.disk e k a ∨ (x : X) ∈ U} :=
  ⟨(D.stage e (k + 1))ᶜ, (D.isCompact_stage e he (k + 1)).isClosed.isOpen_compl,
    fun x hx => D.diskBoundary_disjoint_stage e he k a x hx,
    nearHomeomorphismRel_restrictPiece_off (D.continuous_designQuotMap e he)
      ((D.definingSequenceData_designQuotMap e he).shiftAdd (D.stage_succ_subset e) k)
      (fun i => D.stage_succ_subset e (k + i)) (D.shrinksInside_rel_disk e he k a)
      (D.isCompact_stage e he 0) (fun i => D.stage_subset_stage_zero e (k + i)) 1⟩

/-- **Lemma 8.1 at the disk of any torus, ambient form**: homeomorphisms `X ≃ₜ D.DesignQuot e he`, `ε`-close to the
actual quotient map, equal to it off the compact core and on the disk. -/
theorem exists_ambient_homeomorph_disk (k : ℕ) (a : D.N k) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ D.DesignQuot e he, (∀ x, dist (h x) (D.designQuotMap e he x) < ε) ∧
      (∀ x, x ∉ D.stage e 0 → h x = D.designQuotMap e he x) ∧
      ∀ x ∈ D.disk e k a, h x = D.designQuotMap e he x := by
  have hrel := nearHomeomorphismRel_restrictPiece_off (D.continuous_designQuotMap e he)
      ((D.definingSequenceData_designQuotMap e he).shiftAdd (D.stage_succ_subset e) k)
      (fun i => D.stage_succ_subset e (k + i)) (D.shrinksInside_rel_disk e he k a)
      (D.isCompact_stage e he 0) (fun i => D.stage_subset_stage_zero e (k + i)) 1
  have hrel' : NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ frontier (D.stage e 0) ∨ (x : X) ∈ D.disk e k a} :=
    hrel.mono_set fun x hx => by
      rcases hx with hx | hx
      · refine Or.inr fun h1 => D.notMem_stage_one_of_mem_frontier e he hx ?_
        exact antitone_nat_of_succ_le (D.stage_succ_subset e) (Nat.le_add_left 1 k) h1
      · exact Or.inl hx
  exact exists_homeomorph_glue_rel (D.continuous_designQuotMap e he) (D.surjective_designQuotMap e he)
    (D.isClosedMap_designQuotMap e he) (D.supportedIn_core e he) hrel' hε

end Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.DefiningSequenceData.shiftAdd
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.shrinksInside_rel_disk
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.diskBoundary_disjoint_stage
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.lemma81_disk
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_ambient_homeomorph_disk

end Poincare4D.BingShrinking
