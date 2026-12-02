import ActualUnaryShellRadialMargins

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (PrototypeAmbient)

theorem unaryShellRadialChart_mem_closedDisk_iff (T : LevelTree) (b : End T) (n : ℕ)
    (p : unaryRawRadialGuard T b n) (r : ℝ) :
    unaryShellRadialChart T b n p ∈ physicalRadialClosedDisk T b n r ↔ ‖p.val.2‖ ≤ r := by
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [← (unaryShellRadialChart_openEmbedding T b n).injective he]
  · exact fun h => ⟨p,h,rfl⟩

theorem unaryShellRadialChart_mem_openDisk_iff (T : LevelTree) (b : End T) (n : ℕ)
    (p : unaryRawRadialGuard T b n) (r : ℝ) :
    unaryShellRadialChart T b n p ∈ physicalRadialOpenDisk T b n r ↔ ‖p.val.2‖ < r := by
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [← (unaryShellRadialChart_openEmbedding T b n).injective he]
  · exact fun h => ⟨p,h,rfl⟩

theorem unaryShellRadialChart_mem_frontier_iff (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) (p : unaryRawRadialGuard T b n) :
    unaryShellRadialChart T b n p ∈ frontier (signedTube T b (n+1)) ↔ ‖p.val.2‖ = 2 := by
  rw [frontier,(signedTube_compact T b _).isClosed.closure_eq,mem_sdiff,
    unaryShellRadialChart_child_iff T b n hu,unaryShellRadialChart_childInterior_iff T b n hu,
    not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem unaryShellRawLower_inside (T : LevelTree) (b : End T) (n : ℕ)
    (W : UnaryShellRadialWindow T b n) :
    rawRadialClosedDisk W.lower ⊆ unaryRawRadialGuard T b n :=
  fun _ h => W.upper_inside (le_trans h (le_trans W.lower_lt.le W.upper_lt.le))

theorem unaryShellChart_avoids_grandchild (T : LevelTree) (b : End T) (n : ℕ)
    (W : UnaryShellRadialWindow T b n) (p : unaryRawRadialGuard T b n)
    (h : W.lower ≤ ‖p.val.2‖) :
    unaryShellRadialChart T b n p ∉ signedTube T b (n+2) := by
  intro hp
  exact (not_lt_of_ge h) ((unaryShellRadialChart_mem_openDisk_iff T b n p W.lower).mp
    (W.grandchild_inside hp))

/-- The shallower piece, with a genuine open collar on its inner side. -/
def unaryShellCoverLeft (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) : Set (signedFiniteShell T b d (e+1)) :=
  (Subtype.val : signedFiniteShell T b d (e+1) → Parameters) ⁻¹'
    (physicalRadialClosedDisk T b (d+e) W.lower)ᶜ

/-- The later piece, with a genuine open collar on its outer side. -/
def unaryShellCoverRight (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) : Set (signedFiniteShell T b d (e+1)) :=
  (Subtype.val : signedFiniteShell T b d (e+1) → Parameters) ⁻¹'
    physicalRadialOpenDisk T b (d+e) W.upper

theorem unaryShellCoverLeft_open (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    IsOpen (unaryShellCoverLeft T b d e W) :=
  (physicalRadialClosedDisk_compact T b (d+e) W.lower
    (unaryShellRawLower_inside T b (d+e) W)).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem unaryShellCoverRight_open (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    IsOpen (unaryShellCoverRight T b d e W) :=
  (physicalRadialOpenDisk_open T b (d+e) W.upper).preimage continuous_subtype_val

theorem unaryShellCover_union (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    unaryShellCoverLeft T b d e W ∪ unaryShellCoverRight T b d e W = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x.val ∈ physicalRadialClosedDisk T b (d+e) W.lower
  · exact Or.inr (physicalRadialClosedDisk_subset_openDisk T b _ (W.lower_lt.trans W.upper_lt) hx)
  · exact Or.inl hx

theorem earlierShell_mem_unaryShellCoverLeft (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) {x : signedFiniteShell T b d (e+1)}
    (hx : x.val ∈ signedFiniteShell T b d e) :
    x ∈ unaryShellCoverLeft T b d e W := by
  intro h
  obtain ⟨p,hp,he⟩ := h
  apply hx.2
  rw [← he]
  exact (unaryShellRadialChart_childInterior_iff T b (d+e) W.unary p).mpr
    (lt_of_le_of_lt hp W.lower_lt)

theorem laterShell_mem_unaryShellCoverRight (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) {x : signedFiniteShell T b d (e+1)}
    (hx : x.val ∈ signedClosedShell T b (d+e+1)) :
    x ∈ unaryShellCoverRight T b d e W := by
  have h := hx.1
  rw [← physicalRadialClosedDisk_two_eq_child T b (d+e) W.unary] at h
  exact physicalRadialClosedDisk_subset_openDisk T b _ W.upper_lt h

theorem unaryShellChart_mem_total_of_outside_lower (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : unaryRawRadialGuard T b (d+e))
    (h : W.lower ≤ ‖p.val.2‖) :
    unaryShellRadialChart T b (d+e) p ∈ signedFiniteShell T b d (e+1) :=
  ⟨signedTube_antitone T b (Nat.le_add_right d e)
    (interior_subset (unaryShellRadialChart_inside_parent T b (d+e) p)),
    fun hp => unaryShellChart_avoids_grandchild T b (d+e) W p h (interior_subset hp)⟩

def rawUnaryShellAnnulus {T : LevelTree} {b : End T} {n : ℕ}
    (W : UnaryShellRadialWindow T b n) : Set PrototypeAmbient :=
  {p | W.lower < ‖p.2‖ ∧ ‖p.2‖ < W.upper}

/-- The open overlap is exactly the same signed chart's full open radial
annulus. No point of the compact grandchild is in that annulus. -/
def unaryShellOverlapHomeomorph (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    rawUnaryShellAnnulus W ≃ₜ (unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _) := by
  let n := d+e
  let c := unaryShellRadialChart T b n
  let E := (unaryShellRadialChart_openEmbedding T b n).isEmbedding.toHomeomorph
  let S := unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W
  let f₀ : rawUnaryShellAnnulus W → unaryRawRadialGuard T b n :=
    fun p => ⟨p.val,W.upper_inside (show ‖p.val.2‖ ≤ W.upper from p.property.2.le)⟩
  let g₀ : S → range c := fun x => by
    refine ⟨x.val.val,?_⟩
    obtain ⟨p,_,hp⟩ := x.property.2
    exact ⟨p,hp⟩
  let g : S → unaryRawRadialGuard T b n := E.symm ∘ g₀
  have hg (x : S) : c (g x) = x.val.val :=
    congrArg Subtype.val (E.apply_symm_apply (g₀ x))
  have hgc : Continuous g := E.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine
    { toFun := fun p => ⟨⟨c (f₀ p),unaryShellChart_mem_total_of_outside_lower T b d e W (f₀ p)
        p.property.1.le⟩,?_,?_⟩
      invFun := fun x => ⟨(g x).val,?_,?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := (continuous_subtype_val.comp hgc).subtype_mk _ }
  · exact fun h => (not_le_of_gt p.property.1)
      ((unaryShellRadialChart_mem_closedDisk_iff T b n (f₀ p) W.lower).mp h)
  · exact (unaryShellRadialChart_mem_openDisk_iff T b n (f₀ p) W.upper).mpr p.property.2
  · apply lt_of_not_ge
    intro h
    apply x.property.1
    rw [← hg x]
    exact (unaryShellRadialChart_mem_closedDisk_iff T b n (g x) W.lower).mpr h
  · apply (unaryShellRadialChart_mem_openDisk_iff T b n (g x) W.upper).mp
    rw [hg x]
    exact x.property.2
  · intro p
    apply Subtype.ext
    change (g _).val = (f₀ p).val
    refine congrArg (Subtype.val : unaryRawRadialGuard T b n → PrototypeAmbient) ?_
    exact (unaryShellRadialChart_openEmbedding T b n).injective (hg _)
  · intro x
    exact Subtype.ext (Subtype.ext (hg x))
  · exact ((c.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _

theorem unaryShellOverlapHomeomorph_read (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : rawUnaryShellAnnulus W) :
    (unaryShellOverlapHomeomorph T b d e W p).val.val =
      unaryShellRadialChart T b (d+e)
        ⟨p.val,W.upper_inside (show ‖p.val.2‖ ≤ W.upper from p.property.2.le)⟩ :=
  rfl

end Poincare4D.ActualFrontier
