import ActualRoomPlacement
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

def assemble (G : CompatiblePlumbingData d S P) (ε : ℝ)
    (N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε) :
    SourceAssembly G ε N := by
  classical
  letI : Fintype P.representatives := P.representatives_finite.fintype
  let F : BranchLabel P → ℝ → Diff := fun k => translated (branchCenter k) (N k)
  let l : List (BranchLabel P) := (Finset.univ : Finset (BranchLabel P)).toList
  let K := compose F l
  let Q : Set Ambient := ⋃ k : BranchLabel P, shift (branchCenter k) '' (N k).Q
  have hQ : IsCompact Q := isCompact_iUnion (fun k =>
    (N k).compact_Q.image (shift_smooth (branchCenter k)).continuous)
  have hsub : ∀ k, shift (branchCenter k) '' (N k).Q ⊆ placedRoom G k :=
    fun k => image_mono (N k).Q_sub
  have hQD : Q ⊆ originalDomain G ∩ (interior S ×ˢ (univ : Set ℂ)) := by
    intro p hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    exact placedRoom_sub G k (hsub k hk)
  have hfixed : ∀ t p, p ∈ Qᶜ → K t p = p ∧ (K t).symm p = p := by
    intro t p hp
    apply compose_fixed F l t p
    intro k _
    have hn : p ∈ (shift (branchCenter k) '' (N k).Q)ᶜ :=
      fun hh => hp (mem_iUnion.mpr ⟨k,hh⟩)
    exact ⟨(translated_outside (branchCenter k) (N k) t).1 hn,
      (translated_outside (branchCenter k) (N k) t).2 hn⟩
  have hout : ∀ t, EqOn (K t) id Qᶜ ∧ EqOn (K t).symm id Qᶜ :=
    fun t => ⟨fun p hp => (hfixed t p hp).1,fun p hp => (hfixed t p hp).2⟩
  have hother : ∀ j k : BranchLabel P, j ≠ k → ∀ t p, p ∈ placedRoom G k →
      F j t p = p ∧ (F j t).symm p = p := by
    intro j k hjk t p hp
    have hn : p ∈ (shift (branchCenter j) '' (N j).Q)ᶜ := by
      intro hh
      exact Set.disjoint_left.mp (placedRoom_pairwise G hjk) (hsub j hh) hp
    exact ⟨(translated_outside (branchCenter j) (N j) t).1 hn,
      (translated_outside (branchCenter j) (N j) t).2 hn⟩
  have hnd : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ k : BranchLabel P, k ∈ l := by intro k; simp [l]
  have hroom : ∀ k t p, p ∈ placedRoom G k →
      K t p = F k t p ∧ (K t).symm p = (F k t).symm p := by
    intro k t p hp
    exact compose_room F (placedRoom G)
      (fun j t => translated_preserves (branchCenter j) (N j) t) hother l hnd k (hmem k) t p hp
  have hs := compose_smooth F (fun k => translated_smooth (branchCenter k) (N k)) l
  refine
    { K := K
      smooth := hs.1
      smooth_inv := hs.2
      initial_eq := compose_initial F (fun k => translated_initial (branchCenter k) (N k)) l
      room_eq := ?_
      room_inv_eq := ?_
      Q := Q
      compact_Q := hQ
      Q_sub := hQD
      outside := hout
      axis := ?_
      frontier_fixed := ?_
      preserves := ?_ }
  · intro k t p hp
    exact ((hroom k t _ ⟨p,hp,rfl⟩).1).trans (translated_shift (branchCenter k) (N k) t p)
  · intro k t p hp
    exact ((hroom k t _ ⟨p,hp,rfl⟩).2).trans (translated_shift_inv (branchCenter k) (N k) t p)
  · intro t z
    exact compose_fixed F l t (z,0) (fun k _ => translated_axis (branchCenter k) (N k) t z)
  · intro t z hz w
    apply hfixed
    intro hq
    exact Set.disjoint_left.mp disjoint_interior_frontier (hQD hq).2.1 hz
  · intro t
    exact ⟨mapsTo_of_fixed_compl _ _ Q (fun p hp => (hQD hp).1) (hout t).1,
      mapsTo_of_fixed_compl _ _ Q (fun p hp => (hQD hp).1) (hout t).2⟩
theorem assemble_Q (G : CompatiblePlumbingData d S P) (ε : ℝ)
    (N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε) :
    (assemble G ε N).Q = ⋃ k : BranchLabel P, shift (branchCenter k) '' (N k).Q := rfl

theorem assemble_empty [IsEmpty (BranchLabel P)] (G : CompatiblePlumbingData d S P) (ε : ℝ)
    (N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε) (t : ℝ) :
    (assemble G ε N).K t = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ := by
  apply DFunLike.ext
  intro p
  apply ((assemble G ε N).outside t).1
  rw [assemble_Q]
  simp
end Poincare4D.ActualGlobalSourceNormalization
