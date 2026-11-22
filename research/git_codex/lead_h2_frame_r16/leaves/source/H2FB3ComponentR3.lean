import H2FB3AfterR3

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H2F

open DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 Handle Foot zeroDisk)
open TriadContractR3 (Layer Faces Filtration)

private theorem clopen_all_of_mem {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    {S : Set Y} (h : IsClopen S) {x : Y} (hx : x ∈ S) : S = univ := by
  rcases isClopen_iff.mp h with he | he
  · rw [he] at hx
    exact hx.elim
  · exact he

private theorem foot_resident (k : ℕ) (hk : 0 < k) : Nonempty (Foot k) := by
  let e := EuclideanSpace.single (⟨0,hk⟩ : Fin k) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e,EuclideanSpace.single,PiLp.norm_single]
  exact ⟨⟨(⟨e,mem_closedBall_zero_iff.mpr he.le⟩, zeroDisk (5-k)),he⟩⟩

private theorem layer_cover_cases {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {FX : Faces X} {FY : Faces Y} {k n : ℕ} (L : Layer FX FY k n) (x : Y) :
    x ∈ range L.inclusion ∨ x ∈ range L.cells := by
  obtain ⟨v,hv⟩ := L.quotient.surjective x
  obtain ⟨a,rfl⟩ := Quot.exists_rep v
  rcases a with c | b
  · exact Or.inr ⟨c,(L.cell_eq c).symm.trans hv⟩
  · exact Or.inl ⟨b,(L.old_eq b).symm.trans hv⟩

private theorem clopen_layer_eq_univ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {FX : Faces X} {FY : Faces Y} {k n : ℕ} (L : Layer FX FY k n) (hk : 0 < k)
    {S : Set Y} (hS : IsClopen S) (hOld : range L.inclusion ⊆ S) : S = univ := by
  letI diskConnected (d : ℕ) : PathConnectedSpace (Disk d) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).isPathConnected
        ⟨_,(zeroDisk d).property⟩)
  haveI : PathConnectedSpace (Handle k) := inferInstance
  obtain ⟨f⟩ := foot_resident k hk
  apply eq_univ_of_forall
  intro x
  rcases layer_cover_cases L x with hx | ⟨⟨j,q⟩,rfl⟩
  · exact hOld hx
  · let e := fun a : Handle k => L.cells (j,a)
    have hcont : Continuous e := L.cells.continuous.comp (continuous_const.prodMk continuous_id)
    have hfoot : f.val ∈ e ⁻¹' S := by
      change L.cells (j,f.val) ∈ S
      rw [L.seam (j,f)]
      exact hOld (mem_range_self _)
    have hu := clopen_all_of_mem (hS.preimage hcont) hfoot
    change q ∈ e ⁻¹' S
    exact hu.symm ▸ mem_univ q

/-- A sided 2/3 filtration cannot add an entirely separate component
with no point on its lower face. -/
theorem r51_clopen_of_lower_R3 {A B X L V : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace L] [TopologicalSpace V]
    [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
    [ChartedSpace (EuclideanHalfSpace 4) V]
    (T : TriadContractR51.OneTriad51 A B X L V) {S : Set X}
    (hS : IsClopen S) (hLower : T.faces.lower ⊆ S) : S = univ := by
  let F := T.filtration
  letI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
  have hA (a : A) : F.threeLayer.inclusion (F.twoLayer.inclusion a) ∈ S := by
    let p := (F.initialProduct a).1
    let g := fun t : unitInterval =>
      F.threeLayer.inclusion (F.twoLayer.inclusion (F.initialProduct.symm (p,t)))
    have hg : Continuous g := F.threeLayer.inclusion.continuous.comp
      (F.twoLayer.inclusion.continuous.comp (F.initialProduct.symm.continuous.comp
        (continuous_const.prodMk continuous_id)))
    have hl : F.initialProduct.symm (p,0) ∈ F.initialFaces.lower :=
      (F.initial_lower _).mpr (by rw [F.initialProduct.apply_symm_apply])
    have hz : (0 : unitInterval) ∈ g ⁻¹' S := by
      change F.threeLayer.inclusion (F.twoLayer.inclusion
        (F.initialProduct.symm (p,0))) ∈ S
      rw [F.initial_bottom _ hl,F.initialProduct.apply_symm_apply]
      exact hLower p.property
    have ht : (F.initialProduct a).2 ∈ g ⁻¹' S :=
      (clopen_all_of_mem (hS.preimage hg) hz).symm ▸ mem_univ _
    change F.threeLayer.inclusion (F.twoLayer.inclusion
      (F.initialProduct.symm (p,(F.initialProduct a).2))) ∈ S at ht
    rw [show (p,(F.initialProduct a).2) = F.initialProduct a from rfl,
      F.initialProduct.symm_apply_apply] at ht
    exact ht
  have hmid := clopen_layer_eq_univ F.twoLayer (by decide : 0 < 2)
    (hS.preimage F.threeLayer.inclusion.continuous) (by
      rintro _ ⟨a,rfl⟩
      exact hA a)
  apply clopen_layer_eq_univ F.threeLayer (by decide : 0 < 3) hS
  rintro _ ⟨b,rfl⟩
  change b ∈ F.threeLayer.inclusion ⁻¹' S
  exact hmid.symm ▸ mem_univ b

private theorem no_zero_foot (q : Foot 0) : False := by
  have hzero : q.val.1.val = 0 := by
    ext i
    exact Fin.elim0 i
  have hh : ‖q.val.1.val‖ = 1 := q.property
  rw [hzero,norm_zero] at hh
  exact zero_ne_one hh

/-- The exact frozen cut output cannot handle a native index-zero birth.
The newly created component misses the preserved lower face. -/
theorem no_collaredAttachedCut_at_index_zero_R3
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {Z : Section10Skeleton.RelTriad U} {D : B2S.BoundaryData Z} {S : B2S.MorseState D}
    {p : B2S.Crit S} (hzero : B2S.Index S p = 0) (J : NativeCutR2 S p) :
    IsEmpty (CollaredAttachedCutR2 J) := by
  refine ⟨fun C => ?_⟩
  let L := C.layer
  let old := range L.inclusion
  let cells := range L.cells
  have noFoot (f : Foot (B2S.Index S p)) : False := no_zero_foot (hzero ▸ f)
  have hdis : Disjoint old cells := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨q,hq⟩
    obtain ⟨f,_⟩ := layer_cell_intersects_old_only_at_foot L hq
    exact noFoot f.2
  have eq : oldᶜ = cells := by
    ext x
    constructor
    · intro hx
      exact (layer_cover_cases L x).resolve_left hx
    · intro hx hold
      exact (Set.disjoint_left.mp hdis) hold hx
  have hc : IsClopen old :=
    ⟨L.inclusion_embedding.isClosed_range,by
      apply isClosed_compl_iff.mp
      rw [eq]
      exact L.cells_embedding.isClosed_range⟩
  have hs := r51_clopen_of_lower_R3 C.after.triad hc
    (L.lower_eq.symm ▸ image_subset_range _ _)
  have hh : L.cells (0,(zeroDisk _,zeroDisk _)) ∈ old := hs.symm ▸ mem_univ _
  exact (Set.disjoint_left.mp hdis) hh (mem_range_self _)

end Poincare4D.H2F
