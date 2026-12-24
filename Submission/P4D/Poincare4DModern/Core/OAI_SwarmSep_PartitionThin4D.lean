import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Round04D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The full-frame separation of even from odd caps. Unlike global
pairwise normal thinning, this only requires cross-colour clearance:
odd caps in the same cluster can still have mutual crossings. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Geometry
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

/-- Normal thinning of a locally finite family across a two-colour
partition. It preserves the attaching maps, a possibly thinner fixed
outer collar, all core maps (including their extensions), and every
existing full and open-base clearance. No within-colour disjointness
is required. -/
theorem sepFamily_thinAcrossPartition
    {J : Type} (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    (hLF : LocallyFinite (fun j => range (C j).disc.framing))
    (S : Set J)
    (hPair : ∀ i ∈ S, ∀ j ∉ S, Disjoint
      (range (C i).disc.core ∪ range (b i).map)
      (range (C j).disc.core ∪ range (b j).map)) :
    ∃ E : ∀ j, SmoothCap4D (b j),
      (∀ i ∈ S, ∀ j ∉ S, Disjoint (range (E i).disc.framing) (range (E j).disc.framing)) ∧
      LocallyFinite (fun j => range (E j).disc.framing) ∧
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      (∀ j, (E j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ j, discCoreMap4D (E j).disc = discCoreMap4D (C j).disc) ∧
      (∀ j u, (E j).disc.core u = (C j).disc.core u) ∧
      (∀ j, ∃ rc : ℝ, rc < 1 ∧ ∀ p : StandardHandle, rc ≤ ‖(p.1 : Euc2)‖ →
        (E j).disc.framing p = (C j).disc.framing p) := by
  classical
  let A (j : J) := range (C j).disc.core ∪ range (b j).map
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hAc (j : J) : IsCompact (A j) :=
    (isCompact_range (C j).disc.core.continuous).union (isCompact_range (b j).isEmbedding.continuous)
  have hA (j : J) : A j ⊆ range (C j).disc.framing := by
    apply union_subset (C j).disc.range_core_subset
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1,(C j).disc.agrees_boundary p⟩
  have hALF := hLF.subset hA
  let L := ⋃ i : S, A i.1
  let R := ⋃ j : {j : J // j ∉ S}, A j.1
  have hLc : IsClosed L := (hALF.comp_injective Subtype.val_injective).isClosed_iUnion
    fun i => (hAc i.1).isClosed
  have hRc : IsClosed R := (hALF.comp_injective Subtype.val_injective).isClosed_iUnion
    fun j => (hAc j.1).isClosed
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hPair i.1 i.2 j.1 j.2) hi hj
  obtain ⟨U,V,hU,hV,hLU,hRV,hUV⟩ := normal_separation hLc hRc hLR
  let W (j : J) := if j ∈ S then U else V
  have hWo (j : J) : IsOpen (W j) := by
    dsimp only [W]
    split_ifs
    · exact hU
    · exact hV
  have hAW (j : J) : A j ⊆ W j := by
    by_cases hj : j ∈ S
    · change A j ⊆ if j ∈ S then U else V
      rw [ite_eq_left hj]
      exact (subset_iUnion (fun i : S => A i.1) ⟨j,hj⟩).trans hLU
    · change A j ⊆ if j ∈ S then U else V
      rw [ite_eq_right hj]
      exact (subset_iUnion (fun i : {i : J // i ∉ S} => A i.1) ⟨j,hj⟩).trans hRV
  choose E hEW hEsub hEopen hCoreMap hCore hColl using
    fun j => (C j).exists_thinning_into_open (hWo j) (hAW j)
  refine ⟨E,?_,hLF.subset hEsub,hEsub,hEopen,hCoreMap,hCore,hColl⟩
  intro i hi j hj
  exact hUV.mono (by simpa [W,hi] using hEW i) (by simpa [W,hj] using hEW j)

end Geometry
section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- For a mixed even-output/odd-input family, cross-parity core
clearance suffices for full-frame clearance. All existing open-body
clearance and exact collars survive the thinning. There is no
additional geometric cross-parity frame separation obligation. -/
theorem sepV3_thinEvenOdd_of_coreClear
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hLF : LocallyFinite
      (fun j : Σ k, Height2CapIndex (G_W k) => range (C j.1 j.2).disc.framing))
    (hOpen : ∀ k i l, Disjoint ((C k i).disc.framing ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hCore : ∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 → ∀ i j,
      Disjoint (range (C k i).disc.core) (range (C l j).disc.core)) :
    ∃ E : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 → ∀ i j,
        Disjoint (range (E k i).disc.framing) (range (E l j).disc.framing)) ∧
      LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (E j.1 j.2).disc.framing) ∧
      (∀ k i, range (E k i).disc.framing ⊆ range (C k i).disc.framing) ∧
      (∀ k i, (E k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ k i, discCoreMap4D (E k i).disc = discCoreMap4D (C k i).disc) ∧
      (∀ k i u, (E k i).disc.core u = (C k i).disc.core u) ∧
      (∀ k i, ∃ rc : ℝ, rc < 1 ∧ ∀ p : StandardHandle, rc ≤ ‖(p.1 : Euc2)‖ →
        (E k i).disc.framing p = (C k i).disc.framing p) := by
  let J := Σ k, Height2CapIndex (G_W k)
  let b (j : J) := height2CapBoundary (G_W j.1) j.2
  let F (j : J) := C j.1 j.2
  let S : Set J := {j | sepGropeShell OG j.1 % 2 = 0}
  have hFrameBody (k l : OG.κ) (hkl : k ≠ l) (i : Height2CapIndex (G_W k)) :
      Disjoint (range (C k i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    apply Disjoint.mono_left (sepCap_range_subset_open_union_boundary (C k i))
    exact (hOpen k i l).union_left
      ((hBody hkl).mono_left (height2CapBoundary_subset_body (G_W k) i))
  have hPair : ∀ i ∈ S, ∀ j ∉ S, Disjoint
      (range (F i).disc.core ∪ range (b i).map)
      (range (F j).disc.core ∪ range (b j).map) := by
    intro i hi j hj
    have h0 : sepGropeShell OG i.1 % 2 = 0 := hi
    have h1 : sepGropeShell OG j.1 % 2 = 1 := by
      have hh : sepGropeShell OG j.1 % 2 ≠ 0 := hj
      omega
    have hne : i.1 ≠ j.1 := by
      intro he
      rw [he,h1] at h0
      omega
    have hBi := height2CapBoundary_subset_body (G_W i.1) i.2
    have hBj := height2CapBoundary_subset_body (G_W j.1) j.2
    exact (Disjoint.union_right (hCore i.1 j.1 h0 h1 i.2 j.2)
      ((hFrameBody i.1 j.1 hne i.2).mono (F i).disc.range_core_subset hBj)).union_left
      (Disjoint.union_right
        ((hFrameBody j.1 i.1 (fun h => hne h.symm) j.2).mono (F j).disc.range_core_subset hBi).symm
        ((hBody hne).mono hBi hBj))
  obtain ⟨E,hE,hElf,hEsub,hEO,hMap,hEq,hColl⟩ :=
    sepFamily_thinAcrossPartition b F hLF S hPair
  refine ⟨fun k i => E ⟨k,i⟩,?_,hElf,fun k i => hEsub ⟨k,i⟩,
    fun k i => hEO ⟨k,i⟩,fun k i => hMap ⟨k,i⟩,fun k i => hEq ⟨k,i⟩,fun k i => hColl ⟨k,i⟩⟩
  intro k l hk hl i j
  exact hE ⟨k,i⟩ hk ⟨l,j⟩ (by
    change sepGropeShell OG l % 2 ≠ 0
    omega)

end V3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepFamily_thinAcrossPartition

#print axioms Poincare4DModern.Core.sepV3_thinEvenOdd_of_coreClear
