import Submission.P4D.Port436
import Submission.P4D.Poincare4D.BasicTopology
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.OpenAnnulus

noncomputable section

/-!
# Simply connected neighborhoods of the end of a punctured 4-manifold

The local result uses only the charted topological 4-manifold structure.
For compact homotopy 4-spheres, the complements of these punctured
neighborhoods are compact in the punctured manifold.
-/

noncomputable section

open scoped ContinuousMap
open Metric Set
open DifferentialGeometry.Topology

namespace Poincare4D

universe u

/-- The punctured interior of a standard four-disk is simply connected. -/
theorem isSimplyConnected_diskInterior_sdiff_center :
    IsSimplyConnected (diskInterior 4 \ {diskCenter 4}) := by
  let : SimplyConnectedSpace (sphere (0 : Euclidean4) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 3)
  have h : IsSimplyConnected ({x : Euclidean4 | 0 < ‖x‖ ∧ ‖x‖ < 1}) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_annulus (by positivity) (by norm_num)
  have himage : (Subtype.val : Disk 4 → Euclidean4) ''
      (diskInterior 4 \ {diskCenter 4}) = {x : Euclidean4 | 0 < ‖x‖ ∧ ‖x‖ < 1} := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
      refine ⟨norm_pos_iff.mpr (fun hz => hv0 (Subtype.ext hz)), mem_diskInterior.mp hv⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩,
        ⟨mem_diskInterior.mpr hx1, ?_⟩, rfl⟩
      intro hz
      have : x = 0 := congrArg Subtype.val hz
      simp [this] at hx0
  rw [← himage] at h
  exact _root_.Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp h

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- Puncturing the interior of a chart disk at its center preserves simple connectivity. -/
theorem isSimplyConnected_chartDisk_punctured_interior
    {d : Disk 4 → M} (hd : isChartDisk d) :
    IsSimplyConnected (d '' diskInterior 4 \ {d (diskCenter 4)}) := by
  have himage : d '' (diskInterior 4 \ {diskCenter 4}) =
      d '' diskInterior 4 \ {d (diskCenter 4)} := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, fun h => hv0 (hd.injective h)⟩
    · rintro ⟨⟨v, hv, rfl⟩, hne⟩
      exact ⟨v, ⟨hv, fun h => hne (congrArg d h)⟩, rfl⟩
  rw [← himage]
  exact hd.isClosedEmbedding.isEmbedding.isSimplyConnected_image.mpr
    isSimplyConnected_diskInterior_sdiff_center

omit [T2Space M] in
/-- A centered chart disk can be chosen inside an arbitrary open neighborhood. -/
theorem exists_chartDisk_centered_subset (p : M) {U : Set M}
    (hU : IsOpen U) (hp : p ∈ U) :
    ∃ d : Disk 4 → M, isChartDisk d ∧ d (diskCenter 4) = p ∧ range d ⊆ U := by
  let φ := chartAt Euclidean4 p
  have hp' : φ p ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨mem_chart_target Euclidean4 p, by
      change φ.symm (φ p) ∈ U
      rw [φ.left_inv (mem_chart_source Euclidean4 p)]
      exact hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((φ.isOpen_inter_preimage_symm hU).mem_nhds hp')
  let d : Disk 4 → M := fun x => φ.symm (φ p + (r / 2) • (x : Euclidean4))
  have hsub : closedBall (φ p) (r / 2) ⊆ φ.target ∩ φ.symm ⁻¹' U :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  have hd : isChartDisk d :=
    ⟨φ, φ p, r / 2, chart_mem_atlas Euclidean4 p, by positivity,
      hsub.trans inter_subset_left, fun _ => rfl⟩
  refine ⟨d, hd, ?_, ?_⟩
  · simpa [d, coe_diskCenter] using φ.left_inv (mem_chart_source Euclidean4 p)
  · rintro x ⟨v, rfl⟩
    exact (hsub (add_smul_mem_closedBall (by positivity : 0 < r / 2) v)).2

/-- Every neighborhood of a point contains an open neighborhood with simply
connected puncture. This is the local ingredient for simple connectivity at infinity. -/
theorem exists_open_simplyConnected_punctured_neighborhood
    (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsSimplyConnected (V \ {p}) := by
  obtain ⟨d, hd, hdp, hdU⟩ := exists_chartDisk_centered_subset p hU hp
  refine ⟨d '' diskInterior 4, hd.isOpen_image_diskInterior, ?_,
    (image_subset_range d _).trans hdU, ?_⟩
  · exact ⟨diskCenter 4, diskCenter_mem_diskInterior, hdp⟩
  · simpa only [hdp] using isSimplyConnected_chartDisk_punctured_interior hd

/-- For a homotopy four-sphere the neighborhoods above have compact complement
in the punctured manifold; no Euclidean-puncture conclusion is assumed. -/
theorem exists_simplyConnected_punctured_neighborhood_compact_complement
    (h : M ≃ₕ Sphere4) (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsSimplyConnected (V \ {p}) ∧
      IsCompact (Subtype.val ⁻¹' Vᶜ : Set ({p}ᶜ : Set M)) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  obtain ⟨V, hV, hpV, hVU, hsc⟩ :=
    exists_open_simplyConnected_punctured_neighborhood p hU hp
  refine ⟨V, hV, hpV, hVU, hsc, ?_⟩
  exact _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hV.isClosed_compl.isCompact (by
      intro x hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      intro hxp
      exact hx (hxp ▸ hpV))

/-- Every compact set can be enlarged so that loops outside the enlargement
contract through loops avoiding the original compact set. -/
def SimplyConnectedAtInfinity (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
    ∀ (x : X) (γ : Path x x), (∀ t, γ t ∉ L) →
      ∃ F : γ.Homotopy (.refl x), ∀ t, F t ∉ K

/-- Compact subsets of a punctured homotopy four-sphere admit compact
supersets with simply connected complements. This also records the one-ended
local structure, not just the loop contraction conclusion. -/
theorem exists_compact_superset_simplyConnected_compl
    (h : M ≃ₕ Sphere4) (p : M) (K : Set ({p}ᶜ : Set M)) (hK : IsCompact K) :
    ∃ L : Set ({p}ᶜ : Set M), IsCompact L ∧ K ⊆ L ∧ IsSimplyConnected Lᶜ := by
  have himageK : IsCompact ((Subtype.val : ({p}ᶜ : Set M) → M) '' K) :=
    hK.image continuous_subtype_val
  have hpU : p ∈ ((Subtype.val : ({p}ᶜ : Set M) → M) '' K)ᶜ := by
    rintro ⟨x, _, hxp⟩
    exact x.property hxp
  obtain ⟨V, hV, hpV, hVU, hsc, hcompact⟩ :=
    exists_simplyConnected_punctured_neighborhood_compact_complement h p
      himageK.isClosed.isOpen_compl hpU
  let L : Set ({p}ᶜ : Set M) := Subtype.val ⁻¹' Vᶜ
  let S : Set ({p}ᶜ : Set M) := Subtype.val ⁻¹' V
  have himageS : (Subtype.val : ({p}ᶜ : Set M) → M) '' S = V \ {p} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hxV, hxp⟩
      exact ⟨⟨x, hxp⟩, hxV, rfl⟩
  have hS : IsSimplyConnected S := by
    apply _root_.Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    rw [himageS]
    exact hsc
  have hKL : K ⊆ L := by
    intro x hx hxV
    exact (hVU hxV) ⟨x, hx, rfl⟩
  have hLS : Lᶜ = S := by
    ext x
    simp [L, S]
  exact ⟨L, hcompact, hKL, hLS.symm ▸ hS⟩

/-- A punctured compact homotopy four-sphere is simply connected at infinity.
This follows from its ordinary Euclidean chart at the removed point. -/
theorem simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) : SimplyConnectedAtInfinity ({p}ᶜ : Set M) := by
  intro K hK
  obtain ⟨L, hL, hKL, hsc⟩ := exists_compact_superset_simplyConnected_compl h p K hK
  refine ⟨L, hL, hKL, ?_⟩
  intro x γ hγ
  obtain ⟨F, hF⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsc).2 x γ hγ
  exact ⟨F, fun t htK => hF t (hKL htK)⟩

end Poincare4D
