import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-! Uniform product neighbourhoods with a genuinely safe closed band. -/

open Set Topology

namespace Poincare4D.LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

/-- A compactly contained transverse neighbourhood and a uniform two-sided real band. -/
theorem exists_controlled_product_band [T2Space Y] [LocallyCompactSpace Y]
    (S : Set (ℝ × Y)) (hS : IsOpen S) (p : Y) (hp : (0, p) ∈ S) :
    ∃ (ε : ℝ) (V : Set Y), 0 < ε ∧ IsOpen V ∧ p ∈ V ∧
      IsCompact (closure V) ∧ Icc (-ε) ε ×ˢ closure V ⊆ S := by
  obtain ⟨N, M, hN, h0N, hM, hpM, hNM⟩ :=
    mem_nhds_prod_iff'.mp (hS.mem_nhds hp)
  obtain ⟨V, hV, hpV, hVM, hVc⟩ := exists_open_between_and_isCompact_closure
    (K := {p}) isCompact_singleton hM (singleton_subset_iff.mpr hpM)
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds h0N)
  refine ⟨δ / 2, V, by linarith, hV, hpV (mem_singleton p), hVc, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  apply hNM
  refine ⟨hδN ?_, hVM hz⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- The selected closed band, including the closure of its transverse factor, stays in the
original chart and in the requested ambient control. No source or image safety is assumed. -/
structure ControlledBand (φ : OpenPartialHomeomorph (ℝ × Y) W) (p : Y) (O : Set W) where
  radius : ℝ
  radius_pos : 0 < radius
  transverse : Set Y
  transverse_open : IsOpen transverse
  center_mem : p ∈ transverse
  transverse_compact : IsCompact (closure transverse)
  closedBand_source : Icc (-radius) radius ×ˢ closure transverse ⊆ φ.source
  closedBand_control : φ '' (Icc (-radius) radius ×ˢ closure transverse) ⊆ O

/-- The original chart itself supplies a controlled product band around any zero-slice point. -/
theorem exists_controlledBand [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (p : Y) (hp : (0, p) ∈ φ.source)
    (O : Set W) (hO : IsOpen O) (hpO : φ (0, p) ∈ O) :
    Nonempty (ControlledBand φ p O) := by
  obtain ⟨ε, V, hε, hV, hpV, hVc, hsafe⟩ := exists_controlled_product_band
    (φ.source ∩ φ ⁻¹' O) (φ.isOpen_inter_preimage hO) p ⟨hp, hpO⟩
  refine ⟨⟨ε, hε, V, hV, hpV, hVc, ?_, ?_⟩⟩
  · exact fun q hq => (hsafe hq).1
  · rintro w ⟨q, hq, rfl⟩
    exact (hsafe hq).2

end Poincare4D.LocalRelativeCollarPatch
