import I3CInteriorLevelChart
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve
import I3CPlanarArcCap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan

/-- A component of a compact global regular plane level is an actual
embedded circle. Local regular level patches isolate the given component. -/
theorem regular_level_component_circle {f : Disk 2 → ℝ} {c : ℝ}
    (hf : ContDiff ℝ ∞ f) (hReg : ∀ x, f x = c → fderiv ℝ f x ≠ 0)
    (hCpt : IsCompact {x | f x = c}) {p : Disk 2} (hp : f p = c) :
    ∃ g : AddCircle (1:ℝ) → Disk 2,
      Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ,Disk 2) ∞ g ∧
      range g = connectedComponentIn {x | f x = c} p := by
  let L := {x | f x = c}
  let C := connectedComponentIn L p
  have hpL : p ∈ L := hp
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hCpt
  have hc : IsCompact C := by
    change IsCompact (connectedComponentIn L p)
    rw [connectedComponentIn_eq_image hpL]
    exact (isClosed_connectedComponent (x := (⟨p,hpL⟩ : L))).isCompact.image continuous_subtype_val
  have hconn : IsConnected C := by
    change IsConnected (connectedComponentIn L p)
    rw [connectedComponentIn_eq_image hpL]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hP (x : C) : ∃ V : Set (Disk 2), IsOpen V ∧ x.val ∈ V ∧ V ∩ L ⊆ C := by
    have hxL := connectedComponentIn_subset L p x.property
    obtain ⟨V,hV,hxV,_,hVconn⟩ := interior_level_connected_patch
      (V := univ) isOpen_univ (mem_univ x.val) hf.contDiffOn hxL (hReg _ hxL)
    have hSub := hVconn.subset_connectedComponentIn
      (show x.val ∈ V ∩ L from ⟨hxV,hxL⟩) inter_subset_right
    exact ⟨V,hV,hxV,by
      change V ∩ L ⊆ connectedComponentIn L p
      rw [connectedComponentIn_eq x.property]
      exact hSub⟩
  choose V hV hxV hSub using hP
  let O := ⋃ x : C, V x
  have hO : IsOpen O := isOpen_iUnion hV
  have hEq : {x | x ∈ O ∧ f x = c} = C := by
    ext x
    constructor
    · rintro ⟨hx,hl⟩
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx
      exact hSub y ⟨hy,hl⟩
    · intro hx
      refine ⟨mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩,?_⟩
      exact connectedComponentIn_subset L p hx
  obtain ⟨g,hg,hr⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (E := Disk 2) (by simp [Disk]) hO hf.contDiffOn (hEq.symm ▸ hc) (hEq.symm ▸ hconn)
    (fun x _ hx => hReg x hx)
  exact ⟨g,hg,hr.trans hEq⟩

/-- A nonzero plane covector killing a radial vector is independent from
the derivative of squared norm at that vector. -/
theorem radial_kernel_pair_injective {z : Disk 2} (hz : ‖z‖ = 1)
    {L : Disk 2 →L[ℝ] ℝ} (hL : L ≠ 0) (hLz : L z = 0) :
    Injective (L.prod (fderiv ℝ (fun v : Disk 2 => ‖v‖^2) z)) := by
  let R := fderiv ℝ (fun v : Disk 2 => ‖v‖^2) z
  have hRz : R z = 2 := by
    simp [R,fderiv_norm_sq_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hz]
  have h : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨v,hv⟩ := h
  have hSurj : Surjective (L.prod R) := by
    rintro ⟨x,y⟩
    let k := x / L v
    let l := (y-k*R v)/2
    refine ⟨k • v + l • z,Prod.ext ?_ ?_⟩
    · change L (k • v + l • z) = x
      rw [map_add,map_smul,map_smul,hLz,smul_zero,add_zero,smul_eq_mul]
      exact div_mul_cancel₀ _ hv
    · change R (k • v + l • z) = y
      rw [map_add,map_smul,map_smul,hRz,smul_eq_mul,smul_eq_mul]
      dsimp [l]
      ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Disk,Module.finrank_prod]) (f := (L.prod R).toLinearMap)).mpr hSurj

end Poincare4D.H1.Handle.I3C
