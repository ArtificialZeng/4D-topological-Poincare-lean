import I3CContourCompact
import DifferentialGeometry.Topology.Manifold.RegularZero.Coordinates

noncomputable section
set_option autoImplicit false
open Set Function Metric Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C

/-- The accepted regular-zero coordinates give connected patches on every
regular level in an open set. The patches can be arbitrarily small. -/
theorem interior_level_connected_patch {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {p : E} {c : ℝ}
    {V : Set E} (hV : IsOpen V) (hpV : p ∈ V) (hg : ContDiffOn ℝ ∞ g V)
    (hp : g p = c) (hReg : fderiv ℝ g p ≠ 0) :
    ∃ O : Set E, IsOpen O ∧ p ∈ O ∧ O ⊆ V ∧
      IsPreconnected (O ∩ {x | g x = c}) := by
  have hSurj : Surjective (fderiv ℝ g p) := by
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hReg
    have hNe : fderiv ℝ g p v ≠ 0 := by simpa using hv
    intro t
    refine ⟨(t / fderiv ℝ g p v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hNe]
  obtain ⟨Φ,hpΦ,hΦV,hFirst,hSecond⟩ :=
    DifferentialGeometry.Manifold.RegularZero.exists_coordinates (by simp) hV hg hpV hSurj
  let K := (fderiv ℝ g p).ker
  have hCenter : Φ p = (c,0) := Prod.ext ((hFirst p).trans hp) hSecond
  obtain ⟨ε,hε,hB⟩ :=
    Metric.isOpen_iff.mp Φ.open_target (Φ p) (Φ.map_source hpΦ)
  let box : Set (ℝ × K) := Ioo (c-ε) (c+ε) ×ˢ ball 0 ε
  have hBT : box ⊆ Φ.target := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply hB
    rw [hCenter,mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,hy⟩
  let O := Φ.symm '' box
  have hO : IsOpen O := Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_ball) hBT
  have hpO : p ∈ O := by
    refine ⟨Φ p,?_,Φ.left_inv hpΦ⟩
    rw [hCenter]
    exact ⟨⟨by linarith,by linarith⟩,mem_ball_self hε⟩
  let seg : Set (ℝ × K) := {c} ×ˢ ball 0 ε
  have hSeg : seg ⊆ box := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have he : x = c := hx
    subst x
    exact ⟨⟨by linarith,by linarith⟩,hy⟩
  have hE : O ∩ {x | g x = c} = Φ.symm '' seg := by
    ext w
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hw⟩
      have he : z.1 = g (Φ.symm z) :=
        (congrArg Prod.fst (Φ.right_inv (hBT hz))).symm.trans (hFirst _)
      exact ⟨z,⟨he.trans hw,hz.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hb := hSeg hz
      have he : g (Φ.symm z) = z.1 :=
        (hFirst _).symm.trans (congrArg Prod.fst (Φ.right_inv (hBT hb)))
      exact ⟨⟨z,hb,rfl⟩,he.trans hz.1⟩
  refine ⟨O,hO,hpO,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hΦV (Φ.map_target (hBT hz))
  · rw [hE]
    exact (isPreconnected_singleton.prod (convex_ball (0 : K) ε).isPreconnected).image _
      (Φ.symm.toOpenPartialHomeomorph.continuousOn.mono (hSeg.trans hBT))

end Poincare4D.H1.Handle.I3C
