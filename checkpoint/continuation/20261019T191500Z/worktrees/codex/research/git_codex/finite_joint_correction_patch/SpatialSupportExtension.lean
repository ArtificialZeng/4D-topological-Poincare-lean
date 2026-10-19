import NativeEndNeighborhoods
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteJointCorrectionPatch

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H)

/-- Only spatial support is bounded. The real parameter remains unrestricted. -/
theorem joint_tsupport_subset (C : X×ℝ→ℝ) (K : Set X) (hK : IsClosed K)
    (hzero : ∀x, x∉K → ∀s, C (x,s)=0) :
    tsupport C⊆K ×ˢ (univ:Set ℝ) := by
  apply closure_minimal
  · intro z hz
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    exact hz (hzero z.1 hn z.2)
  · exact hK.prod isClosed_univ

/-- An already global function which is zero off a closed spatial support
extends its local joint smoothness across the open-region boundary. -/
theorem joint_contMDiff_of_spatial_support (C : X×ℝ→ℝ) (V K : Set X)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K⊆V)
    (hC : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ C (V ×ˢ univ))
    (hzero : ∀x, x∉K → ∀s, C (x,s)=0) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ C := by
  apply contMDiff_of_tsupport
  intro z hz
  have hmem : z∈V ×ˢ (univ:Set ℝ) :=
    ⟨hKV (joint_tsupport_subset C K hK hzero hz).1,mem_univ _⟩
  exact (hC z hmem).contMDiffAt ((hV.prod isOpen_univ).mem_nhds hmem)

theorem joint_contMDiff_of_compact_spatial_support [T2Space X]
    (C : X×ℝ→ℝ) (V K : Set X)
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    (hC : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ C (V ×ˢ univ))
    (hzero : ∀x, x∉K → ∀s, C (x,s)=0) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ C :=
  joint_contMDiff_of_spatial_support I C V K hV hK.isClosed hKV hC hzero

/-- Vanishing near a spatial point is uniform over the entire real parameter. -/
theorem eventually_zero_uniform_parameter (C : X×ℝ→ℝ) (K : Set X) (hK : IsClosed K)
    (hzero : ∀x, x∉K → ∀s, C (x,s)=0) {x : X} (hx : x∉K) :
    ∀ᶠ y in 𝓝 x, ∀s : ℝ, C (y,s)=0 := by
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  exact hzero y hy

end Poincare4D.FiniteJointCorrectionPatch
