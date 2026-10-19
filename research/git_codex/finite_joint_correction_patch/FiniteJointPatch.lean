import SpatialSupportExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.FiniteJointCorrectionPatch

variable {X ι : Type*} [Fintype ι]

/-- The exact finite sum of the supplied corrections, without introducing a
new cutoff or altering their profiles. -/
def patch (g : X→ℝ) (C : ι→X×ℝ→ℝ) (z : X×ℝ) : ℝ := g z.1+∑ i,C i z

theorem patch_eq_baseline_of_zero (g : X→ℝ) (C : ι→X×ℝ→ℝ) (x : X) (s : ℝ)
    (hz : ∀i,C i (x,s)=0) : patch g C (x,s)=g x := by
  simp only [patch,hz,Finset.sum_const_zero,add_zero]

theorem patch_at_one (g : X→ℝ) (C : ι→X×ℝ→ℝ)
    (h1 : ∀i x,C i (x,1)=0) (x : X) : patch g C (x,1)=g x :=
  patch_eq_baseline_of_zero g C x 1 (fun i=>h1 i x)

theorem patch_eq_baseline_off_union (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (x : X) (hx : x∉⋃i,K i) (s : ℝ) : patch g C (x,s)=g x := by
  apply patch_eq_baseline_of_zero
  intro i
  exact hzero i x (fun h=>hx (mem_iUnion.mpr ⟨i,h⟩)) s

theorem patch_eq_selected (g : X→ℝ) (C : ι→X×ℝ→ℝ) (i : ι) (x : X) (s : ℝ)
    (hothers : ∀j,j≠i→C j (x,s)=0) : patch g C (x,s)=g x+C i (x,s) := by
  unfold patch
  congr 1
  exact Finset.sum_eq_single i (fun j _ hji=>hothers j hji) (by simp)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H)

theorem contMDiff_patch (g : X→ℝ) (C : ι→X×ℝ→ℝ)
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hC : ∀i,ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (C i)) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (patch g C) :=
  (hg.comp contMDiff_fst).add (ContMDiff.sum (fun i _=>hC i))

theorem contMDiff_patch_of_compact_spatial_support [T2Space X]
    (g : X→ℝ) (C : ι→X×ℝ→ℝ) (V K : ι→Set X)
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hV : ∀i,IsOpen (V i)) (hK : ∀i,IsCompact (K i)) (hKV : ∀i,K i⊆V i)
    (hC : ∀i,ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (C i) (V i ×ˢ univ))
    (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (patch g C) :=
  contMDiff_patch I g C hg (fun i=>joint_contMDiff_of_compact_spatial_support
    I (C i) (V i) (K i) (hV i) (hK i) (hKV i) (hC i) (hzero i))

/-- The correction remains supported in the original finite spatial union;
no compactness is imposed on the comparison parameter. -/
theorem patch_correction_tsupport_subset (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsClosed (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0) :
    tsupport (fun z:X×ℝ=>patch g C z-g z.1)⊆(⋃i,K i) ×ˢ (univ:Set ℝ) := by
  apply joint_tsupport_subset _ _ (isClosed_iUnion_of_finite hK)
  intro x hx s
  rw [patch_eq_baseline_off_union g C K hzero x hx s,sub_self]

theorem patch_correction_hasCompactSupport [T2Space X]
    (g : X→ℝ) (C : ι→X×ℝ→ℝ) (K : ι→Set X)
    (hK : ∀i,IsCompact (K i)) (hzero : ∀i x,x∉K i→∀s,C i (x,s)=0)
    (s : ℝ) : HasCompactSupport (fun x=>patch g C (x,s)-g x) := by
  apply (isCompact_iUnion hK).of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro x hx
    by_contra hn
    exact hx (by
      change patch g C (x,s)-g x=0
      rw [patch_eq_baseline_off_union g C K hzero x hn s,sub_self])
  · exact isClosed_iUnion_of_finite (fun i=>(hK i).isClosed)

end Poincare4D.FiniteJointCorrectionPatch
