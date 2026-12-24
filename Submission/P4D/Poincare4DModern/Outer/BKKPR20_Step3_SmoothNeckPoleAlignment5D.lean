import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Adapted pole alignment of the two transverse hits, followed by a
uniform thin framing on a compact retained region. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

/-- A symmetric pair of transverse hit parameters can be placed at the
north and south poles by an orientation-preserving sphere diffeomorphism.
Equatorial parameters remain on the equator. -/
theorem exists_mobiusAlignHitPair
    (a b : SphereS2) (ha0 : a.1 0=0) (hb0 : b.1 0=0)
    (hy : a.1 1=b.1 1) (hz : a.1 2= -b.1 2) (hpos : 0<a.1 2) :
    ∃ Φ : SmoothS2Diffeo, Φ.toHomeomorph northPoleS2=a ∧
      Φ.toHomeomorph southPoleS2=b ∧
      (∀ w : SphereS2, w.1 2=0 ↔ (Φ.toHomeomorph w).1 2=0) := by
  let μ := a.1 1
  have hsq : μ^2+a.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp a.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs,sq_abs,one_pow,ha0,zero_pow (by decide : (2:ℕ)≠0),zero_add] at h
    exact h
  have hμ : |μ|<1 := by
    nlinarith [sq_abs μ,abs_nonneg μ,sq_pos_of_pos hpos]
  obtain ⟨Φ,hΦ,_⟩ := exists_mobiusBoostYDiffeo hμ
  have hs : Real.sqrt (1-μ^2)=a.1 2 := by
    rw [show 1-μ^2=a.1 2^2 by linarith,Real.sqrt_sq hpos.le]
  refine ⟨Φ,?_,?_,?_⟩
  · apply Subtype.ext
    change Φ.toFun northPoleS2.1=a.1
    rw [hΦ]
    ext i;fin_cases i
    · simp [mobiusBoostY,northPoleS2,ha0]
    · simp [mobiusBoostY,northPoleS2,μ]
    · simp [mobiusBoostY,northPoleS2,hs]
  · apply Subtype.ext
    change Φ.toFun southPoleS2.1=b.1
    rw [hΦ]
    ext i;fin_cases i
    · simp [mobiusBoostY,southPoleS2,hb0]
    · simpa [mobiusBoostY,southPoleS2,μ] using hy
    · simp [mobiusBoostY,southPoleS2,hs,hz]
  · intro w
    change w.1 2=0 ↔ (Φ.toFun w.1) 2=0
    rw [hΦ]
    change w.1 2=0 ↔ Real.sqrt (1-μ^2)*w.1 2/(1+μ*w.1 1)=0
    rw [div_eq_zero_iff,mul_eq_zero]
    have h1 : Real.sqrt (1-μ^2)≠0 := by rw [hs];exact hpos.ne'
    have hd : 1+μ*w.1 1≠0 := (mobiusBoostY_denom_pos hμ).ne'
    simp [h1,hd]

/-- Over any compact parameter set whose core avoids a closed obstacle,
the original framing can be restricted to a uniform positive normal
radius without touching that obstacle. The bound is downward closed;
this allows a common choice for the two necks. -/
theorem exists_annular_thin_width_of_compact_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (L : AnnularCInfFramedSphere M K)
    {B : Set SphereS2} (hB : IsCompact B) {Z : Set M} (hZ : IsClosed Z)
    (hcore : ∀ w∈B,L.core w∉Z) :
    ∃ η > (0:ℝ), ∀ (r : ℝ) (hr : 0<r) (hrη : r≤η) (hr₁ : r≤1),
      ∀ w∈B, ∀ v : ClosedD2,
        L.extMap (w.1,r • v.1) ∉ Z := by
  let z : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let A : Set (SphereS2 × ClosedD2) := B ×ˢ {z}
  let U : Set (SphereS2 × ClosedD2) := L.framing ⁻¹' Zᶜ
  have hU : IsOpen U := hZ.isOpen_compl.preimage L.framing.continuous
  have hAc : IsCompact A := hB.prod isCompact_singleton
  have hAU : A⊆U := by
    rintro ⟨w,v⟩ ⟨hw,hv⟩
    have he : v=z := Set.mem_singleton_iff.mp hv
    subst v
    exact hcore w hw
  obtain ⟨d,hd,hthin⟩ := hAc.exists_thickening_subset_open hU hAU
  refine ⟨d/2,by linarith,?_⟩
  intro r hr hrη hr₁ w hw v
  have hn : ‖r • v.1‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hr.le).trans
      (by simpa using hr₁)
  let v' : ClosedD2 := ⟨r • v.1,mem_closedBall_zero_iff.mpr hn⟩
  have hm : (w,v') ∈ Metric.thickening d A := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(w,z),⟨hw,rfl⟩,?_⟩
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    refine ⟨hd,?_⟩
    change dist (r • v.1) (0:Euc 2)<d
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hr.le).trans
      (by simpa using hrη)).trans_lt (by linarith)
  have hgood : L.framing (w,v') ∉ Z := hthin hm
  rw [L.extMap_eq w v']
  exact hgood

#print axioms exists_mobiusAlignHitPair
#print axioms exists_annular_thin_width_of_compact_core

end Poincare4DModern.Outer
