import I3CInteriorLevelChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

/-- At a regular scalar crossing, the closed sublevel has a nontrivial
connected piece attached to the crossing inside any prescribed neighborhood. -/
theorem connected_sublevel_at_crossing {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    {t : ℝ} (hDer : deriv q t ≠ 0) {V : Set ℝ} (hV : IsOpen V) (htV : t ∈ V) :
    ∃ K : Set ℝ, IsConnected K ∧ t ∈ K ∧ (∃ u ∈ K, u ≠ t) ∧
      K ⊆ V ∩ {r | q r ≤ q t} := by
  let d := (LinearEquiv.smulOfNeZero ℝ ℝ (deriv q t) hDer).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt q (d : ℝ →L[ℝ] ℝ) t := by
    have hh := ((hq.contDiffAt (x := t)).hasStrictFDerivAt (by simp))
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro v
    change deriv q t * v = fderiv ℝ q t v
    have ee : v = v • (1:ℝ) := by simp
    conv_rhs => rw [ee,map_smul,smul_eq_mul]
    rw [mul_comm]
    rfl
  let H := hd.toOpenPartialHomeomorph q
  have htH : t ∈ H.source := hd.mem_toOpenPartialHomeomorph_source
  let T := V ∩ H.source
  have hT : IsOpen T := hV.inter H.open_source
  have hOT : IsOpen (H '' T) := H.isOpen_image_of_subset_source hT inter_subset_right
  have htO : q t ∈ H '' T := ⟨t,⟨htV,htH⟩,rfl⟩
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hOT (q t) htO
  let J := Icc (q t - ε/2) (q t)
  have hJ : J ⊆ H '' T := by
    intro x hx
    apply hεO
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hJT : J ⊆ H.target := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := hJ hx
    exact H.map_source hu.2
  let K := H.symm '' J
  have htJ : q t ∈ J := ⟨by linarith,le_rfl⟩
  have hf : (fun z => H.symm z) (q t) = t := H.left_inv htH
  refine ⟨K,(isConnected_Icc (by linarith)).image _ (H.symm.continuousOn.mono hJT),
    ⟨q t,htJ,hf⟩,?_,?_⟩
  · have hb : q t-ε/2 ∈ J := ⟨le_rfl,by linarith⟩
    refine ⟨H.symm (q t-ε/2), mem_image_of_mem _ hb,?_⟩
    intro he
    have hh := congrArg H he
    rw [H.right_inv (hJT hb)] at hh
    change q t-ε/2 = q t at hh
    linarith
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨x,hx,hEq⟩ := hJ hu
    have he : H.symm u = x := by rw [← hEq,H.left_inv hx.2]
    rw [he]
    refine ⟨hx.1,?_⟩
    change q x ≤ q t
    rw [show q x = u from hEq]
    exact hu.2

end Poincare4D.H1.Handle.I3C
