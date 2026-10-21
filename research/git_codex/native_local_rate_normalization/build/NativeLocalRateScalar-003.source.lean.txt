import NativeLocalRateTarget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateScalar

def denominator (r phi : ℝ) : ℝ := (1-phi)+phi*(-r)
def scalar (r phi : ℝ) : ℝ := (denominator r phi)⁻¹

/-- Globally nonsingular reciprocal: strict positivity includes phi=1. -/
theorem denominator_bounds {r phi : ℝ} (hr : -1≤r ∧ r≤0) (hp : 0≤phi ∧ phi≤1)
    (hneg : phi = 1 → r < 0) : 0<denominator r phi ∧ denominator r phi≤1 ∧ -r≤denominator r phi := by
  have hm := mul_nonneg hp.1 (neg_nonneg.mpr hr.2)
  have hm' := mul_nonneg hp.1 (by linarith [hr.1] : 0≤1+r)
  have hm'' := mul_nonneg (by linarith [hp.2] : 0≤1-phi) (by linarith [hr.1] : 0≤1+r)
  have hd : 0<denominator r phi := by
    by_cases h : phi<1
    · dsimp [denominator];linarith
    · have he : phi=1 := le_antisymm hp.2 (le_of_not_gt h)
      have hn := hneg he
      simp only [denominator,he,sub_self,one_mul,zero_add]
      linarith
  exact ⟨hd,by dsimp [denominator];nlinarith,by dsimp [denominator];nlinarith⟩

theorem scalar_bounds {r phi : ℝ} (hr : -1≤r ∧ r≤0) (hp : 0≤phi ∧ phi≤1)
    (hneg : phi = 1 → r < 0) : 1≤ scalar r phi ∧ -1≤ scalar r phi*r ∧ scalar r phi*r≤0 := by
  obtain ⟨hd,hd1,hdr⟩ := denominator_bounds hr hp hneg
  refine ⟨(one_le_inv₀ hd).mpr hd1,?_,mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) hr.2⟩
  change -1≤(denominator r phi)⁻¹*r
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hd).mpr
  linarith

theorem scalar_zero (r : ℝ) : scalar r 0=1 := by simp [scalar,denominator]
theorem normalized_unit_of_rate (phi : ℝ) : scalar (-1) phi*(-1)= -1 := by
  have hd : denominator (-1) phi=1 := by dsimp [denominator];ring
  simp [scalar,hd]
theorem normalized_unit_of_one {r : ℝ} (hr : r<0) : scalar r 1*r= -1 := by
  simp only [scalar,denominator,sub_self,one_mul,zero_add]
  field_simp [hr.ne]

section Functions
variable {X : Type*} [TopologicalSpace X] {r phi : X→ℝ}

/-- Compact support of phi yields a finite UNIFORM bound and a positive
uniform denominator lower bound, without an assumption on the old field. -/
theorem uniform_bounds (hr : Continuous r) (hp : Continuous phi)
    (hc : IsCompact (tsupport phi)) (hpos : ∀ x,0<denominator (r x) (phi x)) :
    ∃ B : ℝ,1≤B ∧ (∀ x,scalar (r x) (phi x)≤B) ∧
      0<B⁻¹ ∧ ∀ x,B⁻¹≤denominator (r x) (phi x) := by
  have hd : Continuous (fun x=>denominator (r x) (phi x)) :=
    (continuous_const.sub hp).add (hp.mul hr.neg)
  have hl : Continuous (fun x=>scalar (r x) (phi x)) := hd.inv₀ (fun x=>(hpos x).ne')
  obtain ⟨b,hb⟩ := (hc.image hl).bddAbove
  let B := max 1 b
  have hB1 : 1≤B := le_max_left _ _
  have hB : 0<B := lt_of_lt_of_le zero_lt_one hB1
  have hbound : ∀ x,scalar (r x) (phi x)≤B := by
    intro x
    by_cases hx : x∈tsupport phi
    · exact (hb ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,scalar_zero]
      exact hB1
  refine ⟨B,hB1,hbound,inv_pos.mpr hB,?_⟩
  intro x
  have h := hbound x
  change (denominator (r x) (phi x))⁻¹≤B at h
  exact (inv_le_comm₀ (hpos x) hB).mp h

theorem scalar_support_subset : tsupport (fun x=>scalar (r x) (phi x)-1)⊆tsupport phi := by
  apply closure_minimal _ (isClosed_tsupport phi)
  intro x hx
  apply subset_tsupport phi
  intro he
  exact hx (by
    change scalar (r x) (phi x)-1=0
    rw [he,scalar_zero,sub_self])

theorem scalar_eventually_one {x : X} (hx : x∉tsupport phi) :
    (fun y=>scalar (r y) (phi y))=ᶠ[𝓝 x] (fun _=>1) := by
  filter_upwards [(isClosed_tsupport phi).isOpen_compl.mem_nhds hx] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy,scalar_zero]
end Functions
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateScalar
