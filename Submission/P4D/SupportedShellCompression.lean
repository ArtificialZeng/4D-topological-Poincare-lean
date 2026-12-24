import Submission.P4D.Port436
import Submission.P4D.DerivedCellRelativeComparison
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A supported outward move of the actual punctured unit ball. The original
outer sphere and a whole open neighborhood of it are fixed. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open DifferentialGeometry.Topology
namespace LashofOriginalPuncturedTopcell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A neighborhood of the entire unit sphere contains a whole inner collar. -/
theorem exists_inner_collar (V : Set E4) (hV : IsOpen V)
    (hSphere : sphere (0 : E4) 1 ⊆ V) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ a : ℝ, ρ < a ∧ a < 1 ∧
      ∀ x : E4, a ≤ ‖x‖ → ‖x‖ ≤ 1 → x ∈ V := by
  let K : Set E4 := (closedBall (0 : E4) 1 ∩ Vᶜ) ∪ {0}
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : E4) 1).inter_right hV.isClosed_compl).union isCompact_singleton
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn
    (show K.Nonempty from ⟨0,Or.inr (mem_singleton 0)⟩) continuous_norm.continuousOn
  have hx1 : ‖x‖ < 1 := by
    rcases hx with hx | hx
    · have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
      apply lt_of_le_of_ne hn
      intro he
      exact hx.2 (hSphere (by simpa only [mem_sphere,dist_zero_right] using he))
    · have hx0 : x = 0 := mem_singleton_iff.mp hx
      simp [hx0]
  let a : ℝ := (max ρ ‖x‖ + 1) / 2
  have hm : max ρ ‖x‖ < 1 := max_lt hρ hx1
  have hρa : ρ < a := by dsimp [a]; linarith [le_max_left ρ ‖x‖]
  have hxa : ‖x‖ < a := by dsimp [a]; linarith [le_max_right ρ ‖x‖]
  refine ⟨a,hρa,(by dsimp [a]; linarith),?_⟩
  intro y hay hy1
  by_contra hyV
  have hyK : y ∈ K := Or.inl ⟨mem_closedBall_zero_iff.mpr hy1,hyV⟩
  have hym : ‖y‖ ≤ ‖x‖ := hmax hyK
  linarith

/-- Unlike center compression, this sends the closed shell obtained by
removing the original open rho-ball toward its original outer sphere. -/
theorem exists_supported_shell_compression (V : Set E4) (hV : IsOpen V)
    (hSphere : sphere (0 : E4) 1 ⊆ V) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (e : E4 ≃ₜ E4) (b : ℝ),
      0 < b ∧ b < 1 ∧
      e '' closedBall (0 : E4) 1 = closedBall 0 1 ∧
      MapsTo e (closedBall (0 : E4) 1 \ ball 0 ρ) V ∧
      (∀ x : E4, b ≤ ‖x‖ → e x = x) := by
  obtain ⟨a,hρa,ha1,hcollar⟩ := exists_inner_collar V hV hSphere hρ1
  let b : ℝ := (a+1)/2
  have hab : a < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hb : 0 < b := (hρ.trans hρa).trans hab
  obtain ⟨d,_hzero,hsmall,hout⟩ :=
    exists_radial_compression_supported (E := E4)
      (δ := ρ/2) (ε := ρ) (R := a) (S := b)
      (half_pos hρ) (by linarith) hρa hab
  let e := d.symm
  have hefix (x : E4) (hx : b ≤ ‖x‖) : e x = x := by
    apply d.injective
    exact (d.apply_symm_apply x).trans (hout x hx).symm
  have hcore (x : E4) (hx : ‖x‖ ≤ 1) : ‖e x‖ ≤ 1 := by
    by_contra he
    have hxout : b ≤ ‖e x‖ := hb1.le.trans (le_of_lt (lt_of_not_ge he))
    have hback : d (e x) = e x := hout _ hxout
    have hxe : x = e x := (d.apply_symm_apply x).symm.trans hback
    exact he (hxe ▸ hx)
  have hdcore (x : E4) (hx : ‖x‖ ≤ 1) : ‖d x‖ ≤ 1 := by
    by_contra hd
    have h := hefix (d x) (hb1.le.trans (le_of_lt (lt_of_not_ge hd)))
    have heq : x = d x := (d.symm_apply_apply x).symm.trans h
    exact hd (heq ▸ hx)
  refine ⟨e,b,hb,hb1,?_,?_,hefix⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_closedBall_zero_iff.mpr (hcore y (mem_closedBall_zero_iff.mp hy))
    · intro hx
      exact ⟨d x,mem_closedBall_zero_iff.mpr (hdcore x (mem_closedBall_zero_iff.mp hx)),
        d.symm_apply_apply x⟩
  · intro x hx
    apply hcollar
    · by_contra he
      have hesmall : e x ∈ closedBall (0 : E4) a :=
        mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge he))
      have hsmall' := hsmall hesmall
      rw [d.apply_symm_apply] at hsmall'
      exact hx.2 hsmall'
    · exact hcore x (mem_closedBall_zero_iff.mp hx.1)

#print axioms exists_inner_collar
#print axioms exists_supported_shell_compression
end LashofOriginalPuncturedTopcell
