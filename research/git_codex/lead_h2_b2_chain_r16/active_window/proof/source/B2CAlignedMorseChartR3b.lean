import B2CBirthCoordinateChartR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

theorem b2c_norm_le_morseNorm (y : E5) : ‖y‖ ≤ morseNorm 5 y := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 y) i

def birthMorseIndexR3b (upper : Bool) : ℕ := if upper then 3 else 2

/-- Aligned normal charts for the literal cubic. Every transverse axis
is retained with its original ordering by sign, recorded by the explicit
Euclidean change of coordinates. -/
theorem exists_aligned_morse_chartR3b {H M : Type} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E5 H}
    {f : M → ℝ} (e : PartialDiffeomorph 𝓘(ℝ,E5) I E5 M ∞)
    {r : ℝ} (hr : 0 < r) (upper : Bool) (h₀ : ℝ)
    (O : Set E5) (hO : IsOpen O) (hsrc : O ⊆ e.source)
    (hc : axis (birthCenterR3b r upper) ∈ O)
    (hform : ∀ y ∈ O, f (e y) = h₀ + birth (3*r^2) y)
    (hindex : morseIndex I f (e (axis (birthCenterR3b r upper))) = birthMorseIndexR3b upper) :
    ∃ (d : MorseNormalChart I f (e (axis (birthCenterR3b r upper))))
      (n : PartialDiffeomorph 𝓘(ℝ,E5) 𝓘(ℝ,E5) E5 E5 ∞),
      d.χ = (n.symm.trans e).toOpenPartialHomeomorph ∧
      n.source ⊆ O ∧ (n : E5 → E5) = birthNormalCoordR3b r upper ∧
      (∀ y ∈ n.source, |y 0 - birthCenterR3b r upper| < r) ∧
      d.k = birthMorseIndexR3b upper ∧ 8*d.r₀ < d.R ∧
      d.χ '' ball 0 d.R' ⊆ e '' O := by
  obtain ⟨n,hnc,hnO,hn,hnax⟩ := exists_birth_normal_coordinate_chartR3b hr upper O hO hc
  let C := axis (birthCenterR3b r upper)
  let j := n.symm.trans e
  have hzero : n C = 0 := by rw [hn]; exact birthNormalCoord_centerR3b _ _
  have h0t : (0 : E5) ∈ n.target := hzero ▸ n.map_source hnc
  have hinv : n.symm 0 = C := by rw [← hzero]; exact n.toOpenPartialHomeomorph.left_inv hnc
  have hJ0 : (0 : E5) ∈ j.source := by
    refine ⟨h0t,?_⟩
    change n.symm 0 ∈ e.source
    rw [hinv]
    exact hsrc hc
  have hχ0 : j 0 = e C := congrArg e hinv
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp j.open_source 0 hJ0
  let k := birthMorseIndexR3b upper
  have hk : k ≤ 5 := by cases upper <;> decide
  have hheight : f (e C) = h₀ + if upper then 2*r^3 else -2*r^3 := by
    rw [hform C hc]
    cases upper <;> simp [C,birthCenterR3b,birth,axis] <;> ring
  have hnform (z : E5) (hz : z ∈ j.source) :
      f (j z) = morseNormalForm hk (f (e C)) z := by
    have hnz := n.toOpenPartialHomeomorph.map_target hz.1
    have he : birthNormalCoordR3b r upper (n.symm z) = z := by
      rw [← hn]
      exact n.toOpenPartialHomeomorph.right_inv hz.1
    have hf := birthNormalCoord_quadraticR3b r upper (n.symm z)
      (birthFactor_posR3b hr (hnax _ hnz)).le
    rw [he] at hf
    change f (e (n.symm z)) = _
    rw [hform (n.symm z) (hnO hnz),hheight,hf]
    have shift {m : ℕ} (hm : m ≤ 5) (c : ℝ) :
        h₀ + morseNormalForm hm c z = morseNormalForm hm (h₀ + c) z := by
      unfold morseNormalForm
      ring
    cases upper
    · exact shift (by decide : 2 ≤ 5) (-2*r^3)
    · exact shift (by decide : 3 ≤ 5) (2*r^3)
  let d : MorseNormalChart I f (e C) := {
    k := k
    hk := hk
    hkidx := hindex
    χ := j.toOpenPartialHomeomorph
    R := s/2
    R' := s
    r₀ := s/32
    hr₀ := by positivity
    hr₀R := by linarith
    hRR' := by linarith
    hχ0 := hχ0
    hball := hball
    hsrc := fun y hy => hball (by
      rw [mem_ball,dist_zero_right]
      have h := (b2c_norm_le_morseNorm y).trans hy
      linarith)
    hnorm := fun y hy => hnform y (hball (by
      rw [mem_ball,dist_zero_right]
      have h := (b2c_norm_le_morseNorm y).trans hy
      linarith))
    hχ := j.contMDiffOn.mono hball
    hχsymm := j.symm.contMDiffOn.mono (fun _ hy => by
      obtain ⟨y,hy,rfl⟩ := hy
      exact j.toOpenPartialHomeomorph.map_source (hball hy)) }
  refine ⟨d,n,rfl,hnO,hn,hnax,rfl,by dsimp [d]; linarith,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨n.symm z,hnO (n.toOpenPartialHomeomorph.map_target (hball hz).1),rfl⟩

end Poincare4D.B2S
