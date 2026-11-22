import GPLRow3FaceRim
import GPLRow3ResidentFace
import GPLRow3ResidentChart
import GPLRow3ResidentObstruction

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- At each second phase, a point of the literal marked torus is
retained in the finite complement, with its original inward chart. -/
theorem row3Rim_exists_resident (Q : LevelTree) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, row3InwardStripMap Q a (row3StripTorusPoint u w) ∈
      interior (range (row3InwardStripMap Q a)) := by
  obtain ⟨u,hu⟩ := row3Rim_exists_misses_attach (Q.sign 1 a.1) a.2 w
  exact ⟨u,row3Rim_resident_of_misses_seams a u w
    (row3Rim_not_blockOutside (Q.sign 1 a.1) a.2 u w) hu⟩

/-- At each original second coordinate one marked point lies outside
the target of every Euclidean open chart in the actual finite complement. -/
theorem row3Torus_exists_no_open_chart {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, ∀ c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q),
      R.torus a.1 a.2 (u,w) ∉ c.target := by
  obtain ⟨u,hu⟩ := row3Rim_exists_resident Q a w
  refine ⟨u,?_⟩
  intro c hc
  apply row3Rim_no_open_chart_of_resident a u w hu c
  simpa only [row3InwardStrip_torus_read R a u w] using hc

/-- The actual extension premise of the earlier collared tube theorem
contradicts the retained geometry on the literal compression rim. -/
theorem row3CollaredTube_extension_impossible {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) :
    ¬ ∃ c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q),
      (∀ u : S1, ((u : ℂ), ((R.compression a.1 a.2).phase : ℂ)) ∈ c.source) ∧
      (∀ z : row3InwardStrip, z.val ∈ c.source → c z.val = row3InwardStripMap Q a z) := by
  rintro ⟨c,hc,hext⟩
  obtain ⟨u,hu⟩ := row3Rim_exists_resident Q a (R.compression a.1 a.2).phase
  exact row3Rim_no_extension_of_resident a u _ hu c (hc u) hext

/-- The source and torus fields alone preclude an open normal tube
for any cap on this exact Row3 torus. -/
theorem row3NormalTube_isEmpty {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (K : TorusCompression (R.torus a.1 a.2)) (δ : ℝ) :
    IsEmpty (CompressionNormalTube K δ) := by
  constructor
  intro A
  obtain ⟨u,hu⟩ := row3Torus_exists_no_open_chart R a K.phase
  have hz : |(0 : ℝ)| ≤ δ := by simpa using A.positive.le
  have hsrc := A.in_source u 0 0 hz hz
  have hread := A.torus_read u 0 hz
  simp only [compressionPhase_zero, add_zero, inv_one, one_smul] at hsrc hread
  have htarget := A.chart.map_source hsrc
  rw [hread] at htarget
  exact hu A.chart htarget

theorem row3CollaredNormalTube_isEmpty {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (δ : ℝ) :
    IsEmpty (CompressionNormalTube (row3CollaredCompression R a) δ) :=
  row3NormalTube_isEmpty R a (row3CollaredCompression R a) δ

end Poincare4D.Thm51Rows34
