import PCA2Separation
import PCA2Embedding
import PCA2Smooth

/-! Quantitative preparation for actual tubes. The final A2 implication is not proved here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
open Set Topology ThreeStageSmoothAtlas

/-- Choose a common junction profile and collar width that also fits the extended outside strip. -/
theorem prepare_uniform_tube (hJ : junctionUniformTarget) {n : ℕ}
    (sign : Fin n → Bool) (k : Fin n) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ (ρ b : ℝ) (P : UniformPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b),
      ExplicitFiniteGeneratorTubes.radius sign k < ρ ∧ ρ < 1 / 16 ∧
      ρ < BoundaryPeriodicFamily.outsideWidth ∧ P.ε ≤ ε₀ ∧
      ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ := by
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let R : ℝ := min (1 / 16) BoundaryPeriodicFamily.outsideWidth
  have hδ : 0 < δ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hδR : δ < R := lt_min (tube_radius_lt_sixteenth sign k) (seamRadius_lt_outsideWidth sign k)
  let ρ : ℝ := (δ + R) / 2
  have hδρ : δ < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ16 : ρ < 1 / 16 := hρR.trans_le (min_le_left _ _)
  have hρout : ρ < BoundaryPeriodicFamily.outsideWidth := hρR.trans_le (min_le_right _ _)
  let b : ℝ := min ε₀ ((ρ - δ) / 2)
  have hb : 0 < b := lt_min hε₀ (by positivity)
  obtain ⟨P⟩ := prepare_uniform hJ (sign k) δ ρ b hδ hδρ hρ16 hb
  have hb0 : b ≤ ε₀ := min_le_left _ _
  have hbρ : b ≤ (ρ - δ) / 2 := min_le_right _ _
  exact ⟨ρ, b, P, hδρ, hρ16, hρout, P.ε_le.trans hb0, by linarith [P.ε_le]⟩

/-- The remaining coordinate input is exactly the actual cone membership statement.
This constructor does not assert that analytic injectivity implies that membership. -/
def parameters_of_cones {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ρ b : ℝ}
    (P : UniformPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b)
    (hρout : ρ < BoundaryPeriodicFamily.outsideWidth)
    (hε : ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ)
    (hcone : ∀ j q, q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < P.η →
      jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j)) :
    PieceParameters sign k where
  ε := P.ε
  ε_pos := P.ε_pos
  η := P.η
  η_pos := P.η_pos
  η_small := P.η_small
  κ := P.κ
  lam := P.lam
  profile := P.profile
  small := P.ε_small
  fits := P.cone_fits
  outside_width := (hε.trans hρout).le
  cone_mem := hcone

/-- The six genuinely global geometric fields still needed for this explicit piecewise map. -/
structure ResidualGeometry {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) : Prop where
  inj : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε,
    ∀ q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε, pieceMap C N q = pieceMap C N q' →
      q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z
  emb : ∀ τ₀ : ℝ, IsOpenEmbedding
    (fun q : (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ₀ :
      Set (ℂ × ℂ)) => pieceMap C N q)
  boundary : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε,
    (pieceMap C N q ∈ FiniteKinkBoundary.boundarySet sign ↔ q.1.im = 0)
  off_tubes : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε,
    ∀ (count : Fin n → ℕ) (k' : Fin n) (a : FiniteKinkPorts.OuterTorus (count k')),
      pieceMap C N q = CoreFramedTubeBridge.explicitAttachMap sign count k' a →
        k' = k ∧ q ∈ SmoothStageLead.seamModelCore (ExplicitFiniteGeneratorTubes.radius sign k)
  off_outer : ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε,
    ∀ a : FiniteKinkPorts.OuterTorus n, pieceMap C N q ≠ FiniteCorrectedOuterMark.correctedMark sign a
  smooth_neg : ∀ (τ₀ : ℝ) (i : Option (FiniteKinkPorts.Label n)),
    compatOn (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) C.ε τ₀ => pieceMap C N p)
        (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
        (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k) C.ε τ₀ => pieceMap C N p)

/-- Actual collar assembly, conditional on explicitly named residual geometry. -/
def collar_of_residual {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (N : ℕ) (hε : C.ε < ExplicitFiniteGeneratorTubes.radius sign k) (R : ResidualGeometry C N) :
    ParentCollarR2 sign k N where
  ε := C.ε
  ε_pos := C.ε_pos
  ε_lt := hε
  ε_small := C.small
  η₀ := C.η
  η₀_pos := C.η_pos
  η₀_small := C.η_small
  κ := C.κ
  lam := C.lam
  lam_profile := C.profile
  cone_fits := C.fits
  G := pieceMap C N
  periodic := fun q _ => pieceMap_periodic C N q
  inj := R.inj
  emb := R.emb
  trace := fun q hq h0 hz => pieceMap_trace C N q hq h0 hz
  boundary := R.boundary
  off_tubes := R.off_tubes
  off_outer := R.off_outer
  local_formula := fun q hq hd hlo hhi => pieceMap_local_formula C N q hq hd hlo hhi
  outside_formula := fun q hq hd hlo hhi => pieceMap_outside_formula C N q hq hd hlo hhi
  cone_formula := fun j q hq hd hlo hhi => pieceMap_cone_formula C N j q hq hd hlo hhi
  smooth_neg := R.smooth_neg

/-- Explicit unproved assembly input: cone membership plus the six residual global fields.
It is a definition of a proposition, not an assumed axiom or a claimed producer. -/
def UniformAssemblyAvailable : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ρ b : ℝ)
    (P : UniformPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b)
    (hρout : ρ < BoundaryPeriodicFamily.outsideWidth)
    (hε : ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ),
    ∃ hcone : ∀ j q, q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      0 ≤ jSide j * (q.1.re - jTau j) → jSide j * (q.1.re - jTau j) < P.η →
      jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.lam P.η q) ∈ cReg (k, j),
      ResidualGeometry (parameters_of_cones P hρout hε hcone) N

/-- Conditional reduction only: the additional assembly proposition remains unproved. -/
theorem pcollA2TargetR2_of_junctionUniform_and_assembly
    (hJ : junctionUniformTarget) (hA : UniformAssemblyAvailable) : pcollA2TargetR2 := by
  intro n sign k N ε₀ hε₀
  obtain ⟨ρ, b, P, hδρ, hρ16, hρout, hεle, hεsub⟩ := prepare_uniform_tube hJ sign k ε₀ hε₀
  obtain ⟨hcone, hR⟩ := hA n sign k N ρ b P hρout hεsub
  exact ⟨collar_of_residual (parameters_of_cones P hρout hεsub hcone) N P.ε_lt hR, hεle⟩

end PCA2
end Poincare4D.ParentCollarLead
