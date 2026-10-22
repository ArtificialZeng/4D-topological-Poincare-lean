import CompressionSphere

/-!
# CL-ACTUAL-TORUS-COMPRESSION-SPHERE, CP2: the actual compression sphere of the interior torus

We prove the frozen `actualCompressionTarget`, for the ORIGINAL `T`, `NoTerminalVertices T`, `v`, `j` and every
cut angle `β`.

- **The torus** is the SAME actual `innerTorPoint T v j`, as a continuous map into the actual
  `ThreeStageLowSpineComplement T` (`innerTorX`).
- **The cap is derived internally.** The proved all-loop π₁-zero (`innerPi1Zero_holds`) of the actual
  interior torus, applied to the cut loop `θ ↦ (phase θ, β)`, makes the cut generator null
  (`cutLoop_null`). Then `genericFromNull_holds` produces the cap `F` by SphereFilling, and the sphere `S`.
- **Non-triviality.** `S` maps the open cylinder `|h| < 1/2` injectively (`cylinder_injective`, together with
  the injectivity of the actual collar map). So `S` is not a constant sphere.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CompressionSphere

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle CellBoundary)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian (lineLoop ThreeStageLowSpineComplement)
open TorusNeighborhood (innerTorPoint unitDir)

/-- The actual interior torus as a map into the actual complement. -/
def innerTorX (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) :
    C(Circle × Circle, ThreeStageLowSpineComplement T) :=
  ⟨fun q => ⟨innerTorPoint T v j q, TorusNeighborhood.collarPoint_mem T v j _⟩,
    ((TorusNeighborhood.continuous_collarPoint T v j).comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- **The cut generator of the actual interior torus is null**, by the proved all-loop π₁-zero. -/
theorem cutLoop_null (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (j : Fin (T.kinkCount 1 v)) (β : Circle) : (lineLoop (innerTorX T v j) 1 β 1 0).Nullhomotopic := by
  let γ : C(loopCircle, Circle × Circle) := ⟨fun θ => (phaseCoordinate θ, β),
    phaseCoordinate.continuous.prodMk continuous_const⟩
  obtain ⟨H, hmem, h0, x, h1⟩ := TorusNeighborhood.innerPi1Zero_holds T hT v j γ
  have hx : x ∈ ThreeStageMeridian.threeStagePrefix T \ ThreeStageMeridian.lowSpine T := h1 0 ▸ hmem (1, 0)
  let G : ContinuousMap.Homotopy (lineLoop (innerTorX T v j) 1 β 1 0) (ContinuousMap.const _ ⟨x, hx⟩) :=
    { toFun := fun p => ⟨H p, hmem p⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun θ => by
        apply Subtype.ext
        change H (0, θ) = innerTorPoint T v j (1 * phaseCoordinate θ ^ (1 : ℤ), β * phaseCoordinate θ ^ (0 : ℤ))
        rw [h0, zpow_one, zpow_zero, one_mul, mul_one]
        rfl
      map_one_left := fun θ => Subtype.ext (h1 θ) }
  exact ⟨⟨x, hx⟩, ⟨G⟩⟩

theorem phase_inj_open {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (h : phaseCoordinate (a : loopCircle) = phaseCoordinate (b : loopCircle)) : a = b := by
  rw [phaseCoordinate_real, phaseCoordinate_real] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hπ := Real.pi_pos
  have hab : a - b = m := by
    have : 2 * Real.pi * (a - b) = 2 * Real.pi * m := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hm0 : m = 0 := by
    apply Int.abs_lt_one_iff.mp
    have : |(m : ℝ)| < 1 := by rw [← hab, abs_lt]; constructor <;> linarith
    exact_mod_cast this
  rw [hm0] at hab
  simp at hab
  linarith

theorem sxy_eq_smul_cylDir {p : CellBoundary 3} (hp : |sh p| ≤ 1 / 2) :
    sxy p = ‖sxy p‖ • ((cylDir p : Circle) : ℂ) := by
  rw [cylDir_eq hp]
  change sxy p = ‖sxy p‖ • (sxy p / (‖sxy p‖ : ℂ))
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sxy_ne_zero hp)))]

/-- The open cylinder parameters determine the sphere point. -/
theorem cylinder_injective (β : Circle) {p q : CellBoundary 3} (hp : |sh p| < 1 / 2) (hq : |sh q| < 1 / 2)
    (hd : cylDir p = cylDir q) (hφ : cylPhase β p = cylPhase β q) : p = q := by
  have hh : sh p = sh q := by
    have h1 := mul_left_cancel hφ
    rw [abs_lt] at hp hq
    have := phase_inj_open (by linarith) (by linarith) (by linarith) (by linarith) h1
    linarith
  have hn : ‖sxy p‖ = ‖sxy q‖ := by
    have h1 := norm_sxy_sq p
    have h2 := norm_sxy_sq q
    rw [hh, ← h2] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  have hxy : sxy p = sxy q := by
    rw [sxy_eq_smul_cylDir hp.le, sxy_eq_smul_cylDir hq.le, hn, hd]
  have hx : sx p = sx q := congrArg Complex.re hxy
  have hy : sy p = sy q := congrArg Complex.im hxy
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hh

/-- **CP2, the actual compression sphere.** -/
theorem actualCompression_holds : actualCompressionTarget := by
  intro T hT v j β
  obtain ⟨F, S, hbd, hcyl, hbot, htop, hcov⟩ :=
    genericFromNull_holds _ (innerTorX T v j) β (cutLoop_null T hT v j β)
  refine ⟨F, S, ⟨fun u => congrArg Subtype.val (hbd u), fun p hp => congrArg Subtype.val (hcyl p hp),
    fun p hp => congrArg Subtype.val (hbot p hp), fun p hp => congrArg Subtype.val (htop p hp), hcov⟩, ?_⟩
  intro p q hp hq hpq
  have e := congrArg Subtype.val ((hcyl p hp.le).symm.trans (hpq.trans (hcyl q hq.le)))
  have e2 := TorusNeighborhood.collarPoint_injective T v j e
  have e3 := congrArg Prod.fst e2
  exact cylinder_injective β hp hq (congrArg Prod.fst e3) (congrArg Prod.snd e3)

end Poincare4D.CompressionSphere
