import B2SNativeBirthAtRegularPoint
import NativeNormalCharts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S

/-- Negative gradient in the literal five birth coordinates. -/
def birthNegativeGradient (h : E5 → ℝ) (y : E5) : E5 :=
  fun i => -fderiv ℝ h y (Pi.single i 1)

theorem contDiff_birthNegativeGradient {h : E5 → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (birthNegativeGradient h) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  exact contDiff_pi.mpr (fun _ => (hd.clm_apply contDiff_const).neg)

theorem birthNegativeGradient_descends {h : E5 → ℝ} {y : E5}
    (hy : fderiv ℝ h y ≠ 0) : fderiv ℝ h y (birthNegativeGradient h y) < 0 := by
  classical
  let A := fderiv ℝ h y
  have hsum (v : E5) : (∑ i : Fin 5, v i • (Pi.single i 1 : E5)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hcoord : ∃ i : Fin 5, A (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply hy
    ext v
    change A v = 0
    calc
      A v = A (∑ i : Fin 5, v i • (Pi.single i 1 : E5)) := congrArg A (hsum v).symm
      _ = 0 := by simp [map_sum, map_smul, h]
  obtain ⟨i, hi⟩ := hcoord
  have hpos : 0 < ∑ j : Fin 5, (A (Pi.single j 1))^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  change A (birthNegativeGradient h y) < 0
  have heq : A (birthNegativeGradient h y) = -(∑ j : Fin 5, (A (Pi.single j 1))^2) := by
    calc
      _ = A (∑ j : Fin 5, birthNegativeGradient h y j • (Pi.single j 1 : E5)) :=
        congrArg A (hsum _).symm
      _ = -(∑ j : Fin 5, (A (Pi.single j 1))^2) := by
        simp [map_sum, map_smul, birthNegativeGradient, A, smul_eq_mul, pow_two,
          Finset.sum_neg_distrib]
  rw [heq]
  exact neg_neg_of_pos hpos

section Manifold

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E5 H} [IsManifold I ∞ M]

local notation "J" => 𝓘(ℝ,E5)

/-- The actual tangent push of a coordinate field. Its local assertions use
the open target of the given chart. -/
def birthChartPush (e : PartialDiffeomorph J I E5 M ∞) (Y : E5 → E5) (x : M) :
    TangentSpace I x :=
  (tangentMap J I e (⟨e.symm x, Y (e.symm x)⟩ : TangentBundle J E5)).2

theorem contMDiffOn_birthChartPush (e : PartialDiffeomorph J I E5 M ∞)
    {Y : E5 → E5} (hY : ContDiff ℝ ∞ Y) :
    ContMDiffOn I (I.prod J) ∞ (fun x => (⟨x, birthChartPush e Y x⟩ : TangentBundle I M)) e.target := by
  let liftY : E5 → TangentBundle J E5 := fun y => ⟨y, Y y⟩
  have hpair : ContMDiff J (J).tangent ∞
      (fun y : E5 => (show ModelProd E5 E5 from (y, Y y))) := by
    rw [ModelWithCorners.tangent, ← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk hY).contMDiff
  have hhomeo : ContMDiff (J).tangent (J).tangent ∞
      ((tangentBundleModelSpaceHomeomorph J).symm : ModelProd E5 E5 → TangentBundle J E5) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hlift : ContMDiff J (J).tangent ∞ liftY := by
    change ContMDiff J (J).tangent ∞
      ((tangentBundleModelSpaceHomeomorph J).symm ∘ (fun y : E5 => (y, Y y)))
    exact hhomeo.comp hpair
  intro x hx
  have hys : e.symm x ∈ e.source := e.map_target hx
  have hs : ContMDiffAt I J ∞ e.symm x := e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hx)
  have hT : ContMDiffAt (J).tangent I.tangent ∞ (tangentMap J I e) (liftY (e.symm x)) :=
    (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hys)).contMDiffAt_tangentMap (by simp)
  refine ((hT.comp x (hlift.contMDiffAt.comp x hs)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hx] with z hz
  exact congrArg (fun w : M => (⟨w, birthChartPush e Y z⟩ : TangentBundle I M)) (e.right_inv hz).symm

omit [IsManifold I ∞ M] in
theorem dfV_birthChartPush (e : PartialDiffeomorph J I E5 M ∞) (Y : E5 → E5)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) {y : E5} (hy : y ∈ e.source) :
    dfV I f (birthChartPush e Y) (e y) = fderiv ℝ (f ∘ e) y (Y y) := by
  have hv : birthChartPush e Y (e y) = mfderiv J I e y (Y y) :=
    congrArg (fun z : E5 => (mfderiv J I e z (Y z) : E5)) (e.left_inv hy)
  unfold dfV
  rw [hv]
  have hcomp := mfderiv_comp y ((hf (e y)).mdifferentiableAt (by simp))
    (e.mdifferentiableAt (by simp) hy)
  have hself : mfderiv J 𝓘(ℝ,ℝ) (f ∘ e) y = fderiv ℝ (f ∘ e) y := mfderiv_eq_fderiv
  exact DFunLike.congr_fun (hcomp.symm.trans hself) (Y y)

/-- A normalized chart on any admitted open neighborhood of the exact
critical point, preserving the index in the five-dimensional model. -/
theorem exists_birth_normal_chart {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    {p : M} (hp : I.IsInteriorPoint p) (hnd : IsNondegenerateCriticalPointAt I f p)
    {k : ℕ} (hk : k ≤ 5) (hidx : morseIndex I f p = k)
    (O : Set M) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ d : MorseNormalChart I f p, d.k = k ∧ d.χ '' Metric.ball 0 d.R' ⊆ O ∧
      ∀ y : E5, ‖y‖ < d.r₀ → morseNorm 5 y < d.R / 2 := by
  obtain ⟨c, hc, _, _, hcout, _, _⟩ :=
    Poincare4D.ProperMorseHandleCharts.exists_morse_chart_in I hf p hp k hk hnd hidx O hO hpO
  obtain ⟨d, hχ, hk', _, _⟩ :=
    Poincare4D.NativeRelativeCriticalSwap.exists_normal_chart_of_handle_chart c hc hidx 1 zero_lt_one
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp (isOpen_morseNorm_lt (n := 5) (d.R / 2))
    0 (by simpa only [mem_ofPred_eq, morseNorm_zero] using half_pos d.R_pos)
  let r := min s (d.R / 16)
  have hr : 0 < r := lt_min hs (div_pos d.R_pos (by norm_num))
  have hrR : 4 * r < d.R := by
    have h := min_le_right s (d.R / 16)
    change r ≤ d.R / 16 at h
    linarith [d.R_pos]
  let d' : MorseNormalChart I f p := {d with r₀ := r, hr₀ := hr, hr₀R := hrR}
  refine ⟨d', hk', ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    apply hcout
    change d.χ y ∈ c.χ.target
    rw [← hχ]
    exact d.χ.map_source (d.hball hy)
  · intro y hy
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    exact hy.trans_le (min_le_left _ _)

end Manifold
end Poincare4D.B2S
