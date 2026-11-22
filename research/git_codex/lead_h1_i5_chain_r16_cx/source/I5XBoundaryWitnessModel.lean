import I5XBoundaryFillObstruction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

def witnessU : Opens Euclidean4 := ⊤

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev witnessCylinderModel := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)

def witnessPoint (v : Euclidean4 × unitInterval) : W witnessU :=
  ⟨v, Or.inr (by trivial)⟩

theorem witnessPoint_smooth : ContMDiff witnessCylinderModel witnessCylinderModel ∞ witnessPoint := by
  apply (ContMDiff.subtypeVal_comp_iff
    (I := witnessCylinderModel) (I' := witnessCylinderModel)
    (CappedBoundary.cappedOpen witnessU) witnessPoint).mp
  exact contMDiff_id

def witnessBasePoint (v : Euclidean4) : witnessU := ⟨v, by trivial⟩

theorem witnessBasePoint_smooth : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) ∞ witnessBasePoint := by
  apply (ContMDiff.subtypeVal_comp_iff
    (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ,Euclidean4)) witnessU witnessBasePoint).mp
  exact contMDiff_id

def witnessCoord (i : Fin 4) : Euclidean4 →L[ℝ] ℝ := EuclideanSpace.proj i

def witnessNormal : Euclidean4 := EuclideanSpace.single 0 1

theorem witness_normal_coord : witnessCoord 0 witnessNormal = 1 := by
  simp [witnessCoord, witnessNormal]

def witnessDefining (x : W witnessU) : ℝ := witnessCoord 0 (x.val.1)

def witnessTail : Set (W witnessU) := {x | 0 ≤ witnessDefining x}

private theorem not_critical_of_affine_arc {E H M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (f : M → ℝ) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (a : ℝ → M) (ha : MDifferentiableAt 𝓘(ℝ) I a 0) (h₀ : a 0 = x) (b : ℝ)
    (hab : f ∘ a = fun t => b + t) :
    ¬ Morse.IsCriticalPointAt I f x := by
  intro h
  change mfderiv I 𝓘(ℝ) f x = 0 at h
  have hf' : MDifferentiableAt I 𝓘(ℝ) f (a 0) := h₀.symm ▸ hf
  have hzero : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ a) 0 = 0 := by
    rw [mfderiv_comp 0 hf' ha, h₀, h]
    ext v
    rfl
  have hOne : HasDerivAt (fun t : ℝ => b + t) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add b
  rw [hab, mfderiv_eq_fderiv, hOne.hasFDerivAt.fderiv] at hzero
  let e₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)
  let e₁ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (b + 0)
  have hz := DFunLike.congr_fun hzero (e₀.symm (1 : ℝ))
  change e₁.symm ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (e₀ (e₀.symm 1))) = 0 at hz
  have hbad : e₁.symm (1 : ℝ) = e₁.symm 0 := by simpa using hz
  exact one_ne_zero (e₁.symm.injective hbad)

theorem witnessDefining_smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ witnessDefining :=
  (witnessCoord 0).contDiff.contMDiff.comp
    (contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen witnessU)))

def boundaryWitnessNeat : NeatFrontier witnessU witnessTail where
  ρ := witnessDefining
  c := 0
  smooth := witnessDefining_smooth
  eq := rfl
  regular := by
    intro x _
    let a (t : ℝ) := witnessPoint (x.val.1 + t • witnessNormal, x.val.2)
    have hfirst : ContDiff ℝ ∞ (fun t : ℝ => x.val.1 + t • witnessNormal) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have ha : ContMDiff 𝓘(ℝ) nativeModel ∞ a :=
      witnessPoint_smooth.comp (hfirst.contMDiff.prodMk contMDiff_const)
    have h₀ : a 0 = x := by
      apply Subtype.ext
      simp [a, witnessPoint]
    apply not_critical_of_affine_arc nativeModel _ _ (witnessDefining_smooth.mdifferentiableAt (by simp))
      a (ha.mdifferentiableAt (by simp)) h₀ (witnessDefining x)
    funext t
    change witnessCoord 0 (x.val.1 + t • witnessNormal) = witnessCoord 0 x.val.1 + t
    rw [map_add, map_smul, witness_normal_coord, smul_eq_mul, mul_one]
  bottom_regular := by
    intro p _
    let a (t : ℝ) := p + t • witnessNormal
    have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hf : ContDiff ℝ ∞ (fun q : Euclidean4 => witnessDefining (bottom (witnessU : Set Euclidean4) q)) :=
      (witnessCoord 0).contDiff
    apply not_critical_of_affine_arc 𝓘(ℝ,Euclidean4) _ _ (hf.contMDiff.mdifferentiableAt (by simp))
      a (ha.contMDiff.mdifferentiableAt (by simp)) (by simp [a]) (witnessCoord 0 p)
    funext t
    change witnessCoord 0 (p + t • witnessNormal) = witnessCoord 0 p + t
    rw [map_add, map_smul, witness_normal_coord, smul_eq_mul, mul_one]
  top_regular := by
    intro p _
    let a (t : ℝ) := witnessBasePoint (p.val + t • witnessNormal)
    have hfirst : ContDiff ℝ ∞ (fun t : ℝ => p.val + t • witnessNormal) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ a := witnessBasePoint_smooth.comp hfirst.contMDiff
    have hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞
        (fun q : witnessU => witnessDefining (top (witnessU : Set Euclidean4) q)) :=
      (witnessCoord 0).contDiff.contMDiff.comp (contMDiff_subtype_val (U := witnessU))
    apply not_critical_of_affine_arc 𝓘(ℝ,Euclidean4) _ _ (hf.mdifferentiableAt (by simp))
      a (ha.mdifferentiableAt (by simp)) (Subtype.ext (by simp [a, witnessBasePoint])) (witnessCoord 0 p.val)
    funext t
    change witnessCoord 0 (p.val + t • witnessNormal) = witnessCoord 0 p.val + t
    rw [map_add, map_smul, witness_normal_coord, smul_eq_mul, mul_one]

end Poincare4D.H1.Handle.I5X
