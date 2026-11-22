import E1ANativeChart
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport
open DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Manifold.RegularZero
open DifferentialGeometry.Topology

def shellOne : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm

@[simp] theorem shellOne_coord (r : ℝ) : shellOne r 0 = r := rfl

def shellNormal : ShellE →L[ℝ] ℝ :=
  shellOne.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem shellNormal_apply (z : ShellE) : shellNormal z = z.2 0 := rfl

def shellFour : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] Euclidean4 :=
  (Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)).trans (EuclideanSpace.equiv (Fin 4) ℝ).symm

@[simp] theorem shellFour_coord (t : ℝ) (u : Fin 3 → ℝ) : shellFour (t,u) 0 = t := by
  simp [shellFour]

private def shellPairLinear (sgn : ℝ ≃L[ℝ] ℝ) :
    ((ℝ × ℝ) × (Fin 3 → ℝ)) ≃L[ℝ] ShellE :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Fin 3 → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin 3 → ℝ))).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ (Fin 3 → ℝ) ℝ).symm.trans
        ((((sgn.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans shellFour)).prodCongr shellOne)))

theorem e1a_pair_coordinates {V : Set ShellE} (hV : IsOpen V)
    {z : ShellE} (hz : z ∈ V) {g : ShellE → ℝ}
    (hg : ContDiffOn ℝ ∞ g V)
    (hr : Surjective (fderiv ℝ (fun u => (g u,shellNormal u)) z))
    (sgn : ℝ ≃L[ℝ] ℝ) :
    ∃ Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞,
      z ∈ Φ.source ∧ Φ.source ⊆ V ∧
        ∀ u ∈ Φ.source, (Φ u).1 0 = sgn (g u) ∧ (Φ u).2 0 = u.2 0 := by
  obtain ⟨Θ, hzΘ, hΘV, hΘ, _⟩ := exists_coordinates_finrank (n := ∞) (by simp)
    hV (hg.prodMk shellNormal.contDiff.contDiffOn) hz hr
  let L : (Fin (Module.finrank ℝ ShellE - Module.finrank ℝ (ℝ × ℝ)) → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ShellE,Euclidean4,Module.finrank_prod])
  let A := ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr L).trans (shellPairLinear sgn)
  let F := (sliceAffine A (0 : ShellE)).toPartialDiffeomorph
  let Φ := Θ.trans F
  refine ⟨Φ,⟨hzΘ,mem_univ _⟩,fun _ h => hΘV h.1,?_⟩
  intro u hu
  change (((A (Θ u) + 0 : ShellE).1 0 = _) ∧ ((A (Θ u) + 0 : ShellE).2 0 = _))
  simp [A,shellPairLinear,hΘ u]

theorem e1a_scalar_coordinates {V : Set ShellE} (hV : IsOpen V)
    {z : ShellE} (hz : z ∈ V) {g : ShellE → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) (hr : Surjective (fderiv ℝ g z))
    (sgn : ℝ ≃L[ℝ] ℝ) :
    ∃ Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞,
      z ∈ Φ.source ∧ Φ.source ⊆ V ∧
        ∀ u ∈ Φ.source, (Φ u).1 0 = sgn (g u) ∧ 0 < (Φ u).2 0 := by
  obtain ⟨Θ,hzΘ,hΘV,hΘ,hΘ0⟩ := exists_coordinates_finrank (n := ∞) (by simp) hV hg hz hr
  let L : (Fin (Module.finrank ℝ ShellE - Module.finrank ℝ ℝ) → ℝ) ≃L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ShellE,Euclidean4,Module.finrank_prod])
  let A : (ℝ × (Fin (Module.finrank ℝ ShellE - Module.finrank ℝ ℝ) → ℝ)) ≃L[ℝ] ShellE :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L).trans
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Fin 3 → ℝ)).symm.trans (shellPairLinear sgn))
  let F := (sliceAffine A (0, shellOne 1)).toPartialDiffeomorph
  let Φ := Θ.trans F
  have hr₁ (u : ShellE) : (Φ u).1 0 = sgn (g u) := by
    change (A (Θ u) + (0,shellOne 1) : ShellE).1 0 = _
    simp [A,shellPairLinear,hΘ u] <;> rfl
  have hr₂ (u : ShellE) : (Φ u).2 0 = (L (Θ u).2).1 + 1 := by
    change (A (Θ u) + (0,shellOne 1) : ShellE).2 0 = _
    simp [A,shellPairLinear,PiLp.add_apply] <;> rfl
  let D : Set ShellE := {u | 0 < (L (Θ u).2).1 + 1}
  have hopen : IsOpen (Θ.source ∩ D) := by
    have hd : IsOpen {v : ℝ × (Fin (Module.finrank ℝ ShellE - Module.finrank ℝ ℝ) → ℝ) |
        0 < (L v.2).1 + 1} := isOpen_lt continuous_const
      ((continuous_fst.comp (L.continuous.comp continuous_snd)).add continuous_const)
    exact Θ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Θ.open_source hd
  have hzD : z ∈ D := by simp [D,hΘ0]
  let Φ' := PartialDiffeomorph.restrict Φ (Θ.source ∩ D) hopen
  refine ⟨Φ',⟨⟨hzΘ,mem_univ _⟩,hzΘ,hzD⟩,fun _ h => hΘV h.1.1,?_⟩
  intro u hu
  exact ⟨hr₁ u, (hr₂ u).symm ▸ hu.2.2⟩

/-- The extension uses the actual nonnegative side of the native model. -/
theorem e1a_extend_native {V : Set ShellE} (hV : IsOpen V)
    {z : ShellE} (hz : z ∈ V) (hz₀ : z.2 0 = 0) {f : ShellE → ℝ}
    (hf : ContDiffOn ℝ ∞ f (V ∩ range nativeModel)) :
    ∃ A : Set ShellE, IsOpen A ∧ z ∈ A ∧ A ⊆ V ∧
      ∃ g : ShellE → ℝ, ContDiffOn ℝ ∞ g A ∧ EqOn g f (A ∩ range nativeModel) := by
  let L := (ContinuousLinearEquiv.refl ℝ Euclidean4).prodCongr shellOne
  have hr (u : Euclidean4 × ℝ) :
      L u ∈ range nativeModel ↔ u ∈ (univ : Set Euclidean4) ×ˢ Ici (0 : ℝ) := by
    rw [mem_native_range]
    simp [L]
  have hf' : ContDiffOn ℝ ∞ (f ∘ L) (L ⁻¹' V ∩ (univ : Set Euclidean4) ×ˢ Ici (0 : ℝ)) :=
    hf.comp L.contDiff.contDiffOn (fun u hu => ⟨hu.1,(hr u).2 hu.2⟩)
  have hLz : L (z.1,0) = z := by
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro i
      fin_cases i
      exact hz₀.symm
  obtain ⟨A, hA, ha, hAV, g, hg, hgf⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary
      (hV.preimage L.continuous) (by change L (z.1,0) ∈ V; rwa [hLz]) hf'
  let B := L.symm ⁻¹' A
  refine ⟨B,hA.preimage L.symm.continuous,?_,?_,g ∘ L.symm,?_,?_⟩
  · change L.symm z ∈ A
    rwa [← hLz,L.symm_apply_apply]
  · intro u hu
    have h := hAV hu
    change L (L.symm u) ∈ V at h
    rwa [L.apply_symm_apply] at h
  · exact hg.comp L.symm.contDiff.contDiffOn (fun _ h => h)
  · intro u hu
    have h := hgf (show L.symm u ∈ A ∩ (univ : Set Euclidean4) ×ˢ Ici (0 : ℝ) from
      ⟨hu.1,(hr _).1 (by rw [L.apply_symm_apply]; exact hu.2)⟩)
    change g (L.symm u) = f (L (L.symm u)) at h
    rwa [L.apply_symm_apply] at h

end Poincare4D.H2F
