import KPlateauSmoothCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKIsotopyNativeZeroJet
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy ActualNativeNormalLinearization

/-- The actual retained-shear triangular derivative; all maps are REAL linear. -/
def triangularJet (A B : ℂ →L[ℝ] ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.fst ℝ ℂ ℂ) + A.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
    (B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

lemma triangularJet_invertible (A B : ℂ →L[ℝ] ℂ) (hB : B.IsInvertible) :
    (triangularJet A B).IsInvertible := by
  obtain ⟨b,hb⟩ := hB
  have hinj : Injective (triangularJet A B) := by
    intro p q hpq
    have h2 : p.2 = q.2 := b.injective (by
      change b.toContinuousLinearMap p.2 = b.toContinuousLinearMap q.2
      rw [hb]
      exact congrArg Prod.snd hpq)
    have h1 := congrArg Prod.fst hpq
    change p.1 + A p.2 = q.1 + A q.2 at h1
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  have hsurj : Surjective (triangularJet A B) := by
    intro p
    refine ⟨(p.1-A (b.symm p.2),b.symm p.2),?_⟩
    apply Prod.ext
    · change (p.1-A (b.symm p.2)) + A (b.symm p.2) = p.1
      exact sub_add_cancel _ _
    · change B (b.symm p.2) = p.2
      rw [←hb]
      exact b.apply_symm_apply p.2
  let L := ContinuousLinearEquiv.ofBijective (triangularJet A B)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨L,rfl⟩

/-- Derivatives of z-dependent coefficients vanish when multiplied by the
zero normal input; no coefficient derivative is discarded away from zero. -/
lemma coefficient_apply_zero_hasFDeriv {A : ℂ × ℂ → ℂ →L[ℝ] ℂ} {z : ℂ}
    (hA : DifferentiableAt ℝ A (z,0)) :
    HasFDerivAt (fun p : ℂ × ℂ => A p p.2)
      ((A (z,0)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z,0) := by
  have h := hA.hasFDerivAt.clm_apply (hasFDerivAt_snd (𝕜 := ℝ))
  have heq : (A (z,0)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) +
      (fderiv ℝ A (z,0)).flip (0:ℂ) =
      (A (z,0)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := by
    apply ContinuousLinearMap.ext
    intro p
    change (A (z,0)) p.2 + (fderiv ℝ A (z,0) p) 0 = (A (z,0)) p.2
    rw [map_zero,add_zero]
  rw [heq] at h
  exact h

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
variable (E : FullFootNormalData F e N center r coordRadius right)
  (K : FootProductReparam E) (J : KZeroJetData E K)

omit [T2Space X] in
lemma k_jet_path_zero_hasFDeriv (t : ℝ) {z : ℂ} (hz : z ∈ ball center J.expanded) :
    HasFDerivAt (fun p => kJetPath K.K center (t,p))
      (triangularJet (gaugeTime t • kShear K.K z)
        (kNormal K.K (radialSource center t z))) (z,0) := by
  have hs : DifferentiableAt ℝ (fun p : ℂ × ℂ => kShear K.K p.1) (z,0) :=
    (((J.shear_smooth.contDiffAt (K.base_open.mem_nhds (J.expanded_in hz))).comp
      (z,(0:ℂ)) contDiffAt_fst).differentiableAt (by simp))
  have hrad : ContDiff ℝ ∞ (fun p : ℂ × ℂ => radialSource center t p.1) :=
    (radialSource_smooth center).comp (contDiff_const.prodMk contDiff_fst)
  have hn0 : ContDiffAt ℝ ∞ (kNormal K.K) (radialSource center t z) :=
    J.normal_smooth.contDiffAt
      (K.base_open.mem_nhds (J.expanded_in (J.radial_in t z hz)))
  have hn : DifferentiableAt ℝ (fun p : ℂ × ℂ =>
      kNormal K.K (radialSource center t p.1)) (z,0) :=
    (hn0.comp (f := fun p : ℂ × ℂ => radialSource center t p.1)
      (g := kNormal K.K) (z,(0:ℂ)) hrad.contDiffAt).differentiableAt (by simp)
  have hs' := coefficient_apply_zero_hasFDeriv hs
  have hn' := coefficient_apply_zero_hasFDeriv hn
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ)).add (hs'.const_smul (gaugeTime t))).prodMk hn'
  have heq : ((ContinuousLinearMap.fst ℝ ℂ ℂ) + gaugeTime t •
      ((kShear K.K z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
      ((kNormal K.K (radialSource center t z)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) =
      triangularJet (gaugeTime t • kShear K.K z) (kNormal K.K (radialSource center t z)) := by
    ext p <;> rfl
  rw [heq] at hd
  exact hd

omit [T2Space X] in
lemma k_radial_normal_invertible (t : ℝ) {z : ℂ} (hz : z ∈ ball center J.expanded) :
    (kNormal K.K (radialSource center t z)).IsInvertible := by
  have hrad := J.expanded_in (J.radial_in t z hz)
  let b := (centerNormal E).trans (E.normal ⟨radialSource center t z,K.base_subset hrad⟩).symm
  refine ⟨b,?_⟩
  ext w
  exact (J.normal_formula (radialSource center t z) hrad w).symm

omit [T2Space X] in
lemma k_isotopy_early_zero_jet (t : ℝ) (ht : t ≤ 1/2)
    {z : ℂ} (hz : z ∈ ball center J.expanded) :
    fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) =
      triangularJet (gaugeTime t • kShear K.K z) (kNormal K.K (radialSource center t z)) := by
  have hfun : (fun p => kIsotopy K.K center (t,p)) =
      (fun p => kJetPath K.K center (t,p)) := by
    funext p
    simp [kIsotopy,nonlinearTime_early ht]
  rw [hfun]
  exact (k_jet_path_zero_hasFDeriv E K J t hz).fderiv

end Poincare4D.ActualKIsotopyNativeZeroJet
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_early_zero_jet
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.k_radial_normal_invertible
