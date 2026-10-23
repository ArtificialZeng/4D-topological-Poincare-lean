import SourceDomainStationaryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSourceLocalStationaryDiffeomorph
open CleanArcRealization WhitneyBoundaryRealization
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- The polynomial volume complement is smooth at the actual base point. -/
theorem contDiffAt_volumeComplement {u : ℝ → Fin 3 → FourSpace} {t : ℝ}
    (hu : ∀ i, ContDiffAt ℝ ∞ (fun s => u s i) t) :
    ContDiffAt ℝ ∞ (fun s => volumeComplement (u s)) t := by
  have hprod {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s,ContDiffAt ℝ ∞ (f i) t) :
      ContDiffAt ℝ ∞ (fun x => ∏ i ∈ s,f i x) t := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) t)
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).mul
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  have hdet {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
      (hM : ∀ i j, ContDiffAt ℝ ∞ (fun s => M s i j) t) :
      ContDiffAt ℝ ∞ (fun s => (M s).det) t := by
    simp only [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    exact contDiffAt_const.mul (hprod Finset.univ
      (fun i s => M s (σ i) i) (fun i _ => hM (σ i) i))
  have hcov (x : FourSpace) : ContDiffAt ℝ ∞ (fun s => volumeCovector (u s) x) t := by
    simp only [volumeCovector_apply,fourBasis.det_apply]
    apply hdet
    intro i j
    change ContDiffAt ℝ ∞ (fun s => fourBasis.equivFunL (![x,u s 0,u s 1,u s 2] j) i) t
    let L : FourSpace →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp fourBasis.equivFunL.toContinuousLinearMap
    change ContDiffAt ℝ ∞ (fun s => L (![x,u s 0,u s 1,u s 2] j)) t
    apply L.contDiff.contDiffAt.comp t
    fin_cases j
    · exact contDiffAt_const
    · exact hu 0
    · exact hu 1
    · exact hu 2
  apply ContDiffAt.sum
  intro i _
  exact (hcov (fourBasis i)).smul contDiffAt_const

/-- Smoothness of the actual determinant normal requires only local smoothness. -/
theorem contDiffAt_fourthDirection {δ S : Plane → FourSpace} {t : ℝ}
    (hδ : ContDiffAt ℝ ∞ δ (t : Plane)) (hS : ContDiffAt ℝ ∞ S (t : Plane)) :
    ContDiffAt ℝ ∞ (fourthDirection δ S) t := by
  apply contDiffAt_volumeComplement
  intro i
  fin_cases i
  · exact ((hδ.fderiv_right (by simp)).comp t Complex.ofRealCLM.contDiff.contDiffAt).clm_apply contDiffAt_const
  · exact ((hδ.fderiv_right (by simp)).comp t Complex.ofRealCLM.contDiff.contDiffAt).clm_apply contDiffAt_const
  · exact ((hS.fderiv_right (by simp)).comp t Complex.ofRealCLM.contDiff.contDiffAt).clm_apply contDiffAt_const

def localSheetRead : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (.fst ℝ Plane Plane)).prod (Complex.reCLM.comp (.snd ℝ Plane Plane)))

def localBaseRealRead : FourSpace →L[ℝ] Plane :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (.fst ℝ Plane Plane))

theorem localSheetRead_formula (p : FourSpace) : localSheetRead p=(⟨p.1.re,p.2.re⟩ : Plane) := by
  apply Complex.ext <;> simp [localSheetRead,Complex.equivRealProdCLM_symm_apply]

/-- Local regularity at an arbitrary point uses exactly the four actual reads. -/
theorem contDiffAt_movingBoundaryMap_of_reads {δ S : Plane → FourSpace} {p : FourSpace}
    (hδ : ContDiffAt ℝ ∞ δ p.1)
    (hSr : ContDiffAt ℝ ∞ S (localSheetRead p))
    (hδr : ContDiffAt ℝ ∞ δ (p.1.re : Plane))
    (hS : ContDiffAt ℝ ∞ S (p.1.re : Plane)) :
    ContDiffAt ℝ ∞ (movingBoundaryMap δ S) p := by
  have hSb : ContDiffAt ℝ ∞ S (localBaseRealRead p) := hS
  have hh := (((hδ.comp p contDiffAt_fst).add
    (hSr.comp p localSheetRead.contDiff.contDiffAt)).sub
    (hSb.comp p localBaseRealRead.contDiff.contDiffAt)).add
      ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).smul
        ((contDiffAt_fourthDirection hδr hS).comp p
          (Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_fst)))
  convert hh using 1
  apply funext
  intro q
  change movingBoundaryMap δ S q=δ q.1+S (localSheetRead q)-S (localBaseRealRead q)+
    q.2.im • fourthDirection δ S q.1.re
  rw [localSheetRead_formula]
  rfl

/-- The unchanged moving-boundary formula is smooth at the actual axis point. -/
theorem contDiffAt_movingBoundaryMap {δ S : Plane → FourSpace} {t : ℝ}
    (hδ : ContDiffAt ℝ ∞ δ (t : Plane)) (hS : ContDiffAt ℝ ∞ S (t : Plane)) :
    ContDiffAt ℝ ∞ (movingBoundaryMap δ S) (boundaryAxis t) := by
  have hSp : ContDiffAt ℝ ∞ S (localSheetRead (boundaryAxis t)) := by
    change ContDiffAt ℝ ∞ S (t : Plane)
    exact hS
  have hSr : ContDiffAt ℝ ∞ S (localBaseRealRead (boundaryAxis t)) := by
    change ContDiffAt ℝ ∞ S (t : Plane)
    exact hS
  have hh := (((hδ.comp (boundaryAxis t) contDiffAt_fst).add
    (hSp.comp (boundaryAxis t) localSheetRead.contDiff.contDiffAt)).sub
    (hSr.comp (boundaryAxis t) localBaseRealRead.contDiff.contDiffAt)).add
      ((Complex.imCLM.contDiff.contDiffAt.comp (boundaryAxis t) contDiffAt_snd).smul
        ((contDiffAt_fourthDirection hδ hS).comp (boundaryAxis t)
          (Complex.reCLM.contDiff.contDiffAt.comp (boundaryAxis t) contDiffAt_fst)))
  convert hh using 1
  apply funext
  intro p
  change movingBoundaryMap δ S p=δ p.1+S (localSheetRead p)-S (localBaseRealRead p)+
    p.2.im • fourthDirection δ S p.1.re
  rw [localSheetRead_formula]
  rfl

/-- The actual derivative is unchanged when global smoothness is removed. -/
theorem hasFDerivAt_movingBoundaryMap {δ S : Plane → FourSpace} {t : ℝ}
    (hδ : ContDiffAt ℝ ∞ δ (t : Plane)) (hS : ContDiffAt ℝ ∞ S (t : Plane)) :
    HasFDerivAt (movingBoundaryMap δ S)
      (movingBoundaryDerivative (fderiv ℝ δ (t : Plane)) (fderiv ℝ S (t : Plane))
        (fourthDirection δ S t)) (boundaryAxis t) := by
  have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := boundaryAxis t)
  have hsnd := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x := boundaryAxis t)
  have hδp : HasFDerivAt δ (fderiv ℝ δ (t : Plane)) (boundaryAxis t).1 :=
    (hδ.differentiableAt (by simp)).hasFDerivAt
  have hSp : HasFDerivAt S (fderiv ℝ S (t : Plane)) (localSheetRead (boundaryAxis t)) := by
    change HasFDerivAt S (fderiv ℝ S (t : Plane)) (t : Plane)
    exact (hS.differentiableAt (by simp)).hasFDerivAt
  have hSr : HasFDerivAt S (fderiv ℝ S (t : Plane)) (localBaseRealRead (boundaryAxis t)) := by
    change HasFDerivAt S (fderiv ℝ S (t : Plane)) (t : Plane)
    exact (hS.differentiableAt (by simp)).hasFDerivAt
  have hn := ((contDiffAt_fourthDirection hδ hS).differentiableAt (by simp)).hasFDerivAt.comp
    (boundaryAxis t) (Complex.reCLM.hasFDerivAt.comp (boundaryAxis t) hfst)
  have him := Complex.imCLM.hasFDerivAt.comp (boundaryAxis t) hsnd
  convert (((hδp.comp (boundaryAxis t) hfst).add (hSp.comp (boundaryAxis t) localSheetRead.hasFDerivAt)).sub
    (hSr.comp (boundaryAxis t) localBaseRealRead.hasFDerivAt)).add (him.smul hn) using 1
  · apply funext
    intro p
    change movingBoundaryMap δ S p=δ p.1+S (localSheetRead p)-S (localBaseRealRead p)+
      p.2.im • fourthDirection δ S p.1.re
    rw [localSheetRead_formula]
    rfl
  · ext p <;> simp [movingBoundaryDerivative,boundaryAxis] <;> rfl

theorem contDiffAt_stationaryBoundaryMap {δ S : Plane → FourSpace} {t : ℝ}
    (hδ : ContDiffAt ℝ ∞ δ (UpperArc.circle t)) (hS : ContDiffAt ℝ ∞ S (t : Plane)) :
    ContDiffAt ℝ ∞ (stationaryBoundaryMap δ S) (boundaryAxis t) := by
  have hrad : ContDiffAt ℝ ∞ (δ ∘ UpperArc.radial) (t : Plane) := by
    apply ContDiffAt.comp (t : Plane) _ UpperArc.contDiff_radial.contDiffAt
    simpa only [UpperArc.radial_real] using hδ
  have houter : ContDiffAt ℝ ∞ (movingBoundaryMap (δ ∘ UpperArc.radial) S)
      (swapBoundary (boundaryAxis t)) := by
    simpa only [swapBoundary_axis] using contDiffAt_movingBoundaryMap hrad hS
  exact houter.comp (boundaryAxis t) swapBoundary.contDiff.contDiffAt

theorem hasFDerivAt_stationaryBoundaryMap {δ S : Plane → FourSpace} {t : ℝ}
    (hδ : ContDiffAt ℝ ∞ δ (UpperArc.circle t)) (hS : ContDiffAt ℝ ∞ S (t : Plane)) :
    HasFDerivAt (stationaryBoundaryMap δ S)
      ((movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ S (t : Plane))
        (fourthDirection (δ ∘ UpperArc.radial) S t)).comp swapBoundary) (boundaryAxis t) := by
  have hrad : ContDiffAt ℝ ∞ (δ ∘ UpperArc.radial) (t : Plane) := by
    apply ContDiffAt.comp (t : Plane) _ UpperArc.contDiff_radial.contDiffAt
    simpa only [UpperArc.radial_real] using hδ
  have houter : HasFDerivAt (movingBoundaryMap (δ ∘ UpperArc.radial) S)
      (movingBoundaryDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ S (t : Plane)) (fourthDirection (δ ∘ UpperArc.radial) S t))
      (swapBoundary (boundaryAxis t)) := by
    simpa only [swapBoundary_axis] using hasFDerivAt_movingBoundaryMap hrad hS
  exact houter.comp (boundaryAxis t) swapBoundary.hasFDerivAt

end Poincare4D.ActualSourceLocalStationaryDiffeomorph
