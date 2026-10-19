import InteriorRestrictionAtlas
import DifferentialGeometry.Topology.Morse.CriticalPoint

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.InteriorRegularLevelAtlas
open InteriorEuclideanAtlas DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Manifold.RegularLevel

variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (e : E ≃L[ℝ] MorseModel (m+1))
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

abbrev Interior := interiorOpen (M:=M) I
abbrev reindexedModel := I.transContinuousLinearEquiv e

theorem reindexed_interior_boundaryless :
    BoundarylessManifold (reindexedModel I e) (Interior (M:=M) I) := by
  let := interiorOpen_boundaryless (M:=M) I
  let Φ : Interior (M:=M) I ≃ₘ^∞⟮I, reindexedModel I e⟯ Interior (M:=M) I :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I (Interior (M:=M) I) e
  exact Φ.boundarylessManifold (by simp)

@[reducible] def interiorModelChartedSpace : ChartedSpace (MorseModel (m+1)) (Interior (M:=M) I) := by
  letI := reindexed_interior_boundaryless (M:=M) I e
  exact euclideanChartedSpace (M:=Interior (M:=M) I) (reindexedModel I e)

theorem interiorModel_isManifold :
    letI := interiorModelChartedSpace (M:=M) I e
    IsManifold 𝓘(ℝ,MorseModel (m+1)) ∞ (Interior (M:=M) I) := by
  let := reindexed_interior_boundaryless (M:=M) I e
  exact euclidean_isManifold (M:=Interior (M:=M) I) (reindexedModel I e)

theorem interiorModel_smooth {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) :
    letI := interiorModelChartedSpace (M:=M) I e
    ContMDiff 𝓘(ℝ,MorseModel (m+1)) 𝓘(ℝ,ℝ) ∞ (fun x : Interior (M:=M) I => g x) := by
  let := reindexed_interior_boundaryless (M:=M) I e
  have h := hg.comp (contMDiff_subtype_val (I:=I) (U:=interiorOpen (M:=M) I))
  have hj : ContMDiff (reindexedModel I e) 𝓘(ℝ,ℝ) ∞ (fun x : Interior (M:=M) I => g x) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) e).mpr h
  exact contMDiff_euclidean (reindexedModel I e) hj

theorem interiorModel_inclusion_smooth :
    letI := interiorModelChartedSpace (M:=M) I e
    ContMDiff 𝓘(ℝ,MorseModel (m+1)) I ∞ (Subtype.val : Interior (M:=M) I → M) := by
  let := reindexed_interior_boundaryless (M:=M) I e
  have h : ContMDiff (reindexedModel I e) I ∞ (Subtype.val : Interior (M:=M) I → M) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) e).mpr
      (contMDiff_subtype_val (I:=I))
  exact contMDiff_euclidean (reindexedModel I e) h

theorem interiorModel_regular {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := interiorModelChartedSpace (M:=M) I e
    ∀ x : Interior (M:=M) I, g x=t →
      mfderiv 𝓘(ℝ,MorseModel (m+1)) 𝓘(ℝ,ℝ) (fun y : Interior (M:=M) I => g y) x ≠ 0 := by
  let := reindexed_interior_boundaryless (M:=M) I e
  intro x hxt hz
  have h := hg.comp (contMDiff_subtype_val (I:=I) (U:=interiorOpen (M:=M) I))
  have hj : ContMDiff (reindexedModel I e) 𝓘(ℝ,ℝ) ∞ (fun x : Interior (M:=M) I => g x) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) e).mpr h
  have heq := mfderiv_euclidean (reindexedModel I e) hj x
  have hzj : mfderiv (reindexedModel I e) 𝓘(ℝ,ℝ) (fun y : Interior (M:=M) I => g y) x = 0 := by
    exact heq.symm.trans hz
  have hzi : IsCriticalPointAt I (fun y : Interior (M:=M) I => g y) x :=
    (isCriticalPointAt_transContinuousLinearEquiv_iff I e _ x).mp hzj
  apply hr x x.property hxt
  change mfderiv I 𝓘(ℝ,ℝ) (fun y : Interior (M:=M) I => g y) x = 0 at hzi
  rw [DifferentialGeometry.mfderiv_restrict_open] at hzi
  exact hzi

abbrev Level (g : M → ℝ) (t : ℝ) := {x : Interior (M:=M) I // g x = t}
abbrev LiteralLevel (g : M → ℝ) (t : ℝ) := {x : M // I.IsInteriorPoint x ∧ g x=t}

/-- Flattening changes no ambient point and retains the original subspace topology. -/
def literalLevelHomeomorph (g : M → ℝ) (t : ℝ) : LiteralLevel I g t ≃ₜ Level I g t where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[reducible] def levelAtlas {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    ChartedSpace (MorseModel m) (Level I g t) := by
  let := interiorModelChartedSpace (M:=M) I e
  let := interiorModel_isManifold (M:=M) I e
  exact levelChartedSpace 𝓘(ℝ,MorseModel (m+1))
    (interiorModel_smooth I e hg) (interiorModel_regular I e hg hr)

theorem levelAtlas_isManifold {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelAtlas I e hg hr
    IsManifold 𝓘(ℝ,MorseModel m) ∞ (Level I g t) := by
  let := interiorModelChartedSpace (M:=M) I e
  let := interiorModel_isManifold (M:=M) I e
  exact levelIsManifold 𝓘(ℝ,MorseModel (m+1))
    (interiorModel_smooth I e hg) (interiorModel_regular I e hg hr)

theorem continuous_level_inclusion (g : M → ℝ) (t : ℝ) :
    Continuous (fun x : Level I g t => (x.val : M)) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem level_inclusion_smooth {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelAtlas I e hg hr
    ContMDiff 𝓘(ℝ,MorseModel m) I ∞ (fun x : Level I g t => (x.val : M)) := by
  let := interiorModelChartedSpace (M:=M) I e
  let := interiorModel_isManifold (M:=M) I e
  let := levelAtlas I e hg hr
  exact (interiorModel_inclusion_smooth (M:=M) I e).comp
    (contMDiff_level_inclusion 𝓘(ℝ,MorseModel (m+1))
      (interiorModel_smooth I e hg) (interiorModel_regular I e hg hr))

section LevelModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (d : MorseModel m ≃L[ℝ] V)

/-- Reindex the constructed level atlas by an actual linear equivalence; the
level points and topology stay literally unchanged. -/
@[reducible] def levelEuclideanAtlas {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    ChartedSpace V (Level I g t) := by
  letI := levelAtlas I e hg hr
  letI := levelAtlas_isManifold I e hg hr
  let J := (𝓘(ℝ,MorseModel m)).transContinuousLinearEquiv d
  let Φ : Level I g t ≃ₘ^∞⟮𝓘(ℝ,MorseModel m), J⟯ Level I g t :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ d
  letI : BoundarylessManifold J (Level I g t) := Φ.boundarylessManifold (by simp)
  exact euclideanChartedSpace (M:=Level I g t) J

theorem levelEuclidean_isManifold {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelEuclideanAtlas I e d hg hr
    IsManifold 𝓘(ℝ,V) ∞ (Level I g t) := by
  let := levelAtlas I e hg hr
  let := levelAtlas_isManifold I e hg hr
  let J := (𝓘(ℝ,MorseModel m)).transContinuousLinearEquiv d
  let Φ : Level I g t ≃ₘ^∞⟮𝓘(ℝ,MorseModel m), J⟯ Level I g t :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ d
  let : BoundarylessManifold J (Level I g t) := Φ.boundarylessManifold (by simp)
  exact euclidean_isManifold (M:=Level I g t) J

theorem levelEuclidean_inclusion_smooth {g : M → ℝ} {t : ℝ}
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, I.IsInteriorPoint x → g x=t → mfderiv I 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelEuclideanAtlas I e d hg hr
    ContMDiff 𝓘(ℝ,V) I ∞ (fun x : Level I g t => (x.val : M)) := by
  let := levelAtlas I e hg hr
  let := levelAtlas_isManifold I e hg hr
  let J := (𝓘(ℝ,MorseModel m)).transContinuousLinearEquiv d
  let Φ : Level I g t ≃ₘ^∞⟮𝓘(ℝ,MorseModel m), J⟯ Level I g t :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ d
  let : BoundarylessManifold J (Level I g t) := Φ.boundarylessManifold (by simp)
  have h : ContMDiff J I ∞ (fun x : Level I g t => (x.val : M)) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=𝓘(ℝ,MorseModel m)) d).mpr (level_inclusion_smooth I e hg hr)
  exact contMDiff_euclidean J h

end LevelModel

end Poincare4D.InteriorRegularLevelAtlas
