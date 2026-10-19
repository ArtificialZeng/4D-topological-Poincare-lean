import BufferedFiniteTraceGeometry

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.BufferedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport RegularCollarAttachment
open FiniteCommonCriticalAttachments ProtectedFiniteCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {s v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Internally produce both the real initial buffer collar and every original
protected crossing/gap. A supplied e is the ALREADY KNOWN old realization,
never a desired new map or transition; the original-source theorem uses refl. -/
def actualBufferedFiniteData
    (F : JointFamily U g f₀ f₁ s v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=s) (v:=v))
    (a : ℝ) (has : a<s) (hsv : s<v)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hreg : ∀x, g x∈Icc a s → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    {Y : Type} [TopologicalSpace Y] (e : Y≃ₜSublevelSpace g a) : BufferedFiniteData F a e := by
  let D := actualProtectedFiniteData F hends a has hsv hg hsub hbottom htop
  let C := (exists_actual_regular_collar_attachment U g a s f₀ f₁ hg hsub hbottom htop
    has hreg hBreg hTreg).some
  exact ⟨D,C⟩

/-- Genuine buffered finite source attachment over any ALREADY realized old
source. The transition is DEFINED by literal collar/cell lower copies; exact
compatibility at EVERY old point is proved. All new original endpoint cells
and the entire regular collar remain in the recursive source and its traces. -/
theorem exists_actual_buffered_finite_attachment
    (F : JointFamily U g f₀ f₁ s v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=s) (v:=v))
    (a : ℝ) (has : a<s) (hsv : s<v)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hreg : ∀x, g x∈Icc a s → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    {Y : Type} [TopologicalSpace Y] (e : Y≃ₜSublevelSpace g a) :
    ∃D : BufferedFiniteData F a e,
      D.pieces.n=(allCriticalValues F).card ∧
      range D.pieces.values=(allCriticalValues F : Set ℝ) ∧ StrictMono D.pieces.values ∧
      ∃H : D.model≃ₜSublevelSpace g v, H=D.homeomorph ∧
        (∀x : Y, (H (D.transition x)).val=(e x).val) ∧
        (∀y : SublevelSpace g v, ∀hy : g y.val≤a,
          H.symm y=D.transition (e.symm ⟨y.val,hy⟩)) ∧
        Continuous D.transition ∧ Injective D.transition ∧
        (∀z, ((H z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
          ((H z).val∈range (top (U:Set P)) ↔ z∈D.topTrace)) ∧
        (Nonempty D.model ↔ Nonempty (SublevelSpace g v)) ∧
        ((allCriticalValues F).card=0 → D.model=collarSource e D.finite.low_initial) := by
  let D := actualBufferedFiniteData F hends a has hsv hg hsub hbottom htop hreg hBreg hTreg e
  refine ⟨D,rfl,value_range F,value_strictMono F,D.homeomorph,rfl,D.transition_point,
    D.inverse_old_point,D.transition_continuous,D.transition_injective,D.homeomorph_ends,
    D.model_nonempty_iff,?_⟩
  intro h
  exact D.model_of_no_values (show D.pieces.n=0 from h)

/-- Original-data specialization: no old or new desired realization is a
premise. The REAL source includes the complete regular buffer collar even
when there are zero subsequent critical values. -/
theorem exists_actual_buffered_original_attachment
    (F : JointFamily U g f₀ f₁ s v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=s) (v:=v))
    (a : ℝ) (has : a<s) (hsv : s<v)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hreg : ∀x, g x∈Icc a s → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x, f₀ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x, f₁ x∈Icc a s → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃D : BufferedFiniteData F a (Homeomorph.refl (SublevelSpace g a)),
      (∀x : SublevelSpace g a, (D.homeomorph (D.transition x)).val=x.val) ∧
      (∀y : SublevelSpace g v, ∀hy : g y.val≤a,
        D.homeomorph.symm y=D.transition ⟨y.val,hy⟩) ∧
      (∀z, ((D.homeomorph z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
        ((D.homeomorph z).val∈range (top (U:Set P)) ↔ z∈D.topTrace)) ∧
      ((allCriticalValues F).card=0 →
        D.model=collarSource (Homeomorph.refl (SublevelSpace g a)) D.finite.low_initial) := by
  let D := actualBufferedFiniteData F hends a has hsv hg hsub hbottom htop hreg hBreg hTreg
    (Homeomorph.refl (SublevelSpace g a))
  refine ⟨D,D.transition_point,D.inverse_old_point,D.homeomorph_ends,?_⟩
  intro h
  exact D.model_of_no_values (show D.pieces.n=0 from h)

end Poincare4D.BufferedFiniteCriticalAttachments
