import NormalBundleTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology Filter
open scoped Manifold ContDiff
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

/-- Addition of a continuous section is continuous in a genuine vector bundle.
No unbundled, globally constant tangent-space coordinates are used. -/
theorem continuous_bundle_translate {B F : Type*} {E : B → Type*}
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (s : ∀ b, E b) (hs : Continuous (fun b => (⟨b,s b⟩ : TotalSpace F E))) :
    Continuous (fun p : TotalSpace F E => (⟨p.proj,p.2+s p.proj⟩ : TotalSpace F E)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt F E p.proj
  have he : p ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hcoord := e.continuousAt he
  have hsp : ContinuousAt (fun t : TotalSpace F E =>
      (⟨t.proj,s t.proj⟩ : TotalSpace F E)) p :=
    hs.continuousAt.comp (FiberBundle.continuous_proj F E).continuousAt
  have heS : ContinuousAt e (⟨p.proj,s p.proj⟩ : TotalSpace F E) :=
    e.continuousAt (e.mem_source.mpr (mem_baseSet_trivializationAt F E p.proj))
  have hscoord : ContinuousAt (fun t : TotalSpace F E => e ⟨t.proj,s t.proj⟩) p :=
    heS.comp_of_eq hsp rfl
  apply (FiberBundle.continuousAt_totalSpace F _).mpr
  refine ⟨(FiberBundle.continuous_proj F E).continuousAt,?_⟩
  have hadd := hcoord.snd.add hscoord.snd
  apply hadd.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E p.proj))] with t ht
  exact (e.linear ℝ ht).map_add t.2 (s t.proj)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Exact coinduced topology gives continuity with no atlas assumption. -/
theorem nativeQuotient_continuous (d : ℂ → X) (S : Set ℂ) :
    Continuous (nativeQuotient d S) := continuous_coinduced_rng

theorem nativeQuotient_surjective (d : ℂ → X) (S : Set ℂ) :
    Surjective (nativeQuotient d S) := by
  rintro ⟨z,q⟩
  induction q using Submodule.Quotient.induction_on with
  | _ v => exact ⟨⟨z,v⟩,rfl⟩

theorem nativeQuotient_isQuotientMap (d : ℂ → X) (S : Set ℂ) :
    IsQuotientMap (nativeQuotient d S) :=
  ⟨⟨rfl⟩,nativeQuotient_surjective d S⟩

/-- Genuine disk-tangent translation on the actual pullback bundle. -/
def tangentTranslate (d : ℂ → X) (S : Set ℂ) (a : ℂ) (p : NativePullback d S) :
    NativePullback d S := ⟨p.proj,(show TangentSpace JFour (d p.proj) from p.2)+mfderiv IPlane JFour d p.proj a⟩

theorem tangentSection_continuous (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (a : ℂ) : Continuous (fun z : S =>
      (⟨z,mfderiv IPlane JFour d z a⟩ : NativePullback d S)) := by
  apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
    (TangentSpace JFour) (fun z : S => d z)).continuous_iff.mpr
  refine continuous_id.prodMk ?_
  have hσ : Continuous (fun z : S => (⟨(z : ℂ),a⟩ : TangentBundle IPlane ℂ)) := by
    convert! (tangentBundleModelSpaceHomeomorph IPlane).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const) using 1
  exact (hd.continuous_tangentMap (by simp)).comp hσ

theorem tangentTranslate_continuous (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (a : ℂ) : Continuous (tangentTranslate d S a) := by
  let f : C(S,X) := ⟨fun z => d z,hd.continuous.comp continuous_subtype_val⟩
  letI : FiberBundle (EuclideanSpace ℝ (Fin 4)) (Bundle.Pullback f (TangentSpace JFour)) :=
    FiberBundle.pullback f
  letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) (Bundle.Pullback f (TangentSpace JFour)) :=
    VectorBundle.pullback ℝ f
  exact continuous_bundle_translate (E := Bundle.Pullback f (TangentSpace JFour)) (fun z : S => mfderiv IPlane JFour d z a)
    (tangentSection_continuous d hd S a)

@[simp] theorem nativeQuotient_translate (d : ℂ → X) (S : Set ℂ) (a : ℂ)
    (p : NativePullback d S) : nativeQuotient d S (tangentTranslate d S a p)=nativeQuotient d S p := by
  apply congrArg (TotalSpace.mk p.proj)
  change Submodule.Quotient.mk ((show TangentSpace JFour (d p.proj) from p.2)+mfderiv IPlane JFour d p.proj a)=Submodule.Quotient.mk (show TangentSpace JFour (d p.proj) from p.2)
  rw [Submodule.Quotient.mk_add]
  have hzero : (Submodule.Quotient.mk (mfderiv IPlane JFour d p.proj a) :
      NormalFiber d S p.proj)=0 :=
    (Submodule.Quotient.mk_eq_zero (mfderiv IPlane JFour d p.proj).range).mpr ⟨a,rfl⟩
  rw [hzero,add_zero]


/-- Openness is geometric saturation by continuous disk-tangent translations. -/
theorem nativeQuotient_open (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) :
    IsOpenMap (nativeQuotient d S) := by
  intro U hU
  apply (nativeQuotient_isQuotientMap d S).isOpen_preimage.mp
  have hs : nativeQuotient d S ⁻¹' (nativeQuotient d S '' U) =
      ⋃ a : ℂ, tangentTranslate d S a ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨⟨z,(v : TangentSpace JFour (d z))⟩,hv,heq⟩
      have hb : z=p.proj := congrArg TotalSpace.proj heq
      subst z
      have hq : (Submodule.Quotient.mk v : NormalFiber d S p.proj)=Submodule.Quotient.mk (show TangentSpace JFour (d p.proj) from p.2) := by
        cases p
        exact eq_of_heq (TotalSpace.mk.inj heq).2
      have hm := (Submodule.Quotient.eq _).mp hq
      obtain ⟨a,ha⟩ := hm
      refine mem_iUnion.mpr ⟨a,?_⟩
      change (⟨p.proj,(show TangentSpace JFour (d p.proj) from p.2)+mfderiv IPlane JFour d p.proj a⟩ : NativePullback d S) ∈ U
      have ha' : (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d p.proj) a =
          (show EuclideanSpace ℝ (Fin 4) from v) - (show EuclideanSpace ℝ (Fin 4) from p.2) := ha
      have hvv : (show TangentSpace JFour (d p.proj) from p.2)+mfderiv IPlane JFour d p.proj a=v := by
        change (show EuclideanSpace ℝ (Fin 4) from p.2) +
          (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d p.proj) a = _
        rw [ha']
        abel
      simpa only [hvv] using hv
    · intro hp
      obtain ⟨a,ha⟩ := mem_iUnion.mp hp
      exact ⟨tangentTranslate d S a p,ha,nativeQuotient_translate d S a p⟩
  rw [hs]
  exact isOpen_iUnion (fun a => hU.preimage (tangentTranslate_continuous d hd S a))

end Poincare4D.ActualNormalQuotientBundle
#print axioms Poincare4D.ActualNormalQuotientBundle.nativeQuotient_open
