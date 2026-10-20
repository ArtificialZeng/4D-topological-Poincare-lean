import NativeArcNormalLift
import NormalPreservingNativeLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NativeParameterLift
open ManifoldArcRealization NativeArcNormalLift

abbrev ParameterModel := 𝓘(ℝ, ArcParameters × ℝ)

/-- The actual native clock is included in the normed parameter space. -/
def embed (z : ArcEndParameters) : ArcParameters × ℝ := (z.1, (z.2 : ℝ))

theorem embed_continuous : Continuous embed := by
  unfold embed
  fun_prop

theorem embed_smooth : ContMDiff arcEndModel ParameterModel ∞ embed := by
  have ht : ContMDiff arcEndModel 𝓘(ℝ, ℝ) ∞
      (fun z : ArcEndParameters => z.1.1) := contMDiff_fst.fst
  have hv : ContMDiff arcEndModel 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun z : ArcEndParameters => z.1.2) := contMDiff_fst.snd
  exact (ht.prodMk_space hv).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

variable (P : PartialDiffeomorph ParameterModel ParameterModel
  (ArcParameters × ℝ) (ArcParameters × ℝ) ∞)

/-- The inverse clock law follows from the genuine inverse identities. -/
theorem inverse_clock_on_target
    (hP : ∀ z ∈ P.source, (P z).2 = z.2)
    (z : ArcParameters × ℝ) (hz : z ∈ P.target) :
    (P.symm z).2 = z.2 := by
  calc
    (P.symm z).2 = (P (P.symm z)).2 := (hP _ (P.map_target hz)).symm
    _ = z.2 := congrArg Prod.snd (P.right_inv hz)

def liftedForward (z : ArcEndParameters) : ArcEndParameters :=
  ((P (embed z)).1, z.2)

def liftedInverse (z : ArcEndParameters) : ArcEndParameters :=
  ((P.symm (embed z)).1, z.2)

theorem embed_forward (hP : ∀ z ∈ P.source, (P z).2 = z.2)
    (z : ArcEndParameters) (hz : embed z ∈ P.source) :
    embed (liftedForward P z) = P (embed z) := by
  exact Prod.ext rfl (hP _ hz).symm

theorem embed_inverse (hP : ∀ z ∈ P.source, (P z).2 = z.2)
    (z : ArcEndParameters) (hz : embed z ∈ P.target) :
    embed (liftedInverse P z) = P.symm (embed z) := by
  exact Prod.ext rfl (inverse_clock_on_target P hP _ hz).symm

theorem liftedForward_smoothOn :
    ContMDiffOn arcEndModel arcEndModel ∞ (liftedForward P)
      (embed ⁻¹' P.source) := by
  have hcomp := P.contMDiffOn_toFun.comp embed_smooth.contMDiffOn
    (fun _ hz => hz)
  have hfirst := (ContinuousLinearMap.fst ℝ ArcParameters ℝ).contDiff.contMDiff.comp_contMDiffOn hcomp
  have ht := (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp_contMDiffOn hfirst
  have hv := (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp_contMDiffOn hfirst
  exact (ht.prodMk hv).prodMk contMDiff_snd.contMDiffOn

theorem liftedInverse_smoothOn :
    ContMDiffOn arcEndModel arcEndModel ∞ (liftedInverse P)
      (embed ⁻¹' P.target) := by
  have hcomp := P.contMDiffOn_invFun.comp embed_smooth.contMDiffOn
    (fun _ hz => hz)
  have hfirst := (ContinuousLinearMap.fst ℝ ArcParameters ℝ).contDiff.contMDiff.comp_contMDiffOn hcomp
  have ht := (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp_contMDiffOn hfirst
  have hv := (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp_contMDiffOn hfirst
  exact (ht.prodMk hv).prodMk contMDiff_snd.contMDiffOn

/-- A clock-preserving normed partial diffeomorphism induces a genuine native
partial diffeomorphism. The interval remains the native interval on both sides. -/
def nativeParameterLift (hP : ∀ z ∈ P.source, (P z).2 = z.2) :
    PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞ where
  toPartialEquiv := {
    toFun := liftedForward P
    invFun := liftedInverse P
    source := embed ⁻¹' P.source
    target := embed ⁻¹' P.target
    map_source' := by
      intro z hz
      change embed (liftedForward P z) ∈ P.target
      rw [embed_forward P hP z hz]
      exact P.map_source hz
    map_target' := by
      intro z hz
      change embed (liftedInverse P z) ∈ P.source
      rw [embed_inverse P hP z hz]
      exact P.map_target hz
    left_inv' := by
      intro z hz
      apply Prod.ext
      · change (P.symm (embed (liftedForward P z))).1 = z.1
        rw [embed_forward P hP z hz]
        exact congrArg Prod.fst (P.left_inv hz)
      · rfl
    right_inv' := by
      intro z hz
      apply Prod.ext
      · change (P (embed (liftedInverse P z))).1 = z.1
        rw [embed_inverse P hP z hz]
        exact congrArg Prod.fst (P.right_inv hz)
      · rfl }
  open_source := P.open_source.preimage embed_continuous
  open_target := P.open_target.preimage embed_continuous
  contMDiffOn_toFun := liftedForward_smoothOn P
  contMDiffOn_invFun := liftedInverse_smoothOn P

variable (hP : ∀ z ∈ P.source, (P z).2 = z.2)

@[simp] theorem nativeParameterLift_source :
    (nativeParameterLift P hP).source = embed ⁻¹' P.source := rfl

@[simp] theorem nativeParameterLift_target :
    (nativeParameterLift P hP).target = embed ⁻¹' P.target := rfl

@[simp] theorem nativeParameterLift_apply (z : ArcEndParameters) :
    nativeParameterLift P hP z = ((P (embed z)).1, z.2) := rfl

@[simp] theorem nativeParameterLift_symm_apply (z : ArcEndParameters) :
    (nativeParameterLift P hP).symm z = ((P.symm (embed z)).1, z.2) := rfl

@[simp] theorem nativeParameterLift_clock (z : ArcEndParameters) :
    (nativeParameterLift P hP z).2 = z.2 := rfl

@[simp] theorem nativeParameterLift_symm_clock (z : ArcEndParameters) :
    ((nativeParameterLift P hP).symm z).2 = z.2 := rfl

/-- Any preserved transverse labels of the normed map remain the same native labels. -/
theorem nativeParameterLift_transverse_on_source
    (hPv : ∀ z ∈ P.source, (P z).1.2 = z.1.2)
    (z : ArcEndParameters) (hz : z ∈ (nativeParameterLift P hP).source) :
    (nativeParameterLift P hP z).1.2 = z.1.2 := hPv _ hz

theorem nativeParameterLift_symm_transverse_on_target
    (hPv : ∀ z ∈ P.source, (P z).1.2 = z.1.2)
    (z : ArcEndParameters) (hz : z ∈ (nativeParameterLift P hP).target) :
    ((nativeParameterLift P hP).symm z).1.2 = z.1.2 := by
  calc
    (P.symm (embed z)).1.2 = (P (P.symm (embed z))).1.2 :=
      (hPv _ (P.map_target hz)).symm
    _ = z.1.2 := congrArg (fun q : ArcParameters × ℝ => q.1.2) (P.right_inv hz)

theorem nativeParameterLift_fixed_of_embed_fixed
    (z : ArcEndParameters) (hz : P (embed z) = embed z) :
    nativeParameterLift P hP z = z := by
  apply Prod.ext
  · change (P (embed z)).1 = z.1
    exact congrArg Prod.fst hz
  · rfl

end Poincare4D.NativeParameterLift
