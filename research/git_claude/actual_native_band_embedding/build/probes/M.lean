import NativeBandEmbeddingTarget
import NativeBandEmbeddingRaw
import TerminalCompactChartCore
import KinkyBlockCylinderInjection
import AttachingCoreNDRTarget

/-! Proof of CL-ACTUAL-NATIVE-BAND-EMBEDDING: the literal ORIGINAL native band is a closed embedding, and distinct
original ports have disjoint bands.

Route (no Stage-shadow reconstruction):
- `nativeBand p` is LITERALLY root's block `positiveRay` of the original terminal circle point at the positive clock time
  (`nativeBand_eq_positiveRay`, by `rfl`). Positivity of the original circle comes from root's
  `originalTube_mem_positive`.
- injectivity follows from root's `positiveRay_injective`, canonical `injective_coreCircle` and the strictly
  increasing clock;
- the closed embedding comes from continuity (root `nativeBand_continuous`), a compact domain and a T2 target;
- disjointness follows from `positiveRay_injective` and canonical `disjoint_tubes`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeBandEmbeddingProof
open Set Topology Function unitInterval
open DifferentialGeometry.Topology
open ActualTerminalCompactChartCover (nativeBand)
open ActualNativeBandEmbeddingNext

/-- The original clock is positive when `0 < r < s`. -/
theorem clock_pos (r s v : I) (hr : 0 < (r : ℝ)) (hrs : r < s) : 0 < (Icc.convexComb r s v : ℝ) := by
  rw [Icc.coe_convexComb]
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  have hlt : (r : ℝ) < s := hrs
  nlinarith

/-- The original clock is strictly increasing, hence injective, when `r < s`. -/
theorem clock_injective (r s : I) (hrs : r < s) : Injective (Icc.convexComb r s) := by
  intro u v h
  have h' := congrArg Subtype.val h
  rw [Icc.coe_convexComb, Icc.coe_convexComb] at h'
  have hlt : (r : ℝ) < s := hrs
  have hmul : ((u : ℝ) - v) * ((s : ℝ) - r) = 0 := by linear_combination h'
  apply Subtype.ext
  rcases mul_eq_zero.mp hmul with h0 | h0
  · linarith
  · linarith

/-- The literal band IS root's original block positive ray of the original terminal circle at the positive clock. -/
theorem nativeBand_eq_positiveRay {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) (p : loopCircle × I) :
    nativeBand sign k r s p = ActualKinkyBlockMappingCylinder.positiveRay sign
      (⟨ExplicitFiniteGeneratorTubes.coreCircle sign k p.1,
        ActualAttachingCoreNDR.originalTube_mem_positive sign k (p.1, ExplicitFiniteGeneratorTubes.center sign k)⟩,
       ⟨(Icc.convexComb r s p.2 : ℝ), clock_pos r s p.2 hr hrs, (Icc.convexComb r s p.2).2.2⟩) := rfl

theorem nativeBand_injective {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) : Injective (nativeBand sign k r s) := by
  intro p q h
  rw [nativeBand_eq_positiveRay sign k r s hr hrs p, nativeBand_eq_positiveRay sign k r s hr hrs q] at h
  have he := ActualKinkyBlockMappingCylinder.positiveRay_injective sign h
  have h1 : ExplicitFiniteGeneratorTubes.coreCircle sign k p.1 = ExplicitFiniteGeneratorTubes.coreCircle sign k q.1 :=
    congrArg (fun x => (x.1 : FiniteKinkPlumbing.Space sign)) he
  have h2 : (Icc.convexComb r s p.2 : ℝ) = Icc.convexComb r s q.2 :=
    congrArg (fun x => (x.2 : ℝ)) he
  exact Prod.ext (ExplicitFiniteGeneratorTubes.injective_coreCircle sign k h1)
    (clock_injective r s hrs (Subtype.ext h2))

theorem nativeBand_closedEmbedding {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) : IsClosedEmbedding (nativeBand sign k r s) :=
  (ActualTerminalCompactChartCover.nativeBand_continuous sign k r s).isClosedEmbedding
    (nativeBand_injective sign k r s hr hrs)

theorem nativeBand_disjoint {n : ℕ} (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I) (hk : k ≠ k')
    (hr : 0 < (r : ℝ)) (hrs : r < s) (hr' : 0 < (r' : ℝ)) (hrs' : r' < s') :
    Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  rw [nativeBand_eq_positiveRay sign k' r' s' hr' hrs' q, nativeBand_eq_positiveRay sign k r s hr hrs p] at hq
  have he := ActualKinkyBlockMappingCylinder.positiveRay_injective sign hq
  have h1 : ExplicitFiniteGeneratorTubes.coreCircle sign k' q.1 = ExplicitFiniteGeneratorTubes.coreCircle sign k p.1 :=
    congrArg (fun x => (x.1 : FiniteKinkPlumbing.Space sign)) he
  exact Set.disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes sign hk)
    ⟨(p.1, ExplicitFiniteGeneratorTubes.center sign k), rfl⟩ ⟨(q.1, ExplicitFiniteGeneratorTubes.center sign k'), h1⟩

theorem nativeBandEmbeddingTarget_holds : nativeBandEmbeddingTarget :=
  ⟨fun _ sign k r s hr hrs => nativeBand_closedEmbedding sign k r s hr hrs,
   fun _ sign k k' r s r' s' hk hr hrs hr' hrs' => nativeBand_disjoint sign k k' r s r' s' hk hr hrs hr' hrs'⟩

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : nativeBandEmbeddingTarget := exactRaw nativeBandEmbeddingTarget_holds

end Poincare4D.ActualNativeBandEmbeddingProof

#print axioms Poincare4D.ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds
