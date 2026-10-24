import NativeAnnularFullDiskTarget
import NativeAnnularFullDiskRaw
import NativeBandEmbedding

/-! Proof of CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK: the literal ORIGINAL full closed normal-disk thickening `fullBand`.

This is my ec0811eef `positiveRay` argument with the original terminal circle replaced by the ENTIRE original tube:
- `fullBand p` is LITERALLY root's block `positiveRay` of the original tube point at the positive clock time (`rfl`);
  positivity comes from root's `originalTube_mem_positive`;
- injectivity follows from root's `positiveRay_injective`, canonical `isClosedEmbedding_tube` (injectivity) and my
  `clock_injective`;
- the closed embedding comes from continuity, the compact `(loopCircle × I) × closedBall` and the T2 original quotient;
- the zero section is the literal `nativeBand` (`coreCircle = tube (·, center)` and `center = 0`); the clock ends come
  from `convexComb_zero/one`;
- disjointness follows from `positiveRay_injective` and canonical `disjoint_tubes`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeAnnularFullDiskProof
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualTerminalCompactChartCover (nativeBand)
open ActualNativeAnnularFullDiskNext
open ActualNativeBandEmbeddingProof (clock_pos clock_injective)

/-- The literal thickening IS root's original block positive ray of the original tube point at the positive clock. -/
theorem fullBand_eq_positiveRay {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s)
    (p : (loopCircle × I) × closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    fullBand sign k r s p = ActualKinkyBlockMappingCylinder.positiveRay sign
      (⟨ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2),
        ActualAttachingCoreNDR.originalTube_mem_positive sign k (p.1.1, p.2)⟩,
       ⟨(Icc.convexComb r s p.1.2 : ℝ), clock_pos r s p.1.2 hr hrs, (Icc.convexComb r s p.1.2).2.2⟩) := rfl

theorem fullBand_continuous {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) :
    Continuous (fullBand sign k r s) :=
  (FiniteKinkRetraction.continuous_homotopyFun sign).comp
    ((unitInterval.continuous_symm.comp ((Icc.continuous_convexComb r s).comp
      (continuous_snd.comp continuous_fst))).prodMk
      ((ExplicitFiniteGeneratorTubes.tube sign k).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

theorem fullBand_injective {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) : Injective (fullBand sign k r s) := by
  intro p q h
  rw [fullBand_eq_positiveRay sign k r s hr hrs p, fullBand_eq_positiveRay sign k r s hr hrs q] at h
  have he := ActualKinkyBlockMappingCylinder.positiveRay_injective sign h
  have h1 : ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2) =
      ExplicitFiniteGeneratorTubes.tube sign k (q.1.1, q.2) :=
    congrArg (fun x => (x.1 : FiniteKinkPlumbing.Space sign)) he
  have h2 : (Icc.convexComb r s p.1.2 : ℝ) = Icc.convexComb r s q.1.2 :=
    congrArg (fun x => (x.2 : ℝ)) he
  have ht := (ExplicitFiniteGeneratorTubes.isClosedEmbedding_tube sign k).injective h1
  have hv := clock_injective r s hrs (Subtype.ext h2)
  have hz : p.1.1 = q.1.1 := congrArg Prod.fst ht
  have hw : p.2 = q.2 := congrArg Prod.snd ht
  exact Prod.ext (Prod.ext hz hv) hw

theorem fullBand_closedEmbedding {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) : IsClosedEmbedding (fullBand sign k r s) := by
  have : CompactSpace (closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (fullBand_continuous sign k r s).isClosedEmbedding (fullBand_injective sign k r s hr hrs)

/-- The zero-normal slice is the literal native band. -/
theorem fullBand_zero {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) (q : loopCircle × I)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) (hw : (w : Plane) = 0) :
    fullBand sign k r s (q, w) = nativeBand sign k r s q := by
  have hc : w = ExplicitFiniteGeneratorTubes.center sign k := Subtype.ext hw
  subst hc
  rfl

theorem fullBand_ends {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) (z : loopCircle)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    fullBand sign k r s ((z, 0), w) =
      FiniteKinkRetraction.homotopyFun sign (unitInterval.symm r, ExplicitFiniteGeneratorTubes.tube sign k (z, w)) ∧
    fullBand sign k r s ((z, 1), w) =
      FiniteKinkRetraction.homotopyFun sign (unitInterval.symm s, ExplicitFiniteGeneratorTubes.tube sign k (z, w)) := by
  constructor
  · unfold fullBand
    rw [Icc.convexComb_zero]
  · unfold fullBand
    rw [Icc.convexComb_one]

theorem fullBand_disjoint {n : ℕ} (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I) (hk : k ≠ k')
    (hr : 0 < (r : ℝ)) (hrs : r < s) (hr' : 0 < (r' : ℝ)) (hrs' : r' < s') :
    Disjoint (range (fullBand sign k r s)) (range (fullBand sign k' r' s')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  rw [fullBand_eq_positiveRay sign k' r' s' hr' hrs' q, fullBand_eq_positiveRay sign k r s hr hrs p] at hq
  have he := ActualKinkyBlockMappingCylinder.positiveRay_injective sign hq
  have h1 : ExplicitFiniteGeneratorTubes.tube sign k' (q.1.1, q.2) =
      ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2) :=
    congrArg (fun x => (x.1 : FiniteKinkPlumbing.Space sign)) he
  exact Set.disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes sign hk)
    ⟨(p.1.1, p.2), rfl⟩ ⟨(q.1.1, q.2), h1⟩

theorem nativeAnnularFullDiskTarget_holds : nativeAnnularFullDiskTarget :=
  ⟨fun _ sign k r s hr hrs => ⟨fullBand_continuous sign k r s, fullBand_closedEmbedding sign k r s hr hrs⟩,
   fun _ sign k r s q w hw => fullBand_zero sign k r s q w hw,
   fun _ sign k r s z w => fullBand_ends sign k r s z w,
   fun _ sign k k' r s r' s' hk hr hrs hr' hrs' => fullBand_disjoint sign k k' r s r' s' hk hr hrs hr' hrs'⟩

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : nativeAnnularFullDiskTarget := exactRaw nativeAnnularFullDiskTarget_holds

end Poincare4D.ActualNativeAnnularFullDiskProof

#print axioms Poincare4D.ActualNativeAnnularFullDiskProof.nativeAnnularFullDiskTarget_holds
