import H345Leaves
import R11FRefutation
import R11FPort
import H45Sanity

noncomputable section
set_option autoImplicit false

namespace ReviewH5Port
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456 Poincare4D.H345 Poincare4D.R11F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

/-- 1. Direct consequence of `frozen_belts_active_b_impossible` on the R16 `H345` consumer:
`H345.H5ReadR4` (and therefore `H345Certificate`!) is EMPTY at any active B tower, because
`H345.H5ReadR4` still stores `H3.FinalBeltDataR4` (with `whitney_fixes_a`). -/
theorem h345_h5Read_active_b_impossible
    (Pk : PackageR3 B F) (H : H4ReadR4 Pk)
    (i : ℕ) (j : Fin (Pk.T.Bconstructed i).count) :
    IsEmpty (H5ReadR4 Pk H) :=
  ⟨fun I => (frozen_belts_active_b_impossible Pk I.b i j).false I.belts⟩

/-- 2. Even after deleting `whitney_fixes_a`/`casson_fixes_a` (i.e., passing to `R11F.R2.H5Output`),
the legacy K⁺-only whole-motion support law `hs` in `R11FPort.lean:27` (which is identical to
`H345.LiveWholeMotionLeaf.support` in `H345Motion.lean:71`) is STILL REFUTED whenever any raw
B-intersection point lies off all K⁺ flow tracks from `BthreadLevel`. -/
theorem r2_port_legacy_support_impossible
    {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)
    (I : R11F.R2.H5Output Pk Ho)
    (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
    (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.toR3.T.Nsmooth i 7) →
      (I.b.Bmove i).map t x = x)
    (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.toR3.T.N i 7) = Pk.toR3.T.N i 7)
    (i : ℕ) (k : Fin (B.core.raw.Bhandles i).three) (j : Fin (B.core.raw.Bhandles i).two)
    (p : W U)
    (hd : p ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Bdescending i k)
    (ha : p ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Bascending i j)
    (hno : ∀ jj, ¬ OnTrackFrom (Pk.toR3.J.toLegacy.Brequest i jj).flow
      ((Pk.toR3.T.withPostPass Pk.toR3.X).BthreadLevel i) p) :
    False :=
  (H45.Sanity.legacy_support_rejected (N := Pk.toR3.N.toLegacy Pk.toR3.X)
    (H := Ho.H) (M := I.motion) i k j p hd ha hno).false (I.toPortComplex hs hb hl)

/-- 3. Same refutation directly on `H345.LiveWholeMotionLeaf` (independent of `FinalBeltDataR4`). -/
theorem h345_liveWholeMotion_legacy_support_impossible
    (Pk : PackageR3 B F) (H : H4ReadR4 Pk) (I : H5ReadR4 Pk H) (h : LiveWholeMotionLeaf I)
    (i : ℕ) (k : Fin (B.core.raw.Bhandles i).three) (j : Fin (B.core.raw.Bhandles i).two)
    (p : W U)
    (hd : p ∈ (Pk.T.withPostPass Pk.X).Bdescending i k)
    (ha : p ∈ (Pk.T.withPostPass Pk.X).Bascending i j)
    (hno : ∀ jj, ¬ OnTrackFrom (Pk.J.toLegacy.Brequest i jj).flow
      ((Pk.T.withPostPass Pk.X).BthreadLevel i) p) :
    False :=
  (H45.Sanity.legacy_support_rejected (N := Pk.N.toLegacy Pk.X)
    (H := H.returns) (M := I.motion) i k j p hd ha hno).false
    (I.toPortComplex h (whitneyFormula_of_read I))

end ReviewH5Port
