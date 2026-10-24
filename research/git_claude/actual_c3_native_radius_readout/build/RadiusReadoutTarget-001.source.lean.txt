import CornerStage2Target

/-! # CL-RESUME-C3-NATIVE-RADIUS-READOUT: frozen target

Freedman 1982, printed pp. 385 and 388: the SAME original C3 producer.

This generalizes the native chart readout of the ORIGINAL map (`d0f565b1d`) from the `t = 1/8` slice to ONE fixed
open rectangle `readoutRect = (1/16, 3/16) × (31/256, 33/256)`. The rectangle contains `(1/8, 1/8)` and crosses
`r = 1/8`.

The statement is for every original `T` and `w` with plumbing sign `false`. There are ONE `ieFamily` index `i` and ONE
translation `c`, both independent of `(t, r)`. For every `(t, r)` in the rectangle, `physical (t, r) + c` lies in the
chart source `fSrc i`, and the SAME original
`truncC3Map T w (Sum.inr ⟨(t, radialSource m s r), _⟩)` equals the literal chart value `fMap i ⟨physical (t, r) + c, _⟩`.
The time and subtype proofs are DERIVED from the rectangle; they are not hypotheses.

`physical (t, r)` is `cornerRadii (t, r)` scaled by the ORIGINAL `crossingAngles false`.

**Rectangle choice.** The contract's example `(1/16, 3/16) × (15/128, 17/128)` violates the actual normal-radius
bound of the chart at its corner: `R₂ → 257/2048 > normalRadius = 1/8`. The r-interval was therefore narrowed.

NOT claimed: the negative sign, a global source atlas, seam regularity, a smooth original parameter map, Whitney disks.
Not duplicated: root's source coordinates and Codex-3's radius homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NativeRadiusReadout
open Set Metric Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource crossingAngles)
open ThreeStageSmoothAtlas.Incoming (FIndex fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualC3CornerFormula (cornerRadii)

/-- `cornerRadii` scaled by the ORIGINAL positive crossing angles. -/
def physical (x : ℝ × ℝ) : ℂ × ℂ :=
  ((cornerRadii x).1 • ((crossingAngles false).1 : ℂ), (cornerRadii x).2 • ((crossingAngles false).2 : ℂ))

/-- The fixed explicit open rectangle. -/
def readoutRect : Set (ℝ × ℝ) := Ioo (1/16 : ℝ) (3/16) ×ˢ Ioo (31/256 : ℝ) (33/256)

/-- **The frozen raw target.** -/
def nativeRadiusReadoutTarget : Prop :=
  IsOpen readoutRect ∧ ((1/8 : ℝ), (1/8 : ℝ)) ∈ readoutRect ∧
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
    ∃ (i : FIndex T (T.children 1 w).1) (c : ℂ × ℂ),
      ∀ x ∈ readoutRect,
        ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁) (h : physical x + c ∈ fSrc T (T.children 1 w).1 i),
          truncC3Map T w (Sum.inr ⟨(⟨x.1, h0⟩,
            radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2), h1⟩) =
            fMap T (T.children 1 w).1 i ⟨physical x + c, h⟩

theorem nativeRadiusReadoutExactRaw (h : nativeRadiusReadoutTarget) : nativeRadiusReadoutTarget := h

end Poincare4D.ActualC3NativeRadiusReadout
#print axioms Poincare4D.ActualC3NativeRadiusReadout.nativeRadiusReadoutTarget
