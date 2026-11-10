import TypeIISecondPortTarget
import WhiteheadSpanningDiskSlice

/-!
# Lead diagnostic certificate: a clasp-sector slice at the fourth level of the unary branch

The accepted Type-II chain produces the incoming angle of the next port from the previous one by
`α ↦ −sigmaOf b α` (as an angle), where `b` is the tag of the source disk. `slice_generic` describes the
constant-angle slice of the actual tube as two meridian disks only for angles with a real lift in the generic window
`(15/128 + 33/4096, 2π − 15/128 − 33/4096)`.

**`claspSliceCertificateTarget`.** On a unary tree (no phase), start from the lower hatch `hatchAlpha false` and take
the tags `true, false, true`:

1. the angles are exactly `α₂ = 15π/8 + 15/64` (which is `secondInputAngle false true`), `α₃ = 25π/32 + 33/256` and
   `α₄ = −7π/128 + 225/1024`, each the negative of `sigmaOf` of the previous one as an angle;
2. `hatchAlpha false`, `α₂` and `α₃` are generic;
3. `α₄` lies in the open clasp sector `(−15/128, 15/128)`, and no generic real number represents it;
4. the constant-angle slice `tubeChart '' stageT ∩ {x | x.1 = α₄}` contains FOUR pairwise disjoint nonempty
   meridian disks `tubeChart '' ({s i} ×ˢ closedBall 0 2)`.

This is a statement about the angle recursion and about the actual tube chart. It does NOT assert anything about
`descPiece` at depth three or four, whose third- and fourth-port analogues of the accepted second-port theorem are not
proved. It records why the all-depth trace cannot be treated by `slice_generic` alone with the present parametrization.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIClaspCertificate

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT)
open Poincare4D.ActualTypeIIRamifiedHatch (hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIISecondPort (secondInputAngle)

/-- The generic window of `slice_generic`. -/
def Generic (θ : ℝ) : Prop := 15 / 128 + 33 / 4096 < θ ∧ θ < 2 * π - 15 / 128 - 33 / 4096

/-- The second, third and fourth incoming angles on the unary branch `false; true, false, true`. -/
def α₂ : ℝ := 15 * π / 8 + 15 / 64
def α₃ : ℝ := 25 * π / 32 + 33 / 256
def α₄ : ℝ := -(7 * π / 128) + 225 / 1024

/-- **The clasp-sector slice certificate.** -/
def claspSliceCertificateTarget : Prop :=
  -- (1) the exact angle chain
  α₂ = secondInputAngle false true ∧
  ((α₂ : ℝ) : Real.Angle) = -((sigmaOf true (hatchAlpha false) : ℝ) : Real.Angle) ∧
  ((α₃ : ℝ) : Real.Angle) = -((sigmaOf false α₂ : ℝ) : Real.Angle) ∧
  ((α₄ : ℝ) : Real.Angle) = -((sigmaOf true α₃ : ℝ) : Real.Angle) ∧
  -- (2) the first three are generic
  Generic (hatchAlpha false) ∧ Generic α₂ ∧ Generic α₃ ∧
  -- (3) the fourth is in the open clasp sector and has no generic representative
  (-(15 / 128) < α₄ ∧ α₄ < 15 / 128) ∧
  (∀ θ : ℝ, Generic θ → ((θ : ℝ) : Real.Angle) ≠ ((α₄ : ℝ) : Real.Angle)) ∧
  -- (4) four pairwise disjoint nonempty meridian disks in the slice at `α₄`
  ∃ s : Fin 4 → ℝ,
    (∀ i, tubeChart '' ({((s i : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ⊆
      tubeChart '' stageT ∩ {x | x.1 = ((α₄ : ℝ) : Real.Angle)}) ∧
    (∀ i j, i ≠ j → Disjoint (tubeChart '' ({((s i : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2))
      (tubeChart '' ({((s j : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2))) ∧
    (∀ i, (tubeChart '' ({((s i : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2)).Nonempty)

end Poincare4D.ActualTypeIIClaspCertificate
