import TwistedFramingTarget
import DesignDatum

/-!
# CL-ACTUAL-TYPE-II-ORIGINAL-CHILD: frozen raw target (S10 successor on the SAME original signed child)

Codex root named this successor in `integration 083baf6cb`, and its root review `dda0fe009` gives its Lean shape. It
transports the approved disk-framed type II coordinates (`CL-ACTUAL-TYPE-II-DISK-FRAMED`, `68492bb87`) to the SAME
original signed child.

The setting is the original `LevelTree T`, a depth `D` and a vertex `w : Vertex T (D + 1)` with parent port
`(v, k) = T.children D w`. Put `s = T.sign D v k` and `G = parameterGauge true s`. The old parametrization is
`old = stdPath T (D + 1) w`, and by `stdPath_succ`, `stdPattern_eq_chart` it equals
`stdPath T D v ∘ childChart (T.sign D v) k ∘ signedTubeParam₀ (s ^^ true) ∘ G`. Everything is kept: the original
`Parameters`, `childChart`, parent `stdPath` and marks.

The new objects are:
- `kappa u = conj (relativeFrame u)`, a unit;
- `diskTwist (u, z) = (u, kappa u · z)`;
- `diskParam m (u, z)`, which packages `tubeChart (u, collarNormal u · z)` and applies the existing mirror to the
  output normal coordinate when `m = true`. This is exactly how `signedTubeParam₀` packages
  `tubeChart (u, u.toCircle² · z)`.

**`nativeTypeIIDiskFramedOriginalChildTarget`.** There are `J : Parameters ≃ₜ Parameters` and `Fdisk` such that:
- `J b = G (diskTwist b)`. Here `G = G⁻¹`, since `G` is involutive, so the transition from the new disk coordinates to
  the old ones is `G⁻¹ ∘ diskTwist`, and `G` stays visible;
- `Fdisk b = old (J b)`;
- `Fdisk b = stdPath T D v (childChart (T.sign D v) k (diskParam (s ^^ true) b))`;
- `Fdisk` is a closed embedding with the same range as `old`;
- every old mark is kept: `Fdisk (J.symm a) = old a`;
- `J` keeps the normal norm, `‖(J b).2‖ = ‖b.2‖`.

`J` is a second chart of the SAME physical torus. It is not claimed to be isotopic to the old marking relative to
anything: by `noCollarRotation_holds` there is no real phase.

Not claimed, all open inputs:
- the actual 4D level/box identification and the placement map `P` (root review items 1–4);
- `θ` properties (1)–(4), the Cantor hairs and the Step 3 relative mapping cylinder;
- Casson standardness, DET and Poincaré.

No star-likeness or final geometry is assumed.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOriginalChild

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge signedTubeParam₀)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart collarNormal)
open Poincare4D.ActualTwistedLongitudeFraming (relativeFrame)

/-- The unit transition `conj (relativeFrame u)` from the disk-framed to the twisted fiber coordinate. -/
def kappa (u : Real.Angle) : ℂ := (starRingEnd ℂ) (relativeFrame u)

theorem norm_kappa (u : Real.Angle) : ‖kappa u‖ = 1 := by
  rw [kappa, Complex.norm_conj, Poincare4D.ActualTwistedLongitudeFraming.relativeFrame, norm_mul, norm_pow,
    Circle.norm_coe, one_pow, one_mul, Complex.norm_conj,
    Poincare4D.BingShrinking.Whitehead.norm_collarNormal]

/-- The fiber twist `(u, z) ↦ (u, kappa u · z)` on the original coface parameters. -/
def diskTwist (b : Parameters) : Parameters :=
  (b.1, ⟨kappa b.1 * (b.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_kappa, one_mul]
    exact mem_closedBall_zero_iff.1 b.2.property⟩)

/-- The disk-framed signed tube in coface coordinates: `tubeChart (u, collarNormal u · z)`, mirrored in the output
normal coordinate when `m = true` (the same packaging as `signedTubeParam₀`). -/
def diskParam (m : Bool) (b : Parameters) : Parameters :=
  let y := tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))
  (y.1, ⟨if m then (starRingEnd ℂ) y.2 else y.2, by
    rw [mem_closedBall_zero_iff]
    have hy : ‖y.2‖ ≤ 2 := Poincare4D.BingShrinking.Whitehead.norm_tubeChart_le (u := b.1)
      (by rw [norm_mul, Poincare4D.BingShrinking.Whitehead.norm_collarNormal, one_mul]
          exact mem_closedBall_zero_iff.1 b.2.property)
    cases m
    · exact hy
    · change ‖(starRingEnd ℂ) y.2‖ ≤ 2
      simpa only [Complex.norm_conj] using hy⟩)

/-- **The disk-framed type II coordinates on the SAME original signed child.** -/
def nativeTypeIIDiskFramedOriginalChildTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)),
    ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters),
      (∀ b, J b = parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b)) ∧
      (∀ b, Fdisk b = stdPath T (D + 1) w (J b)) ∧
      (∀ b, Fdisk b = stdPath T D (T.children D w).1
          (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
            (diskParam (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) b))) ∧
      IsClosedEmbedding Fdisk ∧
      Set.range Fdisk = Set.range (stdPath T (D + 1) w) ∧
      (∀ a, Fdisk (J.symm a) = stdPath T (D + 1) w a) ∧
      (∀ b, ‖((J b).2 : ℂ)‖ = ‖(b.2 : ℂ)‖)

end Poincare4D.ActualTypeIIOriginalChild
