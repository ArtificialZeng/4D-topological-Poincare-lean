import TypeIIOriginalChildTarget
import TypeIIDiskFramedTarget
import DesignLevelTubeTarget

/-!
# CL-ACTUAL-TYPE-II-STAGE-PLACEMENT: frozen raw target (items 1–3 of root review dda0fe009, SAME original child)

Root review `integration dda0fe009` ("Actual 4D box application") lists the remaining equations for the exact
original child. Let `P` be the SAME original parent/child/mirror spatial placement crossed with the identity on
physical height, and use the full stage radius `R = 2`. Then:
1. `P '' spanBox 2 L w₀` is the ORIGINAL stage box
   `{x | (x.1, x.2.2) ∈ toPair '' range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)}`;
2. pointwise, `P (boxLift W L (innerCircleMap 2 u))` is `toPair (Fdisk (u, 2))` at height `L`;
3. `P` is injective on the whole union, and `P '' d ∩ B_original` is exactly that circle.

This file states these with the SAME objects.
- **The placement** (`stagePlacement T D w`). On a prototype point `x` with `‖x.2.2‖ ≤ 2`, read `(x.1, x.2.2)` as a
  coface parameter `b`. Then apply the original `stdPath T D v ∘ childChart (T.sign D v) k ∘ mirrorIf (s ^^ true)`,
  where `mirrorIf` is the S4c `mirrorP` when the flag is set. Keep the height `x.2.1`. Other points are left fixed.
  This is the same placement that `stdPattern_eq_chart` composes with `signedTubeParam₀`.
- **The stage box** (`stageBox T D w L w₀`). This is the ORIGINAL closed box of root's review, verbatim.
- **The chart data.** `J` and `Fdisk` satisfy the same defining equations as in
  `nativeTypeIIDiskFramedOriginalChildTarget`: `J b = G (diskTwist b)` and `Fdisk = old ∘ J`.

**`stagePlacementTarget`.** For `0 < w₀ < W` and every `L`:
- `P` is injective on `{x | ‖x.2.2‖ ≤ 2}`;
- `P '' spanBox 2 L w₀ = stageBox`;
- through the disk-framed box chart, `P (diskFramedBox L w₀ (b.1, b.2, y)) = (Fdisk b, L + w₀ y)` for
  `y ∈ [-1, 1]`;
- `P (boxLift W L (innerCircleMap 2 u)) = (Fdisk (u, 2), L)` for every original `u`;
- `P '' (boxLift W L '' truncDisk 2) ∩ stageBox = range (u ↦ (Fdisk (u, 2), L))`.

Not claimed (root review items 3–4 and later):
- continuity, openness or local flatness of `P` (the actual open chart is needed for flatness);
- the signed/ramified Cantor gap and height identification, `θ` properties (1)–(4) and the hairs;
- Lemma 8.1, and the Step 3 mapping cylinder / `hstar₃`;
- Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIStagePlacement

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIDiskFramed (diskFramedBox)

/-- The S4c mirror when the flag is set. -/
def mirrorIf (m : Bool) (b : Parameters) : Parameters :=
  if m then Poincare4D.ActualDesignLevelTube.mirrorP b else b

/-- **The SAME original parent/child/mirror placement, crossed with the identity on height.** -/
def stagePlacement (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (x : Ambient) : Ambient :=
  if h : ‖x.2.2‖ ≤ 2 then
    let p := stdPath T D (T.children D w).1
      (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
        (mirrorIf (T.sign D (T.children D w).1 (T.children D w).2 ^^ true)
          (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 h⟩)))
    (p.1, x.2.1, (p.2 : ℂ))
  else x

/-- **The ORIGINAL stage box** (root review `dda0fe009`, verbatim). -/
def stageBox (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L w₀ : ℝ) : Set Ambient :=
  {x : Ambient | (x.1, x.2.2) ∈ toPair '' Set.range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)}

/-- The full-stage radius as a point of the coface disk. -/
def two : closedBall (0 : ℂ) 2 := ⟨2, by simp⟩

/-- **Items 1–3 of root review `dda0fe009` on the SAME original child.** -/
def stagePlacementTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {W w₀ : ℝ}, 0 < w₀ → w₀ < W → ∀ L : ℝ,
    ∃ (J : Parameters ≃ₜ Parameters) (Fdisk : Parameters → Parameters),
      (∀ b, J b = parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b)) ∧
      (∀ b, Fdisk b = stdPath T (D + 1) w (J b)) ∧
      InjOn (stagePlacement T D w) {x : Ambient | ‖x.2.2‖ ≤ 2} ∧
      stagePlacement T D w '' spanBox 2 L w₀ = stageBox T D w L w₀ ∧
      (∀ (b : Parameters) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
        stagePlacement T D w (diskFramedBox L w₀ (b.1, (b.2 : ℂ), y)) =
          ((Fdisk b).1, L + w₀ * y, ((Fdisk b).2 : ℂ))) ∧
      (∀ u : Real.Angle, stagePlacement T D w (boxLift W L (innerCircleMap 2 u)) =
        ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ))) ∧
      stagePlacement T D w '' (boxLift W L '' truncDisk 2) ∩ stageBox T D w L w₀ =
        range (fun u : Real.Angle => (((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) : Ambient))

end Poincare4D.ActualTypeIIStagePlacement
