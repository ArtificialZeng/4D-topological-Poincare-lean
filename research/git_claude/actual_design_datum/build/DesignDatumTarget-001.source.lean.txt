import DesignComponents

/-!
# CL-ACTUAL-DESIGN-DATUM: frozen targets (standardness lane, leaf S4b)

The model side of Freedman's Theorem 8.1 (`research/git_claude/docs/THEOREM81-MODEL.md` §2) needs from the
Casson-handle side a tree of CHARTED Whitehead stages: the children of a tube are standard Whitehead tubes in
disjoint sub-tori of its chart. This leaf supplies that structure for the standard frontier design of S3/S4.

* **The prototype tube.** `signedTubeParam₀ false b` is the zero-framed twisted prototype Whitehead tube
  `tubeChart (θ, θ² · z)`, and `signedTubeParam₀ true` is its mirror (complex conjugate in the disk factor).
  `prototypeTubeTarget` records this literally.
* **`childChartTarget`.** For every sign vector of an `n`-kink parent there are charts `chart k` of the model solid
  torus into the parent's coattaching parameters, characterized by
  `cofaceParam n (chart k b) = targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b))`.
  The charts have these properties:
  - each is a closed embedding;
  - the charts of distinct children have disjoint images;
  - every image lies in the open solid torus;
  - each standard child pattern factors as `stdPattern sign k = chart k ∘ signedTubeParam₀ (sign k xor true) ∘
    parameterGauge true (sign k)`, so its tube is `chart k '' (prototype tube)`.
* **`standardStagesTarget`.** Along the original tree, every standard stage is its parent's parametrization composed
  with the child chart, the signed prototype Whitehead tube and the gauge. The charts are closed embeddings into
  the open solid torus, and the charts of siblings are disjoint.

Not claimed: the link-theoretic statement that the prototype core is a Whitehead curve; the 4D Cantor stages
`X^e_n × I_e`; Theorem 8.1; Casson standardness; DET; Poincaré.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDatum

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **The prototype tube, literally.** -/
def prototypeTubeTarget : Prop :=
  (∀ b : Parameters, ((signedTubeParam₀ false b).1, ((signedTubeParam₀ false b).2 : ℂ)) =
      Poincare4D.BingShrinking.Whitehead.tubeChart (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ))) ∧
  (∀ b : Parameters, ((signedTubeParam₀ true b).1, ((signedTubeParam₀ true b).2 : ℂ)) =
      ((Poincare4D.BingShrinking.Whitehead.tubeChart (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ))).1,
        (starRingEnd ℂ) (Poincare4D.BingShrinking.Whitehead.tubeChart
          (b.1, ((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ))).2))

/-- **Child charts of an `n`-kink parent.** -/
def childChartTarget : Prop :=
  ∀ {n : ℕ} (sign : Fin n → Bool),
    ∃ chart : Fin n → Parameters → Parameters,
      (∀ k b, cofaceParam n (chart k b) =
        targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b))) ∧
      (∀ k, IsClosedEmbedding (chart k)) ∧
      (∀ k j, k ≠ j → Disjoint (range (chart k)) (range (chart j))) ∧
      (∀ k, range (chart k) ⊆ interiorP) ∧
      (∀ k a, stdPattern sign k a =
        chart k (signedTubeParam₀ (sign k ^^ true) (parameterGauge true (sign k) a))) ∧
      (∀ k, range (stdPattern sign k) = chart k '' range (signedTubeParam₀ (sign k ^^ true)))

/-- **The standard frontier stages are charted signed prototype Whitehead tubes.** -/
def standardStagesTarget : Prop :=
  ∀ T : LevelTree,
    ∃ chart : ∀ D, Vertex T (D + 1) → Parameters → Parameters,
      (∀ D w, IsClosedEmbedding (chart D w)) ∧
      (∀ D w, range (chart D w) ⊆ interiorP) ∧
      (∀ D (w w' : Vertex T (D + 1)), (T.children D w).1 = (T.children D w').1 → w ≠ w' →
        Disjoint (range (chart D w)) (range (chart D w'))) ∧
      (∀ D (w : Vertex T (D + 1)), stdPath T (D + 1) w =
        stdPath T D (T.children D w).1 ∘ chart D w ∘
          signedTubeParam₀ (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) ∘
          parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2))

end Poincare4D.ActualDesignDatum

#print axioms Poincare4D.ActualDesignDatum.prototypeTubeTarget
#print axioms Poincare4D.ActualDesignDatum.childChartTarget
#print axioms Poincare4D.ActualDesignDatum.standardStagesTarget
