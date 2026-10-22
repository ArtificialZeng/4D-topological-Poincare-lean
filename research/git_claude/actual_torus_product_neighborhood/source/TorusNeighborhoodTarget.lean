import TorusLoops

/-!
# CL-ACTUAL-TORUS-PRODUCT-NEIGHBORHOOD: frozen targets

All maps are built from the SAME actual `childTor T v j` (`ChildTorus.lean`) and the same actual
ingredients: local realization coordinates, `closedPlumbingHomeomorph`, `localInclusion` and `blockIn`. The
angular coordinates are unchanged; only the two ORIGINAL radii `normalRadius` and `faceRadius` move, and
they stay positive.

**Exact defect of the requested formula (`requestedFormulaDefect`).** The face-B torus has first radius
EXACTLY `normalRadius`. That is the edge of the plumbing arm `{‖z‖ ≤ normalRadius, ‖w‖ ≤ portRadius}`,
i.e. the PHYSICAL BOUNDARY of the child kinky handle; `childTor` lies in `FiniteKinkBoundary.boundarySet`.
The requested product `(normalRadius + s₁, faceRadius + s₂)` over a full ball around `0` therefore has
no plumbing point whenever `s₁ > 0` and `|s₂| < faceRadius − normalRadius`: both radii exceed
`normalRadius`, so the realization lies outside `closedCrossSet`. Topologically, away from the depth-2
attaching tube `childTor` sits in the manifold boundary of the complement. So no product `T² × D²` with
`childTor` as zero section can be an embedding with open image. That is an invariance-of-domain fact; it
is not formalized here and not used.

**Valid correction, frozen here.**
- **`collarTarget`.** The same `childTor` is the zero edge of a CLOSED collar product
  `(Circle × Circle) × halfSquare → T₃ − C₁₋₂`, where `halfSquare = {s ∈ closedBall 0 δ | s₁ ≤ 0}` and
  `δ = collarWidth = 1/32`. The first radius only moves inward. The product is a closed embedding.
- **`innerProductTarget` (CP1, closed product).** The interior Hopf torus `innerTorPoint`, at radii
  `(normalRadius − δ/2, faceRadius)`, has a closed product embedding of
  `(Circle × Circle) × closedBall 0 (δ/4)` with zero section `innerTorPoint`. The collar gives a
  homotopy in `T₃ − C₁₋₂` from `childTor` to `innerTorPoint`.
- **`innerChartTarget` (CP2, open chart).** The open product `(Circle × Circle) × ball 0 (δ/2)` is an OPEN
  embedding into the actual quotient `BlockUnion T`. Its range lies in `T₃ − C₁₋₂` and is open there.
  It comes with a homeomorphism onto its image and the explicit inverse radial/angular readout. This is
  distinct from CP1: a compact product being an embedding is not openness.
- **`innerPi1ZeroTarget`.** Every loop of the interior torus is null in `T₃ − C₁₋₂`.
- **`torusSurgeryInputTarget`.** The exposed Lemma 4.2 input: CP1, CP2, `innerPi1ZeroTarget`, and the
  already proved `torusPi1ZeroTarget` of `childTor`.

Norms on `ℝ × ℝ` are Mathlib's sup norm, so `closedBall 0 r` is a closed square (a topological 2-disk). The
product framing is topological only; no oriented smooth Kirby marking is claimed. Torus surgery and the
algebraic dual are NOT claimed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.TorusNeighborhood

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (childTor circlePatch faceRadius threeStagePrefix lowSpine)

/-- The collar width `δ`. -/
def collarWidth : ℝ := 1 / 32

/-- Radial changes that never increase the first radius: the closed half-square. -/
def halfSquare : Set (ℝ × ℝ) := {s | s ∈ closedBall (0 : ℝ × ℝ) collarWidth ∧ s.1 ≤ 0}

/-- Realization coordinates with the two original radii moved by `s`; the angles are unchanged. -/
def collarAmbient (u : Circle × Circle) (s : ℝ × ℝ) : KinkyPlumbing.Ambient :=
  ((normalRadius + s.1) • (u.1 : ℂ), (faceRadius + s.2) • (u.2 : ℂ))

theorem abs_le_of_mem_closedBall {s : ℝ × ℝ} {r : ℝ} (hs : s ∈ closedBall (0 : ℝ × ℝ) r) :
    |s.1| ≤ r ∧ |s.2| ≤ r := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hs
  exact hs

theorem collarAmbient_mem (u : Circle × Circle) {s : ℝ × ℝ} (hs : s ∈ halfSquare) :
    collarAmbient u s ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall hs.1
  have hs1 := hs.2
  rw [abs_le] at h1 h2
  have hn : normalRadius = 1 / 8 := by norm_num [normalRadius]
  have hp : portRadius = 1 / 4 := by norm_num [portRadius]
  have hf : faceRadius = 3 / 16 := by
    rw [faceRadius, ThreeStageMeridian.gap_val, hn]; norm_num
  have hw : collarWidth = 1 / 32 := rfl
  right
  constructor
  · change ‖(normalRadius + s.1) • (u.1 : ℂ)‖ ≤ normalRadius
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_le, hn]
    rw [hw] at h1
    constructor <;> linarith
  · change ‖(faceRadius + s.2) • (u.2 : ℂ)‖ ≤ portRadius
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_le, hf, hp]
    rw [hw] at h2
    constructor <;> linarith

/-- The collar point of the child block `v` at its kink `j`. -/
def collarPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × halfSquare) : BlockUnion T :=
  blockIn T 1 v (FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
    ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨collarAmbient p.1 p.2.1, collarAmbient_mem p.1 p.2.2⟩))

theorem zero_mem_halfSquare : (0 : ℝ × ℝ) ∈ halfSquare :=
  ⟨mem_closedBall_self (by norm_num [collarWidth]), le_rfl⟩

/-- The centre of the interior product: the first radius moved inward by `δ/2`. -/
def innerCentre : ℝ × ℝ := (-(collarWidth / 2), 0)

theorem inner_mem_halfSquare {t : ℝ × ℝ} (ht : t ∈ closedBall (0 : ℝ × ℝ) (collarWidth / 2)) :
    innerCentre + t ∈ halfSquare := by
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall ht
  rw [abs_le] at h1 h2
  have hw : (0 : ℝ) < collarWidth := by norm_num [collarWidth]
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    simp only [innerCentre, Prod.fst_add, Prod.snd_add, zero_add, Real.norm_eq_abs, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [innerCentre, Prod.fst_add]
    linarith

theorem closedBall_quarter_subset : closedBall (0 : ℝ × ℝ) (collarWidth / 4) ⊆ closedBall 0 (collarWidth / 2) :=
  closedBall_subset_closedBall (by norm_num [collarWidth])

/-- The interior Hopf torus: radii `(normalRadius − δ/2, faceRadius)`. -/
def innerTorPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (u : Circle × Circle) :
    BlockUnion T :=
  collarPoint T v j (u, ⟨innerCentre, by
    simpa using inner_mem_halfSquare (t := 0) (mem_closedBall_self (by norm_num [collarWidth]))⟩)

/-- The closed product of the interior torus. -/
def innerClosedPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × closedBall (0 : ℝ × ℝ) (collarWidth / 4)) : BlockUnion T :=
  collarPoint T v j (p.1, ⟨innerCentre + p.2.1, inner_mem_halfSquare (closedBall_quarter_subset p.2.2)⟩)

/-- The open product of the interior torus. -/
def innerOpenPoint (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) : BlockUnion T :=
  collarPoint T v j (p.1, ⟨innerCentre + p.2.1, inner_mem_halfSquare (ball_subset_closedBall p.2.2)⟩)

/-- The inverse radial/angular readout of realization coordinates around the interior torus. -/
def innerReadout (a : KinkyPlumbing.Ambient) : (ℂ × ℂ) × (ℝ × ℝ) :=
  ((a.1 / (‖a.1‖ : ℂ), a.2 / (‖a.2‖ : ℂ)), (‖a.1‖ - (normalRadius - collarWidth / 2), ‖a.2‖ - faceRadius))

/-- **Exact defect of the requested full-ball formula (frozen).** -/
def requestedFormulaDefect : Prop :=
  (∀ (u : Circle × Circle) (s : ℝ × ℝ), 0 < s.1 → |s.2| < faceRadius - normalRadius →
      collarAmbient u s ∉ KinkyPlumbing.closedCrossSet normalRadius portRadius) ∧
  ∀ (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (u : Circle × Circle),
    FiniteKinkPlumbing.localInclusion (T.sign 1 v) j (circlePatch (T.sign 1 v j) u) ∈
      FiniteKinkBoundary.boundarySet (T.sign 1 v)

/-- **Closed collar with `childTor` as its zero edge (frozen).** -/
def collarTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)),
      IsClosedEmbedding (collarPoint T v j) ∧
      (∀ p, collarPoint T v j p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ u, collarPoint T v j (u, ⟨0, zero_mem_halfSquare⟩) = (childTor T v j u).val)

/-- **CP1: closed product of the interior torus (frozen).** -/
def innerProductTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)),
      IsClosedEmbedding (innerClosedPoint T v j) ∧
      (∀ p, innerClosedPoint T v j p ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ u, innerClosedPoint T v j (u, ⟨0, mem_closedBall_self (by norm_num [collarWidth])⟩) =
        innerTorPoint T v j u) ∧
      ∃ H : C(I × (Circle × Circle), BlockUnion T), (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
        (∀ u, H (0, u) = (childTor T v j u).val) ∧ ∀ u, H (1, u) = innerTorPoint T v j u

/-- **CP2: open product chart of the interior torus (frozen).** -/
def innerChartTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)),
      IsOpenEmbedding (innerOpenPoint T v j) ∧
      (∀ p, innerOpenPoint T v j p ∈ threeStagePrefix T \ lowSpine T) ∧
      IsOpen ((Subtype.val : ThreeStageMeridian.ThreeStageLowSpineComplement T → BlockUnion T) ⁻¹'
        range (innerOpenPoint T v j)) ∧
      (∃ e : ((Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2)) ≃ₜ range (innerOpenPoint T v j),
        ∀ p, (e p : BlockUnion T) = innerOpenPoint T v j p) ∧
      (∀ u, innerOpenPoint T v j (u, ⟨0, mem_ball_self (by norm_num [collarWidth])⟩) = innerTorPoint T v j u) ∧
      ∀ p : (Circle × Circle) × ball (0 : ℝ × ℝ) (collarWidth / 2),
        innerReadout (collarAmbient p.1 (innerCentre + p.2.1)) = (((p.1.1 : ℂ), (p.1.2 : ℂ)), p.2.1)

/-- **Every loop of the interior torus is null (frozen).** -/
def innerPi1ZeroTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (γ : C(loopCircle, Circle × Circle)),
      ∃ H : C(I × loopCircle, BlockUnion T), (∀ p, H p ∈ threeStagePrefix T \ lowSpine T) ∧
        (∀ θ, H (0, θ) = innerTorPoint T v j (γ θ)) ∧ ∃ x, ∀ θ, H (1, θ) = x

/-- **The exposed Lemma 4.2 torus-surgery input (frozen).** -/
def torusSurgeryInputTarget : Prop :=
  innerProductTarget ∧ innerChartTarget ∧ innerPi1ZeroTarget ∧ DistinguishedTorus.torusPi1ZeroTarget

end Poincare4D.TorusNeighborhood

#print Poincare4D.TorusNeighborhood.requestedFormulaDefect
#print Poincare4D.TorusNeighborhood.collarTarget
#print Poincare4D.TorusNeighborhood.innerProductTarget
#print Poincare4D.TorusNeighborhood.innerChartTarget
#print Poincare4D.TorusNeighborhood.innerPi1ZeroTarget
#print Poincare4D.TorusNeighborhood.torusSurgeryInputTarget
