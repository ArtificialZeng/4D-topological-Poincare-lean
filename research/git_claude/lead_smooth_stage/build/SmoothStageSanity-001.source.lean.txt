import SmoothStageReduction

/-!
# LEAD-CL-SMOOTH-STAGE: sanity of the frozen statements

* `unaryTree`, `unarySeam`: a concrete tree with one positive kink at every vertex and its seam in stage `1`;
  the original combinatorial inputs of every seam statement are inhabited, with positive attaching radius.
* `parentMark_eq_childMark`: the two readings of a seam agree (the original corrected edge).
* `closedSeam_disjoint_interiorRegion`, `closedSeam_nonempty`: a closed seam is nonempty and contains no
  block-interior point, so the canonical charts alone never cover a seam.
* Model checks: the core lies in the model and in every phase window around its phase; the rim is in the model
  boundary; the parent piece misses the core and contains the parent boundary outside the rim; the child side
  of the model stops at `‖ζ‖ = δ`.
* `false_variant_refuted`: the variant "every closed seam lies in the canonical block charts" is false for the
  unary tree (the archived probe `FalseVariant` is the same statement, rejected).
* `rim_is_boundary_and_seam`: the variant "the seam core and the model boundary are disjoint" is false.

Nothing here inhabits `StageBase`, `SeamCollar` or `RoundedSeam` for a tree with a kink: those are the open
targets.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Ambient normalRadius)
open PlacementContractR3 (Stage blockIn physicalBoundary blockBoundary SmoothStage)

/-- A concrete tree with one positive kink at every vertex. -/
def unaryTree : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun _ _ _ => false
  children := fun _ =>
    { toFun := fun _ => ⟨0, 0⟩
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun x => by
        rcases x with ⟨v, k⟩
        have hv : v = 0 := Subsingleton.elim _ _
        have hk : k = 0 := Subsingleton.elim _ _
        cases hv
        cases hk
        rfl }

theorem unary_has_kink : 0 < unaryTree.kinkCount 0 (rootVertex unaryTree) := by decide

/-- The seam of the unary tree in stage `1`. -/
def unarySeam : SeamIndex unaryTree 1 where
  d := 0
  hd := Nat.zero_lt_one
  w := ⟨0, by change 0 < 1; decide⟩

theorem unarySeam_delta_pos : 0 < unarySeam.delta :=
  ExplicitFiniteGeneratorTubes.radius_pos _ _

variable {T : LevelTree} {m : ℕ}

theorem SeamIndex.delta_pos (s : SeamIndex T m) : 0 < s.delta :=
  ExplicitFiniteGeneratorTubes.radius_pos _ _

/-- The two readings of a seam agree: the original corrected edge of the carrier. -/
theorem parentMark_eq_childMark (s : SeamIndex T m) (a : FiniteKinkPorts.OuterTorus s.count) :
    s.parentMark a = s.childMark a := by
  apply Subtype.ext
  exact (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
    T s.d s.w _ _).mpr ⟨a, rfl, rfl⟩

/-- A parameter of the closed seam. -/
def seamParameter (q : ℕ) : FiniteKinkPorts.OuterTorus q :=
  (⟨(FiniteKinkPorts.outerRadius q : ℂ), by
      rw [mem_sphere_zero_iff_norm]
      simp [abs_of_pos (FiniteKinkPorts.outerRadius_pos q)]⟩,
    GlobalPlumbingCore.normalZero)

theorem closedSeam_nonempty (s : SeamIndex T m) : (closedSeam T m s).Nonempty :=
  ⟨_, ⟨seamParameter _, rfl⟩⟩

theorem closedSeam_subset_seamLocus (s : SeamIndex T m) : closedSeam T m s ⊆ seamLocus T m :=
  fun _ hx => mem_iUnion.mpr ⟨s, hx⟩

theorem closedSeam_disjoint_interiorRegion (s : SeamIndex T m) :
    Disjoint (closedSeam T m s) (interiorRegion T m) := by
  rw [disjoint_left]
  intro x hx hi
  exact interiorRegion_not_seamLocus hi (closedSeam_subset_seamLocus s hx)

/-- A closed seam lies in both adjacent blocks. -/
theorem closedSeam_subset_parent (s : SeamIndex T m) :
    closedSeam T m s ⊆ range (blockIn T m s.d (le_of_lt s.hd) s.parent) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, parentMark_eq_childMark s a⟩

/-- **Refutation of the false variant** "every closed seam is covered by the canonical block charts". -/
theorem false_variant_refuted :
    ¬ ∀ (T : LevelTree) (m : ℕ) (s : SeamIndex T m), closedSeam T m s ⊆ interiorRegion T m := by
  intro h
  obtain ⟨x, hx⟩ := closedSeam_nonempty unarySeam
  exact disjoint_left.mp (closedSeam_disjoint_interiorRegion unarySeam) hx (h _ _ _ hx)

/-- The canonical charts do not cover the unary stage `1`. -/
theorem unary_interiorRegion_ne_univ : interiorRegion unaryTree 1 ≠ univ := by
  intro h
  obtain ⟨x, hx⟩ := closedSeam_nonempty unarySeam
  exact disjoint_left.mp (closedSeam_disjoint_interiorRegion unarySeam) hx (h ▸ mem_univ x)

/-! ### Model checks -/

theorem core_subset_model {δ ε : ℝ} (hε : 0 < ε) : seamModelCore δ ⊆ seamModel δ ε := by
  rintro q ⟨h0, hq⟩
  refine ⟨by rw [h0, abs_zero]; exact hε, by linarith, Or.inl (le_of_eq h0)⟩

/-- The rim point `(τ, δ)`. -/
def rimPoint (τ δ : ℝ) : ℂ × ℂ := ((τ : ℂ), (δ : ℂ))

theorem rimPoint_norm {τ δ : ℝ} (hδ : 0 < δ) : ‖(rimPoint τ δ).2‖ = δ := by
  change ‖(δ : ℂ)‖ = δ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]

theorem rimPoint_im (τ δ : ℝ) : (rimPoint τ δ).1.im = 0 := Complex.ofReal_im τ

/-- The rim is in the core, in the model boundary and in the phase window of its own phase. -/
theorem rim_is_boundary_and_seam {τ δ : ℝ} (hδ : 0 < δ) :
    rimPoint τ δ ∈ seamModelCore δ ∩ seamModelBoundary δ ∩ phaseWindow τ := by
  refine ⟨⟨⟨rimPoint_im τ δ, (rimPoint_norm hδ).le⟩, Or.inl ⟨rimPoint_im τ δ, (rimPoint_norm hδ).ge⟩⟩, ?_⟩
  change |((τ : ℂ)).re - τ| < 1 / 4
  rw [Complex.ofReal_re, sub_self, abs_zero]
  norm_num

/-- **Refutation of the second false variant** "the seam core and the model boundary are disjoint". -/
theorem false_model_variant_refuted : ¬ ∀ δ : ℝ, 0 < δ → Disjoint (seamModelCore δ) (seamModelBoundary δ) := by
  intro h
  have h1 := rim_is_boundary_and_seam (τ := 0) (δ := 1) one_pos
  exact disjoint_left.mp (h 1 one_pos) h1.1.1 h1.1.2

theorem parentPiece_disjoint_core (δ ε : ℝ) : Disjoint (parentPiece δ ε) (seamModelCore δ) := by
  rw [disjoint_left]
  rintro q ⟨-, hq⟩ ⟨h0, hn⟩
  rcases hq with hq | hq
  · exact absurd h0 (ne_of_lt hq)
  · exact absurd hn (not_le.mpr hq)

/-- The parent boundary just outside the rim is a point of the parent piece and of the model boundary. -/
theorem outside_rim_mem {τ δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    rimPoint τ (δ + ε / 2) ∈ parentPiece δ ε ∩ seamModelBoundary δ := by
  have hn : ‖(rimPoint τ (δ + ε / 2)).2‖ = δ + ε / 2 := rimPoint_norm (by linarith)
  have h0 : (rimPoint τ (δ + ε / 2)).1.im = 0 := rimPoint_im τ _
  refine ⟨⟨⟨by rw [h0, abs_zero]; exact hε, by rw [hn]; linarith, Or.inl (le_of_eq h0)⟩,
    Or.inr (by rw [hn]; linarith)⟩, Or.inl ⟨h0, by rw [hn]; linarith⟩⟩

/-- On the child side the model stops at the rim radius. -/
theorem model_child_side {δ ε : ℝ} {q : ℂ × ℂ} (hq : q ∈ seamModel δ ε) (hpos : 0 < q.1.im) : ‖q.2‖ ≤ δ := by
  rcases hq.2.2 with h | h
  · exact absurd hpos (not_lt.mpr h)
  · exact h

/-- The child formula at depth zero has base radius `outerRadius` and normal radius `(normalRadius/δ)‖ζ‖`. -/
theorem childCoord_zero_depth (nC : ℕ) (tw : ℤ) (δ : ℝ) (q : ℂ × ℂ) (h0 : q.1.im = 0) :
    ‖(childCoord nC tw δ q).1‖ = FiniteKinkPorts.outerRadius nC := by
  have he : ‖eArg q.1.re‖ = 1 := Circle.norm_coe _
  change ‖(FiniteKinkPorts.outerRadius nC - q.1.im) • eArg q.1.re‖ = _
  rw [h0, sub_zero, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_pos (FiniteKinkPorts.outerRadius_pos nC)]

end Poincare4D.SmoothStageLead
