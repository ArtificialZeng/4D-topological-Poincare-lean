import I5XStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] {U : Opens P}

private theorem interior_iff_height (w : W U) :
    w ∈ interiorStratum U ↔ 0 < (w.val.2 : ℝ) ∧ (w.val.2 : ℝ) < 1 := by
  constructor
  · intro hw
    refine ⟨lt_of_le_of_ne w.val.2.property.1 ?_, lt_of_le_of_ne w.val.2.property.2 ?_⟩
    · intro he
      have ht : w.val.2 = 0 := Subtype.ext he.symm
      exact hw (Or.inl ⟨w.val.1, Subtype.ext (Prod.ext rfl ht.symm)⟩)
    · intro he
      have ht : w.val.2 = 1 := Subtype.ext he
      have hu := w.property.resolve_left (fun h => lt_irrefl _ (ht ▸ h))
      exact hw (Or.inr ⟨⟨w.val.1, hu⟩, Subtype.ext (Prod.ext rfl ht.symm)⟩)
  · rintro ⟨hl, hh⟩
    rintro (⟨p, rfl⟩ | ⟨u, rfl⟩)
    · exact (lt_irrefl 0) hl
    · exact (lt_irrefl 1) hh

private def buffer (s : ℝ) := min |s| (1 / 2 : ℝ)

private theorem buffer_nonneg (s : ℝ) : 0 ≤ buffer s := le_min (abs_nonneg _) (by norm_num)
private theorem buffer_le (s : ℝ) : buffer s ≤ 1 / 2 := min_le_right _ _
private theorem buffer_pos {s : ℝ} (hs : 0 < s) : 0 < buffer s :=
  lt_min (abs_pos.mpr hs.ne') (by norm_num)

private def pushHeight (s : ℝ) (t : unitInterval) : unitInterval :=
  ⟨max (buffer s) (min (1 - buffer s) (t : ℝ)),
    ⟨(buffer_nonneg s).trans (le_max_left _ _),
      max_le (by linarith [buffer_le s]) ((min_le_right _ _).trans t.property.2)⟩⟩

private def pushIn (z : ℝ × W U) : W U :=
  ⟨(z.2.val.1, pushHeight z.1 z.2.val.2), z.2.property.imp_left (fun ht => by
    change max (buffer z.1) (min (1 - buffer z.1) (z.2.val.2 : ℝ)) < 1
    exact max_lt (by linarith [buffer_le z.1]) ((min_le_right _ _).trans_lt ht))⟩

private theorem pushIn_fixed (s : ℝ) (w : W U)
    (hl : buffer s ≤ (w.val.2 : ℝ)) (hh : (w.val.2 : ℝ) ≤ 1 - buffer s) :
    pushIn (s, w) = w := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change max (buffer s) (min (1 - buffer s) (w.val.2 : ℝ)) = w.val.2
  rw [min_eq_right hh, max_eq_right hl]

private theorem pushIn_zero (w : W U) : pushIn (0, w) = w := by
  apply pushIn_fixed
  · simpa [buffer] using w.val.2.property.1
  · simpa [buffer] using w.val.2.property.2

private theorem pushIn_interior {s : ℝ} (hs : 0 < s) (w : W U) :
    pushIn (s, w) ∈ interiorStratum U := by
  apply (interior_iff_height _).mpr
  change 0 < max (buffer s) (min (1 - buffer s) (w.val.2 : ℝ)) ∧
    max (buffer s) (min (1 - buffer s) (w.val.2 : ℝ)) < 1
  exact ⟨(buffer_pos hs).trans_le (le_max_left _ _),
    max_lt (by linarith [buffer_le s]) ((min_le_left _ _).trans_lt (by linarith [buffer_pos hs]))⟩

private theorem continuous_buffer : Continuous buffer := continuous_abs.min continuous_const

private theorem continuous_height : Continuous (fun w : W U => (w.val.2 : ℝ)) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

private theorem continuous_pushIn : Continuous (pushIn : ℝ × W U → W U) := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (((continuous_buffer.comp continuous_fst).max
      ((continuous_const.sub (continuous_buffer.comp continuous_fst)).min
        (continuous_height.comp continuous_snd))).subtype_mk _)

private theorem open_parameter_for_compact {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {O : Set (ℝ × A)} (hO : IsOpen O) (h0 : ({0} : Set ℝ) ×ˢ (univ : Set A) ⊆ O) :
    ∃ D : Set ℝ, IsOpen D ∧ 0 ∈ D ∧ D ×ˢ (univ : Set A) ⊆ O := by
  obtain ⟨D, E, hD, _, h0D, hE, hDE⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO h0
  exact ⟨D, hD, h0D rfl, (Set.prod_mono Subset.rfl hE).trans hDE⟩

/-- Move any compact null-homotopy into the interior inside the same open band,
fixing its original loop and basepoint. The literal cap permits this vertical push. -/
theorem exists_interior_nullhomotopy {B : Set (W U)} (hB : IsOpen B)
    {x : W U} (γ : Path x x) (hγ : ∀ t, γ t ∈ interiorStratum U)
    (F : γ.Homotopy (.refl x)) (hF : ∀ z, F z ∈ B) :
    ∃ F' : γ.Homotopy (.refl x), ∀ z, F' z ∈ B ∩ interiorStratum U := by
  let O₁ : Set (ℝ × (unitInterval × unitInterval)) :=
    {z | pushIn (z.1, F z.2) ∈ B}
  have hO₁ : IsOpen O₁ :=
    hB.preimage (continuous_pushIn.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
  have hzero₁ : ({0} : Set ℝ) ×ˢ (univ : Set (unitInterval × unitInterval)) ⊆ O₁ := by
    rintro ⟨s, z⟩ ⟨hs, _⟩
    change s = 0 at hs
    subst s
    change pushIn (0, F z) ∈ B
    rw [pushIn_zero]
    exact hF z
  let O₂ : Set (ℝ × unitInterval) :=
    {z | buffer z.1 < ((γ z.2).val.2 : ℝ) ∧ ((γ z.2).val.2 : ℝ) < 1 - buffer z.1}
  have hc₁ := continuous_buffer.comp (continuous_fst : Continuous (Prod.fst : ℝ × unitInterval → ℝ))
  have hc₂ : Continuous (fun z : ℝ × unitInterval => ((γ z.2).val.2 : ℝ)) :=
    continuous_height.comp (γ.continuous.comp continuous_snd)
  have hO₂ : IsOpen O₂ := (isOpen_lt hc₁ hc₂).inter (isOpen_lt hc₂ (continuous_const.sub hc₁))
  have hzero₂ : ({0} : Set ℝ) ×ˢ (univ : Set unitInterval) ⊆ O₂ := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    change s = 0 at hs
    subst s
    change buffer 0 < ((γ t).val.2 : ℝ) ∧ ((γ t).val.2 : ℝ) < 1 - buffer 0
    simpa [buffer] using (interior_iff_height (γ t)).mp (hγ t)
  obtain ⟨D₁, ho₁, h₁, hD₁⟩ := open_parameter_for_compact hO₁ hzero₁
  obtain ⟨D₂, ho₂, h₂, hD₂⟩ := open_parameter_for_compact hO₂ hzero₂
  obtain ⟨ε, hε, hsmall⟩ := Metric.isOpen_iff.mp (ho₁.inter ho₂) 0 ⟨h₁, h₂⟩
  let s := ε / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : s ∈ D₁ ∩ D₂ := hsmall (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]; dsimp [s]; linarith)
  have hfix (t : unitInterval) : pushIn (s, γ t) = γ t := by
    have ht : (s, t) ∈ O₂ := hD₂ (show (s, t) ∈ D₂ ×ˢ univ from ⟨hs'.2, mem_univ _⟩)
    exact pushIn_fixed s _ ht.1.le ht.2.le
  have hx : pushIn (s, x) = x := by simpa only [γ.source] using hfix 0
  let F' : γ.Homotopy (.refl x) :=
    { toFun := fun z => pushIn (s, F z)
      continuous_toFun := continuous_pushIn.comp (continuous_const.prodMk F.continuous)
      map_zero_left := fun t => by rw [F.apply_zero]; exact hfix t
      map_one_left := fun t => by rw [F.apply_one]; exact hx
      prop' := by
        intro t u hu
        rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl
        · change pushIn (s, F (t, 0)) = γ 0
          rw [F.source, γ.source]
          exact hx
        · change pushIn (s, F (t, 1)) = γ 1
          rw [F.target, γ.target]
          exact hx }
  refine ⟨F', fun z => ?_⟩
  have hz : (s, z) ∈ O₁ := hD₁ (show (s, z) ∈ D₁ ×ˢ univ from ⟨hs'.1, mem_univ _⟩)
  exact ⟨hz, pushIn_interior hs _⟩

/-- A compact family can move off the two ambient side strata through any
open neighborhood that initially contains it. -/
theorem exists_interior_push_in_neighborhood {A : Type} [TopologicalSpace A] [CompactSpace A]
    {B : Set (W U)} (hB : IsOpen B) (f : C(A, W U)) (hf : ∀ a, f a ∈ B) :
    ∃ H : C(unitInterval × A, W U), (∀ a, H (0, a) = f a) ∧
      (∀ z, H z ∈ B) ∧ (∀ a, H (1, a) ∈ interiorStratum U) := by
  let O : Set (ℝ × A) := {z | pushIn (z.1, f z.2) ∈ B}
  have hO : IsOpen O :=
    hB.preimage (continuous_pushIn.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))
  have hzero : ({0} : Set ℝ) ×ˢ (univ : Set A) ⊆ O := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    change s = 0 at hs
    subst s
    change pushIn (0, f x) ∈ B
    rw [pushIn_zero]
    exact hf x
  obtain ⟨D, ho, h0, hD⟩ := open_parameter_for_compact hO hzero
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp ho 0 h0
  let s := ε / 2
  have hs : 0 < s := by dsimp [s]; linarith
  let H : C(unitInterval × A, W U) :=
    ⟨fun z => pushIn (s * (z.1 : ℝ), f z.2), continuous_pushIn.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
        (f.continuous.comp continuous_snd))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro a
    change pushIn (s * (0 : ℝ), f a) = f a
    rw [mul_zero, pushIn_zero]
  · intro z
    have hsmall : s * (z.1 : ℝ) ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs.le z.1.property.1)]
      have hb := mul_le_mul_of_nonneg_left z.1.property.2 hs.le
      dsimp [s] at hb ⊢
      linarith
    exact hD (show (s * (z.1 : ℝ), z.2) ∈ D ×ˢ univ from ⟨hεD hsmall, mem_univ _⟩)
  · intro a
    change pushIn (s * (1 : ℝ), f a) ∈ interiorStratum U
    rw [mul_one]
    exact pushIn_interior hs _

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]

variable (U) in
/-- Global relative general position remaining after the fillings lie entirely in the interior. -/
def interiorInitialDiskFamilyTarget : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (N : NeatFrontier U X)
    (G : LoopFamily (frontier X)),
    (∀ i, ∃ F : (G.ambient i).Homotopy (.refl (G.base i).val),
      ∀ z, F z ∈ B ∩ interiorStratum U) →
    ∃ D : DiskFamily B X N, ∀ x,
      transportedLoops G.base (fun i => .fromPath (.mk (G.loop i))) x ⊆
        ⋃ i, boundaryLoops (D.disk i).boundary x

theorem initialDiskFamilyTarget_of_interior (hd : interiorInitialDiskFamilyTarget U) :
    initialDiskFamilyTarget U := by
  intro B X hB N G hG hF
  apply hd B X hB N G
  intro i
  obtain ⟨F, hF⟩ := hF i
  exact exists_interior_nullhomotopy hB (G.ambient i) (hG i) F hF

end Poincare4D.H1.Handle.I5X
