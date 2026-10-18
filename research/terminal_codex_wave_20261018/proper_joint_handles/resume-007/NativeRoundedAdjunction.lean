import NativeRoundingData

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {m k : ℕ} {hk : k ≤ m+1} {c a : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {f : X → ℝ}
  (D : MorseChart (m+1) k hk c I f) (q : RoundingData D a)

def roundedFunction : X → ℝ := morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D

def roundingAttaching : AttachingRegion k (m+1-k) → SublevelSpace f (c-q.ε) :=
  morseAttachingEmbedding hk c q.ε q.r D q.ε_pos q.handle_le

/-- The actual quotient homeomorphism, including its inverse and continuity.
It targets the rounded sublevel, not yet the original upper sublevel. -/
def roundingHomeomorph [T2Space X] (hf : Continuous f) :
    Handle.AdjunctionSpace k (m+1-k) (roundingAttaching D q) ≃ₜ
      SublevelSpace (roundedFunction D q) c :=
  morseHandleAdjunctionEquivRoundedSublevel hk c q.ε q.r q.δ q.θ q.R₀ q.R₀ q.R₁ D
    q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.θ_lt q.r_pos q.handle_le q.handle_lt
    q.R₀_nonneg q.R₀_lt q.big q.half_bound q.R₀_R₁ q.R₀_nonneg q.big
    q.outer_bound (q.R₁_R₂.le.trans q.R₂_le) hf

theorem roundingHomeomorph_lower [T2Space X] (hf : Continuous f)
    (x : SublevelSpace f (c-q.ε)) :
    (roundingHomeomorph D q hf (Handle.lower (roundingAttaching D q) x)).val =
      morseCapRoundedLowerRound hk c q.ε q.r q.δ q.θ D x.val :=
  morseHandleAdjunctionEquivRoundedSublevel_lower hk c q.ε q.r q.δ q.θ q.R₀ q.R₀ q.R₁ D
    q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.θ_lt q.r_pos q.handle_le q.handle_lt
    q.R₀_nonneg q.R₀_lt q.big q.half_bound q.R₀_R₁ q.R₀_nonneg q.big
    q.outer_bound (q.R₁_R₂.le.trans q.R₂_le) hf x

theorem roundingHomeomorph_cell [T2Space X] (hf : Continuous f)
    (d : StandardHandle k (m+1-k)) :
    (roundingHomeomorph D q hf (Handle.cell (roundingAttaching D q) d)).val =
      handleRoundEmbedding hk c q.ε q.r q.δ q.θ D d :=
  morseHandleAdjunctionEquivRoundedSublevel_cell hk c q.ε q.r q.δ q.θ q.R₀ q.R₀ q.R₁ D
    q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.θ_lt q.r_pos q.handle_le q.handle_lt
    q.R₀_nonneg q.R₀_lt q.big q.half_bound q.R₀_R₁ q.R₀_nonneg q.big
    q.outer_bound (q.R₁_R₂.le.trans q.R₂_le) hf d

theorem chartBall_subset_target : morseChartBallImage hk c D ⊆ D.χ.target := by
  rintro x ⟨y,hy,rfl⟩
  exact D.χ.map_source (D.closedBall_subset_source y hy.le)

theorem roundingHomeomorph_lower_outside [T2Space X] (hf : Continuous f)
    (x : SublevelSpace f (c-q.ε)) (hx : x.val ∉ D.χ.target) :
    (roundingHomeomorph D q hf (Handle.lower (roundingAttaching D q) x)).val = x.val := by
  rw [roundingHomeomorph_lower]
  have hn : x.val ∉ morseChartBallImage hk c D := fun h => hx (chartBall_subset_target D h)
  simp only [morseCapRoundedLowerRound, dite_eq_right hn]

/-- Any protected set outside the actual chart has exactly its original lower
copy as preimage. This applies separately to bottom, top and the old end boxes. -/
theorem roundingHomeomorph_protected [T2Space X] (hf : Continuous f)
    (S : Set X) (hS : Disjoint D.χ.target S)
    (z : Handle.AdjunctionSpace k (m+1-k) (roundingAttaching D q)) :
    (roundingHomeomorph D q hf z).val ∈ S ↔
      ∃ x : SublevelSpace f (c-q.ε), x.val ∈ S ∧ z = Handle.lower (roundingAttaching D q) x := by
  constructor
  · intro hz
    rcases Handle.cell_lower_cover (roundingAttaching D q) z with ⟨d,rfl⟩ | ⟨x,rfl⟩
    · rw [roundingHomeomorph_cell] at hz
      exact False.elim (Set.disjoint_left.mp hS
        (chartBall_subset_target D (handleRoundEmbedding_mem_ballImage hk c q.ε q.r q.δ q.θ D
          q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.θ_lt q.r_pos q.handle_lt d)) hz)
    · refine ⟨x,?_,rfl⟩
      by_cases hx : x.val ∈ morseChartBallImage hk c D
      · rw [roundingHomeomorph_lower] at hz
        exact False.elim (Set.disjoint_left.mp hS (chartBall_subset_target D
          (morseCapRoundedLowerRound_mem_ballImage hk c q.ε q.r q.δ q.θ q.R₀ D
            q.ε_pos q.δ_pos q.θ_pos q.δ_lt q.R₀_nonneg q.R₀_lt q.big x.property hx)) hz)
      · rw [roundingHomeomorph_lower] at hz
        simpa only [morseCapRoundedLowerRound, dite_eq_right hx] using hz
  · rintro ⟨x,hx,rfl⟩
    rw [roundingHomeomorph_lower_outside D q hf x (fun ht => Set.disjoint_left.mp hS ht hx)]
    exact hx

/-- Exact compact support bound for the rounded-function perturbation. -/
def roundingRegion : Set X := D.χ '' {y : MorseModel (m+1) | morseNorm (m+1) y ≤ q.R₁}

theorem roundingRegion_subset_target : roundingRegion D q ⊆ D.χ.target := by
  rintro x ⟨y,hy,rfl⟩
  exact D.χ.map_source (D.closedBall_subset_source y (hy.trans (q.R₁_R₂.le.trans q.R₂_le)))

theorem isCompact_roundingRegion : IsCompact (roundingRegion D q) := by
  have hc : Continuous (fun y : MorseModel (m+1) => morseNorm (m+1) y) :=
    continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin (m+1) => ℝ))
  have hb : IsCompact {y : MorseModel (m+1) | morseNorm (m+1) y ≤ q.R₁} :=
    (isCompact_closedBall (0 : MorseModel (m+1)) q.R₁).of_isClosed_subset
      (isClosed_le hc continuous_const) (fun y hy => by
        exact Metric.mem_closedBall.mpr (by
          simpa only [dist_zero_right] using (morseNorm_piNorm_le y).trans hy))
  exact hb.image_of_continuousOn (D.χ.continuousOn.mono (fun y hy =>
    D.closedBall_subset_source y (hy.trans (q.R₁_R₂.le.trans q.R₂_le))))

theorem roundedFunction_outside {x : X} (hx : x ∉ roundingRegion D q) :
    roundedFunction D q x = f x + q.ε :=
  morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c q.ε q.r q.δ q.R₀ q.R₁ D hx

theorem contMDiff_roundedFunction [T2Space X] (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (roundedFunction D q) :=
  contMDiff_morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ D hf
    q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth

/-- The actual inverse is the literal lower copy on every protected set. -/
theorem roundingHomeomorph_inverse_protected [T2Space X] (hf : Continuous f)
    (S : Set X) (hS : Disjoint D.χ.target S)
    (z : SublevelSpace (roundedFunction D q) c) (hz : z.val∈S) :
    ∃ hx : f z.val≤c-q.ε,
      (roundingHomeomorph D q hf).symm z = Handle.lower (roundingAttaching D q) ⟨z.val,hx⟩ := by
  have hn : z.val∉D.χ.target := fun h => Set.disjoint_left.mp hS h hz
  have hK : z.val∉roundingRegion D q := fun h => hn (roundingRegion_subset_target D q h)
  have hv := roundedFunction_outside D q hK
  have hz' : roundedFunction D q z.val ≤ c := z.property
  have hx : f z.val≤c-q.ε := by linarith
  refine ⟨hx,?_⟩
  have he : roundingHomeomorph D q hf (Handle.lower (roundingAttaching D q) ⟨z.val,hx⟩) = z :=
    Subtype.ext (roundingHomeomorph_lower_outside D q hf ⟨z.val,hx⟩ hn)
  exact (congrArg (roundingHomeomorph D q hf).symm he).symm.trans
    ((roundingHomeomorph D q hf).symm_apply_apply _)

theorem roundingAttaching_point (d : AttachingRegion k (m+1-k)) :
    (roundingAttaching D q d).val =
      D.χ (modelHandleMap hk q.ε q.r (attachingInclusion k (m+1-k) d)) :=
  morseAttachingEmbedding_eq_handleEmbedding hk c q.ε q.r D q.ε_pos q.handle_le d

theorem roundingAttaching_height (d : AttachingRegion k (m+1-k)) :
    f (roundingAttaching D q d).val = c-q.ε :=
  morseAttachingEmbedding_value hk c q.ε q.r D q.ε_pos q.handle_le d

theorem roundingHandle_full_lower_preimage (d : StandardHandle k (m+1-k)) :
    f (D.χ (modelHandleMap hk q.ε q.r d)) ≤ c-q.ε ↔
      ‖(d.1 : EuclideanSpace ℝ (Fin k))‖=1 :=
  handleEmbedding_mem_lower_iff hk c q.ε q.r D q.ε_pos q.handle_le d

end Poincare4D.NativeCriticalAttachment
