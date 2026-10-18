import NativeClusterGeometry
import FiniteDisjointAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseHandleAttachment

/-- The whole refined chart ball, not just the function's perturbation support,
is contained in the original separated closed handle. -/
theorem refinedClosedBall_inside_handle
    {m k : ℕ} {hk : k≤m+1} {c : ℝ} {H X : Type}
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {g : X→ℝ}
    (D : MorseChart (m+1) k hk c I g) :
    (roundingChart D).χ '' {y | morseNorm (m+1) y≤(roundingChart D).R} ⊆
      range (closedHandle D) := by
  rintro x ⟨y,hy,rfl⟩
  have hp := lt_min D.radius_pos D.smoothRadius_pos
  have hε : 0<handleHeight D := by unfold handleHeight; positivity
  have hr : 0<handleRadius D := by unfold handleRadius; positivity
  have hbound : morseNorm (m+1) y ≤ min D.R D.smoothRadius / 8 := hy
  have hsq : (morseNorm (m+1) y)^2 ≤ (min D.R D.smoothRadius / 8)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hbound
  have hsplit := morseNorm_sq_eq_negPart_add_posPart hk y
  have hm : y∈modelHandle hk (handleHeight D) (handleRadius D) := by
    constructor
    · dsimp [handleRadius]
      nlinarith [sq_nonneg ‖negPart hk y‖,sq_nonneg (min D.R D.smoothRadius)]
    · dsimp [handleHeight]
      nlinarith [sq_nonneg ‖posPart hk y‖,sq_nonneg (min D.R D.smoothRadius)]
  rw [←modelHandleMap_range hk (handleHeight D) (handleRadius D) hε hr] at hm
  obtain ⟨d,hd⟩ := hm
  exact ⟨d,congrArg D.χ hd⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
namespace ClusterScales
variable (T : ClusterScales U F c)

abbrev index (_T : ClusterScales U F c) := LevelCluster U g u v c
abbrev chart (i : T.index) := roundingChart (clusterChart U F c i)
abbrev lowerSpace := SublevelSpace g (c-T.b/4)
abbrev cellSpace (i : T.index) := Handle.StandardHandle (F.interior.k i.val) (5-F.interior.k i.val)
abbrev faceSpace (i : T.index) := Handle.AttachingRegion (F.interior.k i.val) (5-F.interior.k i.val)
def closedSupport (i : T.index) : Set (CappedCylinder (U:Set P)) :=
  (T.chart i).χ '' {y | morseNorm 5 y≤(T.chart i).R}

theorem support_in_original (i : T.index) :
    T.closedSupport i⊆range (closedHandle (F.interior.D i.val)) :=
  refinedClosedBall_inside_handle (clusterChart U F c i)

theorem supports_disjoint : Pairwise fun i j=>Disjoint (T.closedSupport i) (T.closedSupport j) := by
  intro i j h
  exact (F.interior.separated (fun he=>h (Subtype.ext he))).mono
    (T.support_in_original i) (T.support_in_original j)

theorem support_in_target (i : T.index) : T.closedSupport i⊆(T.chart i).χ.target := by
  rintro x ⟨y,hy,rfl⟩
  exact (T.chart i).χ.map_source ((T.chart i).closedBall_subset_source y hy)

theorem support_protected (i : T.index) : Disjoint (T.closedSupport i) (protectedEnds U F) :=
  (clusterChart_protected U F c i).mono_left (T.support_in_target i)

theorem ball_in_support (i : T.index) :
    morseChartBallImage (F.interior.hk i.val) c (T.chart i)⊆T.closedSupport i := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,(show morseNorm 5 y<(T.chart i).R from hy).le,rfl⟩

theorem rounding_in_support (i : T.index) : roundingRegion (T.chart i) (T.q i)⊆T.closedSupport i := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,hy.trans ((T.q i).R₁_R₂.le.trans (T.q i).R₂_le),rfl⟩

theorem compact_support (i : T.index) : IsCompact (T.closedSupport i) := by
  have hc : Continuous (fun y : MorseModel 5 => morseNorm 5 y) :=
    continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin 5 => ℝ))
  have hb : IsCompact {y : MorseModel 5 | morseNorm 5 y≤(T.chart i).R} :=
    (isCompact_closedBall (0 : MorseModel 5) (T.chart i).R).of_isClosed_subset
      (isClosed_le hc continuous_const) (fun y hy=>Metric.mem_closedBall.mpr (by
        simpa only [dist_zero_right] using (morseNorm_piNorm_le y).trans hy))
  exact hb.image_of_continuousOn ((T.chart i).χ.continuousOn.mono
    (fun y hy=>(T.chart i).closedBall_subset_source y hy))

def lowerEquiv (i : T.index) : SublevelSpace g (c-(T.q i).ε) ≃ₜ T.lowerSpace :=
  Homeomorph.setCongr (by rw [(T.scales i).1])

def attaching (i : T.index) : T.faceSpace i → T.lowerSpace :=
  T.lowerEquiv i ∘ roundingAttaching (T.chart i) (T.q i)

def inclusion (i : T.index) : T.faceSpace i → T.cellSpace i :=
  Handle.attachingInclusion _ _

variable [T2Space P] (hg : Continuous g)

def oneHomeomorph (i : T.index) : AdjunctionSpace (T.inclusion i) (T.attaching i) ≃ₜ
    SublevelSpace (roundedFunction (T.chart i) (T.q i)) c :=
  (adjunctionHomeoOfLowerEquiv (T.inclusion i) (roundingAttaching (T.chart i) (T.q i))
    (T.lowerEquiv i)).trans (roundingHomeomorph (T.chart i) (T.q i) hg)

theorem one_lower (i : T.index) (x : T.lowerSpace) :
    (T.oneHomeomorph hg i (adjunctionLower (T.attaching i) x)).val =
      morseCapRoundedLowerRound (F.interior.hk i.val) c (T.q i).ε (T.q i).r (T.q i).δ (T.q i).θ
        (T.chart i) x.val := by
  exact roundingHomeomorph_lower (T.chart i) (T.q i) hg ((T.lowerEquiv i).symm x)

theorem one_cell (i : T.index) (d : T.cellSpace i) :
    (T.oneHomeomorph hg i (adjunctionCell (T.inclusion i) (T.attaching i) d)).val =
      handleRoundEmbedding (F.interior.hk i.val) c (T.q i).ε (T.q i).r (T.q i).δ (T.q i).θ
        (T.chart i) d := by
  exact roundingHomeomorph_cell (T.chart i) (T.q i) hg d

theorem one_lower_outside (i : T.index) (x : T.lowerSpace) (hx : x.val∉T.closedSupport i) :
    (T.oneHomeomorph hg i (adjunctionLower (T.attaching i) x)).val=x.val := by
  rw [T.one_lower hg]
  exact morseCapRoundedLowerRound_eq_self_of_not_mem_CB _ _ _ _ _ _ _ hx

theorem one_lower_stays (i : T.index) (x : T.lowerSpace) (hx : x.val∈T.closedSupport i) :
    (T.oneHomeomorph hg i (adjunctionLower (T.attaching i) x)).val∈T.closedSupport i := by
  rw [T.one_lower hg]
  by_cases hb : x.val∈morseChartBallImage (F.interior.hk i.val) c (T.chart i)
  · apply T.ball_in_support i
    exact morseCapRoundedLowerRound_mem_ballImage _ c (T.q i).ε (T.q i).r (T.q i).δ (T.q i).θ
      (T.q i).R₀ (T.chart i) (T.q i).ε_pos (T.q i).δ_pos (T.q i).θ_pos (T.q i).δ_lt
      (T.q i).R₀_nonneg (T.q i).R₀_lt (T.q i).big ((T.lowerEquiv i).symm x).property hb
  · simpa only [morseCapRoundedLowerRound,dite_eq_right hb] using hx

theorem one_cell_stays (i : T.index) (d : T.cellSpace i) :
    (T.oneHomeomorph hg i (adjunctionCell (T.inclusion i) (T.attaching i) d)).val∈T.closedSupport i := by
  rw [T.one_cell hg]
  exact T.ball_in_support i (handleRoundEmbedding_mem_ballImage _ c (T.q i).ε (T.q i).r
    (T.q i).δ (T.q i).θ (T.chart i) (T.q i).ε_pos (T.q i).δ_pos (T.q i).θ_pos
    (T.q i).δ_lt (T.q i).θ_lt (T.q i).r_pos (T.q i).handle_lt d)

omit [T2Space P] in
theorem rounded_local (i : T.index) {x : CappedCylinder (U:Set P)} (hx : x∈T.closedSupport i) :
    T.rounded x=roundedFunction (T.chart i) (T.q i) x := by
  let := clusterFintype U F c
  exact aggregateRounded_local _ T.q (T.b/4) ((T.scales i).1)
    (fun j hji hj=>disjoint_left.mp (T.supports_disjoint hji) (T.rounding_in_support j hj) hx)

omit [T2Space P] in
theorem rounded_off_supports {x : CappedCylinder (U:Set P)} (hx : ∀i,x∉T.closedSupport i) :
    T.rounded x=g x+T.b/4 := by
  apply T.rounded_outside
  rintro ⟨_,⟨i,rfl⟩,hi⟩
  exact hx i (T.rounding_in_support i hi)

end ClusterScales
end Poincare4D.NativeFiniteCluster
