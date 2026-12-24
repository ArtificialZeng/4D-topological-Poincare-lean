import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ThreeSideDoubling
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaPlane
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateSupportedFamily

noncomputable section

/-! The actual original index-three embedding space, nonvacuous inclusion,
one-dimensional open compression, and native four-dimensional coordinates. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyRelativeHandle EdwardsKirbyPeriodization
open scoped ContinuousMap

abbrev K3 := SideTriple × Metric.closedBall (0 : ℝ) 4
abbrev M3 := SideTriple × ℝ

instance : CompactSpace (Metric.closedBall (0 : ℝ) 4) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℝ) 4)

/-- Original inclusion on the entire compact source. -/
def inclusion3 : C(K3, M3) :=
  ⟨fun p => (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

/-- Proper attaching-boundary preimage condition plus pointwise identity on
all six complete attaching faces. The interior coordinates may mix. -/
abbrev Emb3 := {e : C(K3, M3) // Injective e ∧
  (∀ p, attachingBoundary (e p).1 ↔ attachingBoundary p.1) ∧
  (∀ p, attachingBoundary p.1 → e p = inclusion3 p)}

def inclusionEmbedding3 : Emb3 := ⟨inclusion3, by
  refine ⟨?_, fun _ => Iff.rfl, fun _ _ => rfl⟩
  intro p q h
  apply Prod.ext
  · exact congrArg (fun y : M3 => y.1) h
  · exact Subtype.ext (congrArg (fun y : M3 => y.2) h)⟩

theorem emb3_nonempty : Nonempty Emb3 := ⟨inclusionEmbedding3⟩

def sourceBoundary3 : Set K3 := {p | attachingBoundary p.1 ∨ |p.2.val| = 4}

theorem sourceBoundary3_coordinates (p : K3) : p ∈ sourceBoundary3 ↔
    |(p.1.1.1 : ℝ)| = 1 ∨ |(p.1.1.2 : ℝ)| = 1 ∨ |(p.1.2 : ℝ)| = 1 ∨ |p.2.val| = 4 := by
  simp only [sourceBoundary3, mem_ofPred_eq, attachingBoundary, or_assoc]

/-- A genuine increasing coordinate compression, with an unchanged central
interval. In particular the complete cylinder [-4,5] maps inside (-4,4). -/
def compression (r : ℝ) : ℝ := r / 3 + (2 / 3 : ℝ) * max (-3) (min 3 r)

theorem continuous_compression : Continuous compression := by
  unfold compression
  fun_prop

theorem strictMono_compression : StrictMono compression := by
  intro a b hab
  have hm : max (-3 : ℝ) (min 3 a) ≤ max (-3 : ℝ) (min 3 b) := by
    gcongr
  unfold compression
  linarith

theorem compression_central (r : ℝ) (hr : |r| ≤ 3) : compression r = r := by
  have h := abs_le.mp hr
  rw [compression, min_eq_right h.2, max_eq_right h.1]
  ring

def alphaOne : C(AlphaInterval, ℝ) :=
  ⟨fun p => compression p.val, continuous_compression.comp continuous_subtype_val⟩

theorem injective_alphaOne : Injective alphaOne := by
  intro p q h
  exact Subtype.ext (strictMono_compression.injective h)

theorem alphaOne_bounds (p : AlphaInterval) : |alphaOne p| < 4 := by
  have hlo : (-6 : ℝ) < p.val := p.property.1
  have hhi : p.val < (6 : ℝ) := p.property.2
  have hc₀ : (-3 : ℝ) ≤ max (-3) (min 3 p.val) := le_max_left _ _
  have hc₁ : max (-3 : ℝ) (min 3 p.val) ≤ 3 :=
    max_le (by norm_num) (min_le_left _ _)
  change |compression p.val| < 4
  rw [abs_lt]
  unfold compression
  constructor <;> linarith

theorem alphaOne_mem_cube (p : AlphaInterval) : alphaOne p ∈ Metric.closedBall (0 : ℝ) 4 := by
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (alphaOne_bounds p).le

theorem isOpenEmbedding_alphaOne : IsOpenEmbedding alphaOne := by
  let : ChartedSpace ℝ AlphaInterval := inferInstanceAs (ChartedSpace ℝ alphaInterval)
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨alphaOne.continuous, injective_alphaOne,
      DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
        (E := ℝ) alphaOne.continuous injective_alphaOne⟩

private theorem central_mem (x : Metric.closedBall (0 : ℝ) 3) : x.val ∈ alphaInterval := by
  have hx : |x.val| ≤ 3 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using x.property
  have h := abs_le.mp hx
  change -6 < x.val ∧ x.val < 6
  constructor <;> linarith

def alphaOneCentralInput : C(Metric.closedBall (0 : ℝ) 3, AlphaInterval) :=
  ⟨fun x => ⟨x.val, central_mem x⟩, continuous_subtype_val.subtype_mk central_mem⟩

theorem alphaOne_central (x : Metric.closedBall (0 : ℝ) 3) :
    alphaOne (alphaOneCentralInput x) = x.val := by
  change compression x.val = x.val
  apply compression_central
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using x.property

def indexThreeAlpha : C(SideTriple × AlphaInterval, M3) :=
  ⟨fun p => (p.1, alphaOne p.2), continuous_fst.prodMk (alphaOne.continuous.comp continuous_snd)⟩
theorem injective_indexThreeAlpha : Injective indexThreeAlpha :=
  (injective_id : Injective (id : SideTriple → SideTriple)).prodMap injective_alphaOne

theorem isOpenEmbedding_indexThreeAlpha : IsOpenEmbedding indexThreeAlpha :=
  Topology.IsOpenEmbedding.prodMap Topology.IsOpenEmbedding.id isOpenEmbedding_alphaOne

/-- The actual linear sup isometry, in exactly four real dimensions. -/
def indexThreeCoordinates : (((ℝ × ℝ) × ℝ) × ℝ) ≃ₗᵢ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.1.1, p.1.1.2, p.1.2, p.2]
  invFun x := (((x 0, x 1), x 2), x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  norm_map' p := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i => by
        fin_cases i
        · exact ((norm_fst_le p.1.1).trans (norm_fst_le p.1)).trans (norm_fst_le p)
        · exact ((norm_snd_le p.1.1).trans (norm_fst_le p.1)).trans (norm_fst_le p)
        · exact (norm_snd_le p.1).trans (norm_fst_le p)
        · exact norm_snd_le p
    · rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
      exact max_le (max_le
        (max_le (norm_le_pi_norm ![p.1.1.1, p.1.1.2, p.1.2, p.2] 0)
          (norm_le_pi_norm ![p.1.1.1, p.1.1.2, p.1.2, p.2] 1))
        (norm_le_pi_norm ![p.1.1.1, p.1.1.2, p.1.2, p.2] 2))
        (norm_le_pi_norm ![p.1.1.1, p.1.1.2, p.1.2, p.2] 3)

def coordinateImage3 (p : M3) : Fin 4 → ℝ :=
  indexThreeCoordinates ((((p.1.1.1 : ℝ), (p.1.1.2 : ℝ)), (p.1.2 : ℝ)), p.2)

def indexThreeBlockHomeomorph : M3 ≃ₜ MultiCoordinateBlock.IndexThreeBlock where
  toFun p := ⟨coordinateImage3 p, (MultiCoordinateBlock.indexThree_coordinates _).mpr
    ⟨abs_le.mpr p.1.1.1.property, abs_le.mpr p.1.1.2.property, abs_le.mpr p.1.2.property⟩⟩
  invFun x := (((⟨x.val 0, abs_le.mp ((MultiCoordinateBlock.indexThree_coordinates _).mp x.property).1⟩,
    ⟨x.val 1, abs_le.mp ((MultiCoordinateBlock.indexThree_coordinates _).mp x.property).2.1⟩),
    ⟨x.val 2, abs_le.mp ((MultiCoordinateBlock.indexThree_coordinates _).mp x.property).2.2⟩), x.val 3)
  left_inv _ := rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact indexThreeCoordinates.continuous.comp (by fun_prop)
  continuous_invFun := by
    exact (((((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
      (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)).prodMk
      (((continuous_apply 2).comp continuous_subtype_val).subtype_mk _)).prodMk
      ((continuous_apply 3).comp continuous_subtype_val)

theorem isometry_indexThreeBlockHomeomorph : Isometry indexThreeBlockHomeomorph := by
  apply Isometry.of_dist_eq
  intro p q
  exact indexThreeCoordinates.isometry.dist_eq _ _

theorem indexThreeBlockHomeomorph_apply (p : M3) :
    (indexThreeBlockHomeomorph p).val = ![(p.1.1.1 : ℝ), (p.1.1.2 : ℝ), (p.1.2 : ℝ), p.2] := rfl

theorem indexThreeBlockHomeomorph_boundary (p : M3) :
    attachingBoundary p.1 ↔ indexThreeBlockHomeomorph p ∈
      MultiCoordinateBlock.boundary MultiCoordinateBlock.indexThree := by
  change ((|(p.1.1.1 : ℝ)| = 1 ∨ |(p.1.1.2 : ℝ)| = 1) ∨ |(p.1.2 : ℝ)| = 1) ↔
    ∃ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      |(![(p.1.1.1 : ℝ), (p.1.1.2 : ℝ), (p.1.2 : ℝ), p.2]) i| = 1
  simp [or_assoc]

private def originalError : C(Emb3 × K3, ℝ) :=
  ⟨fun p => (p.1.val p.2).2 - p.2.2.val, by
    have he : Continuous (fun p : Emb3 × K3 => p.1.val p.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_snd.comp he).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

def spatialNeighborhood3 : TopologicalSpace.Opens Emb3 :=
  ⟨{e | MapsTo (originalError.curry e) univ (Metric.ball 0 (1 / 4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).preimage
      originalError.curry.continuous⟩

theorem inclusion_mem_spatialNeighborhood3 : inclusionEmbedding3 ∈ spatialNeighborhood3 := by
  intro p _
  change p.2.val - p.2.val ∈ Metric.ball (0 : ℝ) (1 / 4)
  simp

theorem spatialNeighborhood3_error (e : spatialNeighborhood3) (p : K3) :
    |(e.val.val p).2 - p.2.val| < 1 / 4 := by
  have h := e.property (mem_univ p)
  change (e.val.val p).2 - p.2.val ∈ Metric.ball (0 : ℝ) (1 / 4) at h
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using h

end EdwardsKirbyIndexThree
