import ActualSelfPairsTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionSelfPairs
open ManifoldRelativeImmersion ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The original map is genuinely locally injective at an interior rank-two point.
The inverse function theorem is applied to a continuous linear left inverse of
its derivative in an actual native interior chart. -/
theorem exists_open_injOn_of_native_rank
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (x : ℂ)
    (himm : Injective (mfderiv IPlane JFour d x))
    (hinterior : JFour.IsInteriorPoint (d x)) :
    ∃ V : Set ℂ, IsOpen V ∧ x∈V ∧ InjOn d V := by
  let e := nativeInteriorChart (d x)
  have hx : d x∈e.source := mem_nativeInteriorChart_source (d x) hinterior
  let c : ℂ→CoreReembedding.WhitneyGeneralPosition.Ambient := e ∘ d
  have hc : ContDiffAt ℝ ∞ c x := by
    exact ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).comp x (hd x)).contDiffAt
  have hi : Injective (fderiv ℝ c x) := chart_injective_derivative e d hx himm
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let f : ℂ→ℂ := L ∘ c
  have hf : ContDiffAt ℝ ∞ f x := L.contDiff.contDiffAt.comp x hc
  have hlinear : L.comp (fderiv ℝ c x)=ContinuousLinearMap.id ℝ ℂ := by
    ext v
    exact hL v
  have hf' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ→L[ℝ] ℂ) x := by
    change HasFDerivAt (L ∘ c) (ContinuousLinearMap.id ℝ ℂ) x
    rw [←hlinear]
    exact L.hasFDerivAt.comp x (hc.differentiableAt (by simp)).hasFDerivAt
  let E := hf.toOpenPartialHomeomorph f hf' (by simp)
  refine ⟨E.source,E.open_source,hf.mem_toOpenPartialHomeomorph_source hf' (by simp),?_⟩
  intro y hy z hz hyz
  apply E.injOn hy hz
  change L (e (d y))=L (e (d z))
  rw [hyz]

/-- Compactness supplies one actual distance scale excluding all distinct
near-diagonal equal-image pairs. The empty working set is allowed. -/
theorem uniform_separation
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (hinterior : ∀ x∈S, JFour.IsInteriorPoint (d x)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈S, ∀ y∈S, dist x y<ε → d x=d y → x=y := by
  have hloc : ∀ x : S, ∃ V : Set ℂ, IsOpen V ∧ (x:ℂ)∈V ∧ InjOn d V :=
    fun x => exists_open_injOn_of_native_rank d hd x (himm x x.2) (hinterior x x.2)
  choose V hV hxV hinj using hloc
  have hcover : S⊆⋃ x : S,V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  obtain ⟨ε,hε,hballs⟩ := lebesgue_number_lemma_of_metric hS hV hcover
  refine ⟨ε,hε,?_⟩
  intro x hx y _hy hxy hdy
  obtain ⟨z,hz⟩ := hballs x hx
  exact hinj z (hz (mem_ball_self hε)) (hz (by simpa only [mem_ball,dist_comm] using hxy)) hdy

theorem uniformSeparationTarget_holds : uniformSeparationTarget := by
  intro X _ _ _ _ d hd S hS himm hinterior
  exact uniform_separation d hd S hS himm hinterior

/-- Actual self-pairs form a compact CLOSED set away from a uniform diagonal
neighbourhood; no compactness of the punctured product is assumed. -/
theorem selfPairs_compact
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (himm : ∀ x∈S, Injective (mfderiv IPlane JFour d x))
    (hinterior : ∀ x∈S, JFour.IsInteriorPoint (d x)) :
    IsCompact (selfPairs d S) := by
  obtain ⟨ε,hε,hsep⟩ := uniform_separation d hd S hS himm hinterior
  have heq : selfPairs d S = ((S ×ˢ S) ∩ {p : ℂ × ℂ | ε≤dist p.1 p.2}) ∩
      {p : ℂ × ℂ | d p.1=d p.2} := by
    ext p
    constructor
    · rintro ⟨hx,hy,hne,he⟩
      refine ⟨⟨⟨hx,hy⟩,?_⟩,he⟩
      exact le_of_not_gt (fun h => hne (hsep p.1 hx p.2 hy h he))
    · rintro ⟨⟨⟨hx,hy⟩,hdist⟩,he⟩
      refine ⟨hx,hy,?_,he⟩
      intro h
      change ε≤dist p.1 p.2 at hdist
      rw [h,dist_self] at hdist
      exact (not_le_of_gt hε) hdist
  rw [heq]
  exact ((hS.prod hS).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))).inter_right
    (isClosed_eq (hd.continuous.comp continuous_fst) (hd.continuous.comp continuous_snd))

theorem compactSelfPairsTarget_holds : compactSelfPairsTarget := by
  intro X _ _ _ _ d hd S hS himm hinterior
  exact selfPairs_compact d hd S hS himm hinterior

#print axioms exists_open_injOn_of_native_rank
#print axioms uniformSeparationTarget_holds
#print axioms selfPairs_compact
#print axioms compactSelfPairsTarget_holds
end Poincare4D.ActualImmersionSelfPairs
