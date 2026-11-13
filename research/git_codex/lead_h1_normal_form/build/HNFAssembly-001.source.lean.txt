import HNFImmersion
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem HNFopen_sub_region (p : Placement) (k : ℕ) : modelOpen p k ⊆ modelRegion p k :=
  fun _ hw => ⟨hw.1, hw.2.1.le, hw.2.2.le⟩

/-- Recharting really preserves openness in the ambient manifold, including the model face. -/
theorem HNFopen_image {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j)
    {a b : ℝ} (Q : HNFCoordinates (S i).placement (S i).k a b) :
    IsOpen ((T.tube i ∘ Q.map) '' modelOpen (S i).placement (S i).k) := by
  obtain ⟨V, hV, hQV⟩ := Q.open_image
  have heq : (T.tube i ∘ Q.map) '' modelOpen (S i).placement (S i).k =
      (T.tube i '' modelOpen (S i).placement (S i).k) ∩ (T.inv i) ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hq : Q.map w ∈ V ∩ modelOpen (S i).placement (S i).k :=
        hQV ▸ ⟨w, hw, rfl⟩
      refine ⟨⟨Q.map w, hq.2, rfl⟩, ?_⟩
      change T.inv i (T.tube i (Q.map w)) ∈ V
      rw [T.left_inv i _ (HNFopen_sub_region _ _ hq.2)]
      exact hq.1
    · rintro ⟨⟨v, hv, rfl⟩, hy⟩
      change T.inv i (T.tube i v) ∈ V at hy
      rw [T.left_inv i v (HNFopen_sub_region _ _ hv)] at hy
      have hq : v ∈ Q.map '' modelOpen (S i).placement (S i).k := hQV.symm ▸ ⟨hy, hv⟩
      rcases hq with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [heq]
  exact (T.inv_smooth i).continuousOn.isOpen_inter_preimage (T.isOpen_image i) hV

/-- Exact geometric assembly. The quantitative sign/compression producers remain separate. -/
def HNFmodel {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C)
    (A : ∀ i, HNFSignControl T i)
    (Q : ∀ i, HNFCoordinates (S i).placement (S i).k (A i).a (A i).b)
    (hu : ∀ i, UniqueMDiffOn 𝓘(ℝ, MS (S i).k) (modelRegion (S i).placement (S i).k)) :
    HandleModelR21 X N S O := by
  let f := fun i => T.tube i ∘ (Q i).map
  let g := fun i => (Q i).inv ∘ T.inv i
  have hmap : ∀ i, MapsTo (Q i).map (modelRegion (S i).placement (S i).k)
      (modelRegion (S i).placement (S i).k) :=
    fun i w hw => HNFopen_sub_region _ _ ((Q i).to_open hw)
  have hf : ∀ i, ContMDiffOn 𝓘(ℝ, MS (S i).k) nativeModel ∞ (f i)
      (modelRegion (S i).placement (S i).k) :=
    fun i => (T.smooth i).comp (Q i).smooth (hmap i)
  have hleft : ∀ i, ∀ w ∈ modelRegion (S i).placement (S i).k, g i (f i w) = w := by
    intro i w hw
    change (Q i).inv (T.inv i (T.tube i ((Q i).map w))) = w
    rw [T.left_inv i _ (hmap i hw)]
    exact (Q i).left_inv w hw
  have hg : ∀ i, ContMDiffOn nativeModel 𝓘(ℝ, MS (S i).k) ∞ (g i)
      (f i '' modelRegion (S i).placement (S i).k) := by
    intro i
    apply (Q i).inv_smooth.comp
    · apply (T.inv_smooth i).mono
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(Q i).map w, (Q i).to_open hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      change T.inv i (T.tube i ((Q i).map w)) ∈ (Q i).map '' modelRegion (S i).placement (S i).k
      rw [T.left_inv i _ (hmap i hw)]
      exact ⟨w, hw, rfl⟩
  have himage : ∀ i, f i '' modelRegion (S i).placement (S i).k ⊆
      T.tube i '' modelRegion (S i).placement (S i).k := by
    rintro i _ ⟨w, hw, rfl⟩
    exact ⟨(Q i).map w, hmap i hw, rfl⟩
  refine {
    chart := f
    smooth := hf
    inv := g
    left_inv := hleft
    injOn := fun i x hx y hy h => (hleft i x hx).symm.trans
      ((congrArg (g i) h).trans (hleft i y hy))
    immersion := fun i w hw => HNFimmersion (hf i) (hg i) (hleft i) (hu i) w hw
    isOpen_image := fun i => HNFopen_image T i (Q i)
    inv_smooth := fun i => (hg i).mono (image_mono (HNFopen_sub_region _ _))
    core := ?_
    face := ?_
    off_face := ?_
    disjoint := ?_
    in_support := ?_
    normal := ?_ }
  · intro i x hx
    change T.tube i ((Q i).map (x, 0)) = (S i).core x
    rw [(Q i).core x hx]
    exact T.core i x hx
  · rintro i s hs _ ⟨w, ⟨hw, hface⟩, rfl⟩
    exact T.face i s hs ⟨(Q i).map w, ⟨hmap i hw, ((Q i).face w hw).2 hface⟩, rfl⟩
  · rintro i _ ⟨w, ⟨hw, hoff⟩, rfl⟩
    exact T.off_face i ⟨(Q i).map w, ⟨hmap i hw, fun h => hoff (((Q i).face w hw).1 h)⟩, rfl⟩
  · intro i i' hii'
    exact (T.disjoint hii').mono (himage i) (himage i')
  · intro i
    exact (himage i).trans ((T.in_G i).trans C.sub)
  · intro i w hw
    simp only [N.eq, Set.mem_setOf_eq]
    exact ((A i).sign _ (hmap i hw) ((Q i).small_fst w hw)
      ((Q i).small_snd w hw)).trans ((Q i).sign w hw)

theorem handleNormalFormTarget_of_HNF (hA : hnf_signControlTarget U)
    (hQ : hnf_coordinatesTarget) (hD : hnf_domainTarget) : handleNormalFormTarget U := by
  intro X N j S _ O C T
  let A := fun i => Classical.choice (hA X N j S O C T i)
  let Q := fun i => Classical.choice
    (hQ (S i).placement (S i).k (S i).one_le (S i).le_two
      (A i).a (A i).b (A i).a_pos (A i).a_lt_one (A i).b_pos)
  exact ⟨HNFmodel T A Q (fun i => hD _ _ (S i).one_le (S i).le_two)⟩

end Poincare4D.H1.Handle
