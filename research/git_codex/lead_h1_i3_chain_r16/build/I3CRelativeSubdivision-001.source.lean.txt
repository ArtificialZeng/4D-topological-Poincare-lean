import I3CTransitionWords
import DifferentialGeometry.Topology.VanKampen.CoveredPath

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open DifferentialGeometry.Topology.VanKampen

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem finite_open_path_read {Z : Type*} [TopologicalSpace Z] {ι : Type*}
    {V : ι → Set Z} (hV : ∀ i, IsOpen (V i)) (hCover : ⋃ i, V i = univ)
    {a b : Z} (p : _root_.Path a b) :
    ∃ n : ℕ, 0 < n ∧ ∀ i : Fin n, ∃ j, range (standardSubpath p i) ⊆ V j := by
  let G (i : ι) := p ⁻¹' V i
  have hOpen (i : ι) : IsOpen (G i) := (hV i).preimage p.continuous
  have hc : (univ : Set I) ⊆ ⋃ i, G i := by
    intro t _
    have ht : p t ∈ ⋃ i, V i := hCover.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hδG⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hMesh : 1 / (n:ℝ) < δ := by simpa [n] using hm
  refine ⟨n, hn, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hδG (standardTime n i.castSucc) (mem_univ _)
  refine ⟨j, ?_⟩
  rw [standardSubpath, _root_.Path.range_subpath_of_le _ _ _
    (standardTime_castSucc_le_succ hn i)]
  rintro _ ⟨t, ht, rfl⟩
  apply hj
  rw [mem_ball]
  simpa [dist_comm] using (Path.dist_standardTime_le hn i t ht).trans_lt hMesh

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {s : Side}
  {n : ℕ} {A : Fin n → MarkedPath X}

private theorem word_of_anchored_cast {x y x' y' : X} (k : ∀ z, SideAnchor s z)
    (hx : x' = x) (hy : y' = y) (p : _root_.Path x y)
    (h : RelativeWord A s (anchoredPath (k x') (k y') (p.cast hx hy))) :
    RelativeWord A s (anchoredPath (k x) (k y) p) := by
  subst x'
  subst y'
  simpa only [Path.cast_rfl_rfl] using h

theorem word_of_open_segments {ι : Type*} {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) (hCover : ⋃ i, V i = univ)
    (k : ∀ x, SideAnchor s x)
    (hSeg : ∀ i {x y : X} (γ : _root_.Path x y), range γ ⊆ V i →
      RelativeWord A s (anchoredPath (k x) (k y) γ))
    {x y : X} (p : _root_.Path x y) :
    RelativeWord A s (anchoredPath (k x) (k y) p) := by
  obtain ⟨m,hm,hMesh⟩ := finite_open_path_read hV hCover p
  have hPrefix (i : Fin (m+1)) : RelativeWord A s
      (anchoredPath (k (p 0)) (k (p (standardTime m i))) (p.subpath 0 (standardTime m i))) := by
    induction i using Fin.induction with
    | zero =>
      rw [standardTime_zero,_root_.Path.subpath_self]
      exact anchoredWord_refl (k (p 0))
    | succ i ih =>
      obtain ⟨j,hj⟩ := hMesh i
      have hpart := hSeg j _ hj
      exact .hom (anchoredWord_concat ih hpart)
        (anchoredPath_hom _ _ (Path.Homotopic.subpath_trans_subpath p 0
          (standardTime m i.castSucc) (standardTime m i.succ)))
  have h := hPrefix (Fin.last m)
  rw [standardTime_last hm,_root_.Path.subpath_zero_one] at h
  exact word_of_anchored_cast k p.source p.target p h

end Poincare4D.H1.Handle.I3C
