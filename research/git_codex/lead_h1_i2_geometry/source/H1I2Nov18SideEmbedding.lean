import H1I2Nov18SmoothReduce
import FiniteDisjointRegularArcFamily

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport FiniteDisjointRegularArcFamily
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem side_smooth_family {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M]
    (b : C(M,W U)) (hb : IsEmbedding b) (hsm : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ b)
    {B : Set (W U)} (hB : IsOpen B) {ι : Type} [Finite ι] (v : ι × Bool → W U)
    (hv : Injective v) (hj : ∀ i, JoinedIn (B ∩ range b) (v (i,false)) (v (i,true))) :
    ∃ f : ι → ℝ → W U,
      (∀ i, ContMDiff 𝓘(ℝ) nativeModel ∞ (f i) ∧
        f i 0 = v (i,false) ∧ f i 1 = v (i,true) ∧
        (∀ t ∈ Icc (0:ℝ) 1, f i t ∈ B ∩ range b) ∧ InjOn (f i) (Icc (0:ℝ) 1)) ∧
      Pairwise (fun i k => Disjoint (f i '' Icc (0:ℝ) 1) (f k '' Icc (0:ℝ) 1)) := by
  classical
  letI := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let D := b ⁻¹' (B ∩ range b)
  have hD : IsOpen D := by
    have he : D = b ⁻¹' B := by
      ext x
      exact ⟨And.left,fun h => ⟨h,⟨x,rfl⟩⟩⟩
    rw [he]
    exact hB.preimage b.continuous
  let L := hb.homeomorphOfSubsetRange (inter_subset_right : B ∩ range b ⊆ range b)
  let x (i : ι) : D := L.symm ⟨v (i,false),(hj i).source_mem⟩
  let y (i : ι) : D := L.symm ⟨v (i,true),(hj i).target_mem⟩
  have hx (i : ι) : b (x i).val = v (i,false) :=
    congrArg Subtype.val (L.apply_symm_apply _)
  have hy (i : ι) : b (y i).val = v (i,true) :=
    congrArg Subtype.val (L.apply_symm_apply _)
  have join (i : ι) : JoinedIn D (x i).val (y i).val :=
    (joinedIn_iff_joined (x i).property (y i).property).mpr
      ((hj i).joined_subtype.map L.symm.continuous)
  let p : Fin (Fintype.card ι) → M := fun i => (x (e i)).val
  let q : Fin (Fintype.card ι) → M := fun i => (y (e i)).val
  have he (z : Fin (Fintype.card ι) × Bool) : b (endpoint p q z) = v (e z.1,z.2) := by
    obtain ⟨i,k⟩ := z
    cases k
    · exact hx (e i)
    · exact hy (e i)
  have hinj : Injective (endpoint p q) := by
    intro a c h
    have hh := hv ((he a).symm.trans ((congrArg b h).trans (he c)))
    exact Prod.ext (e.injective (congrArg Prod.fst hh)) (congrArg (fun z : ι × Bool => z.2) hh)
  let E : Euclidean4 ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let I4 := (𝓘(ℝ,Euclidean4)).transContinuousLinearEquiv E
  letI : I4.Boundaryless := by
    constructor
    change range ((𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv E) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range,ModelWithCorners.range_eq_univ,
      image_univ,E.surjective.range_eq]
  obtain ⟨g,hg,hdis⟩ := exists_finite_disjoint_regular_arcs I4 p q
    hD hinj (fun i => join (e i))
  let f : ι → ℝ → W U := fun i t => b (g (e.symm i) t)
  refine ⟨f,?_,?_⟩
  · intro i
    obtain ⟨hs,h0,h1,hstay,hin,_⟩ := hg (e.symm i)
    have hsg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ (g (e.symm i)) := by
      simpa only [I4,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right] using hs
    refine ⟨hsm.comp hsg,?_,?_,fun t ht => hstay t ht,
      fun a ha c hc h => hin ha hc (hb.injective h)⟩
    · change b (g (e.symm i) 0) = v (i,false)
      rw [h0]
      exact (hx (e (e.symm i))).trans (congrArg (fun z => v (z,false)) (e.apply_symm_apply i))
    · change b (g (e.symm i) 1) = v (i,true)
      rw [h1]
      exact (hy (e (e.symm i))).trans (congrArg (fun z => v (z,true)) (e.apply_symm_apply i))
  · intro i k hik
    apply Set.disjoint_left.mpr
    rintro z ⟨a,ha,rfl⟩ ⟨c,hc,heq⟩
    exact Set.disjoint_left.mp (hdis _ _ (fun h => hik (e.symm.injective h)))
      ⟨a,ha,rfl⟩ ⟨c,hc,hb.injective heq⟩
end Poincare4D.H1.Handle.H1I2
