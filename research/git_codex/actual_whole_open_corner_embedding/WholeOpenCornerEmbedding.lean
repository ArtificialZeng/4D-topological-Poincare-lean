import ActualTwoTubeCornerImmersion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch

namespace Poincare4D.WholeOpenCornerEmbedding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The SAME actual prescribed patch, restricted to its WHOLE original open
square, is a topological embedding. The proof uses the compact interval
`[-2ε,2ε]` to obtain a closed embedding of each globally injective curve, then
the genuine open partial chart homeomorphism on its source, the two surviving
coordinate embeddings, the product/swap embedding, and finally the true partial
inverse `chart.symm` on its target. No derivative injectivity and no closed
sub-square embedding is used as a substitute. -/
theorem prescribed_patch_isEmbedding {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    {ε : ℝ} (hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) :
    Topology.IsEmbedding (fun z : {z : ℝ×ℝ // z∈openSquare ε} => H z.val) := by
  let J : Set ℝ := Ioo (-2*ε) (2*ε)
  let K : Set ℝ := Icc (-2*ε) (2*ε)
  have hJK : J ⊆ K := Ioo_subset_Icc_self
  have hKcompact : IsCompact K := by simpa [K] using isCompact_Icc
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  -- Step 1. A and B are closed embeddings on the compact interval K, and
  -- therefore embeddings on the open interval J.
  have hAK : Topology.IsClosedEmbedding (fun t : K => A t.val) := by
    have hcont : Continuous (fun t : K => A t.val) :=
      hA.continuous.comp continuous_subtype_val
    exact hcont.isClosedEmbedding (fun x y hxy => Subtype.ext (hAinj hxy))
  have hBK : Topology.IsClosedEmbedding (fun t : K => B t.val) := by
    have hcont : Continuous (fun t : K => B t.val) :=
      hB.continuous.comp continuous_subtype_val
    exact hcont.isClosedEmbedding (fun x y hxy => Subtype.ext (hBinj hxy))
  have hAJ : Topology.IsEmbedding (fun t : J => A t.val) := by
    have hincl : Topology.IsEmbedding (Set.inclusion hJK) :=
      Topology.IsEmbedding.inclusion hJK
    have hcomp := hAK.isEmbedding.comp hincl
    simpa [Function.comp_def, Set.inclusion] using hcomp
  have hBJ : Topology.IsEmbedding (fun t : J => B t.val) := by
    have hincl : Topology.IsEmbedding (Set.inclusion hJK) :=
      Topology.IsEmbedding.inclusion hJK
    have hcomp := hBK.isEmbedding.comp hincl
    simpa [Function.comp_def, Set.inclusion] using hcomp
  -- Step 2. Both curves are in the genuine open chart source on J.
  have hsrcA : ∀ t : J, A t.val ∈ C.chart.source :=
    fun t => (hH.curves_source t.val t.property).1
  have hsrcB : ∀ t : J, B t.val ∈ C.chart.source :=
    fun t => (hH.curves_source t.val t.property).2
  have hchartEmb : Topology.IsEmbedding
      (C.chart.source.domRestrict (fun x : X => C.chart x)) :=
    C.chart.isEmbedding_restrict
  have hAcod : Topology.IsEmbedding
      (fun t : J => (⟨A t.val, hsrcA t⟩ : C.chart.source)) :=
    hAJ.codRestrict C.chart.source hsrcA
  have hBcod : Topology.IsEmbedding
      (fun t : J => (⟨B t.val, hsrcB t⟩ : C.chart.source)) :=
    hBJ.codRestrict C.chart.source hsrcB
  have heA : Topology.IsEmbedding (fun t : J => C.chart (A t.val)) := by
    have h := hchartEmb.comp hAcod
    simpa [Function.comp_def, Set.domRestrict] using h
  have heB : Topology.IsEmbedding (fun t : J => C.chart (B t.val)) := by
    have h := hchartEmb.comp hBcod
    simpa [Function.comp_def, Set.domRestrict] using h
  have hzeroA : ∀ t : J, (C.chart (A t.val)).1 = 0 :=
    fun t => (C.first_zero_iff (A t.val) (hsrcA t)).mpr (hAfirst t.val)
  have hzeroB : ∀ t : J, (C.chart (B t.val)).2 = 0 :=
    fun t => (C.second_zero_iff (B t.val) (hsrcB t)).mpr (hBsecond t.val)
  -- Step 3. The coordinate-inclusion maps `y ↦ (0,y)` and `x ↦ (x,0)` have
  -- explicit continuous left inverses, so the surviving coordinates embed.
  let Fst : Set (E2×E2) := {q | q.1 = 0}
  have heA0 : Topology.IsEmbedding
      (fun t : J => (⟨C.chart (A t.val), hzeroA t⟩ : Fst)) :=
    heA.codRestrict Fst hzeroA
  have hprojA : Topology.IsEmbedding (fun q : Fst => q.val.2) := by
    refine Topology.IsEmbedding.of_leftInverse
      (f := fun y : E2 => (⟨((0:E2), y), by rfl⟩ : Fst)) ?_ ?_ ?_
    · intro q
      apply Subtype.ext
      exact Prod.ext q.property.symm rfl
    · exact (continuous_const.prodMk continuous_id).subtype_mk (fun y => rfl)
    · exact continuous_subtype_val.snd
  have halpha : Topology.IsEmbedding (fun t : J => (C.chart (A t.val)).2) := by
    have h := hprojA.comp heA0
    simpa [Function.comp_def] using h
  let Snd : Set (E2×E2) := {q | q.2 = 0}
  have heB0 : Topology.IsEmbedding
      (fun t : J => (⟨C.chart (B t.val), hzeroB t⟩ : Snd)) :=
    heB.codRestrict Snd hzeroB
  have hprojB : Topology.IsEmbedding (fun q : Snd => q.val.1) := by
    refine Topology.IsEmbedding.of_leftInverse
      (f := fun x : E2 => (⟨(x,(0:E2)), by rfl⟩ : Snd)) ?_ ?_ ?_
    · intro q
      apply Subtype.ext
      exact Prod.ext rfl q.property.symm
    · exact (continuous_id.prodMk continuous_const).subtype_mk (fun x => rfl)
    · exact continuous_subtype_val.fst
  have hbeta : Topology.IsEmbedding (fun t : J => (C.chart (B t.val)).1) := by
    have h := hprojB.comp heB0
    simpa [Function.comp_def] using h
  -- Step 4. Product with coordinate swap, then the literal subtype/product
  -- homeomorphism to the whole open square.
  have hmix : Topology.IsEmbedding
      (fun p : J×J => ((C.chart (B p.2)).1, (C.chart (A p.1)).2)) := by
    have hprod := hbeta.prodMap halpha
    have hswap : Topology.IsEmbedding (Prod.swap : J×J → J×J) :=
      (Homeomorph.prodComm J J).isEmbedding
    have h := hprod.comp hswap
    simpa [Function.comp_def, Prod.map, Prod.swap] using h
  have hsub : Topology.IsEmbedding
      (fun z : ↥(J ×ˢ J) =>
        ((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2)) := by
    have h := hmix.comp (Homeomorph.Set.prod J J).isEmbedding
    change Topology.IsEmbedding (fun z : ↥(J ×ˢ J) =>
      ((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2)) at h
    exact h
  -- Step 5. The mixed map lands in the true chart target, and chart.symm is
  -- an embedding there.
  have htarget : ∀ z : ↥(J ×ˢ J),
      ((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2) ∈ C.chart.target := by
    intro z
    have hz : z.val ∈ openSquare ε := by
      simpa [openSquare, J] using z.property
    simpa [mixedCornerCoordinates] using hH.coordinates_target z.val hz
  have hcod : Topology.IsEmbedding
      (fun z : ↥(J ×ˢ J) =>
        (⟨((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2),
          htarget z⟩ : C.chart.target)) :=
    hsub.codRestrict C.chart.target htarget
  have hsymm : Topology.IsEmbedding
      (C.chart.target.domRestrict (fun x : E2×E2 => C.chart.symm x)) :=
    (C.chart.symm).isEmbedding_restrict
  have hcomp := hsymm.comp hcod
  have hHemb : Topology.IsEmbedding
      (fun z : ↥(J ×ˢ J) =>
        C.chart.symm ((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2)) := by
    simpa [Function.comp_def, Set.domRestrict] using hcomp
  -- Step 6. The prescribed formula identifies H with that composition.
  have hformula : (fun z : ↥(J ×ˢ J) =>
        C.chart.symm ((C.chart (B z.val.2)).1, (C.chart (A z.val.1)).2)) =
      (fun z : ↥(J ×ˢ J) => H z.val) := by
    funext z
    exact (hH.formula z.val).symm
  have hHfinal : Topology.IsEmbedding (fun z : ↥(J ×ˢ J) => H z.val) := by
    rw [← hformula]
    exact hHemb
  rw [show openSquare ε = J ×ˢ J from rfl]
  exact hHfinal

end Poincare4D.WholeOpenCornerEmbedding
