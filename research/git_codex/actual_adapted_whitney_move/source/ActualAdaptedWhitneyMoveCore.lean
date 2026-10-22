import NativeAdaptedTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualAdaptedWhitneyMove
open ReferenceWhitneyIsotopy ManifoldRelativeImmersion

/-- Actual native supported ambient motion of the FIRST original sheet,
compared with the ORIGINAL second sheet, removes exactly the two chart points. -/
theorem actualAdaptedWhitneyMoveTarget_holds : actualAdaptedWhitneyMoveTarget := by
  intro X _ _ _ _ Sheet0 Sheet1 η hη c hc hci hdom hSheet0 hSheet1
  obtain ⟨C,hC,hCU,hCW,D,hD,hDi,havoidD,hmap,hmapi,
    Φ,hΦ,hΦi,hfix,hzero,hone,hU,hUi,hformula⟩ := native_transport η hη c hc hci hdom
  have hWU : c '' whitneyDom 4 η ⊆ c.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_source (hdom hy)
  have hpoints := standard_points_in_domain hη
  have hminus : whitneyPt 4 (-1) ∈ c.source := hdom hpoints.1
  have hplus : whitneyPt 4 1 ∈ c.source := hdom hpoints.2
  have hdistinct : c (whitneyPt 4 (-1)) ≠ c (whitneyPt 4 1) :=
    fun he => standard_points_distinct (c.injOn hminus hplus he)
  have hlocalImage : (Sheet0 ∩ Sheet1) ∩ c.target = c '' (whitneyA 4 2 ∩ whitneyB 4 2) := by
    ext x
    constructor
    · rintro ⟨⟨hx0,hx1⟩,hxU⟩
      have hys := c.map_target hxU
      refine ⟨c.symm x,⟨?_,?_⟩,c.right_inv hxU⟩
      · apply (hSheet0 _ hys).mp
        rwa [c.right_inv hxU]
      · apply (hSheet1 _ hys).mp
        rwa [c.right_inv hxU]
    · rintro ⟨y,hy,rfl⟩
      have hys := hdom (CoreReembedding.WhitneyIsotopyDiffeomorph.intersection_in_domain hη hy.1 hy.2)
      exact ⟨⟨(hSheet0 y hys).mpr hy.1,(hSheet1 y hys).mpr hy.2⟩,c.map_source hys⟩
  have hlocal : (Sheet0 ∩ Sheet1) ∩ c.target =
      {c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} := by
    rw [hlocalImage,standard_intersection,image_insert_eq,image_singleton]
  have havoid : Disjoint ((Φ 1 '' Sheet0) ∩ c.target) (Sheet1 ∩ c.target) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨y,hy0,rfl⟩,hxU⟩ ⟨hx1,_hxU⟩
    have hminv : MapsTo (Φ 1).symm c.target c.target := image_subset_iff.mp (hUi 1).subset
    have hyU : y ∈ c.target := by simpa using hminv hxU
    have hys := c.map_target hyU
    apply havoidD (c.symm y) ((hSheet0 _ hys).mp (by rwa [c.right_inv hyU]))
    apply (hSheet1 _ (hmap 1 hys)).mp
    rw [← (hformula 1 (c.symm y) hys).1,c.right_inv hyU]
    exact hx1
  have hpointC (p : X)
      (hp : p ∈ ({c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} : Set X)) : p ∈ C := by
    have hpI : p ∈ (Sheet0 ∩ Sheet1) ∩ c.target := by rwa [hlocal]
    by_contra hn
    exact disjoint_left.mp havoid
      ⟨⟨p,hpI.1.1,(hfix 1 p hn).1⟩,hpI.2⟩ ⟨hpI.1.2,hpI.2⟩
  have hglobal : (Φ 1 '' Sheet0) ∩ Sheet1 = (Sheet0 ∩ Sheet1) \
      {c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} := by
    ext x
    by_cases hxU : x ∈ c.target
    · constructor
      · intro hx
        exact False.elim (disjoint_left.mp havoid ⟨hx.1,hxU⟩ ⟨hx.2,hxU⟩)
      · intro hx
        have hp : x ∈ ({c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} : Set X) := by
          rw [← hlocal]
          exact ⟨hx.1,hxU⟩
        exact False.elim (hx.2 hp)
    · have hxC : x ∉ C := fun hx => hxU (hCU hx)
      have hmem : x ∈ Φ 1 '' Sheet0 ↔ x ∈ Sheet0 := by
        constructor
        · rintro ⟨y,hy,he⟩
          have hyx : y = x := (Φ 1).injective (he.trans (hfix 1 x hxC).1.symm)
          exact hyx ▸ hy
        · intro hx
          exact ⟨x,hx,(hfix 1 x hxC).1⟩
      have hnP : x ∉ ({c (whitneyPt 4 (-1)),c (whitneyPt 4 1)} : Set X) := by
        intro hp
        have hpI : x ∈ (Sheet0 ∩ Sheet1) ∩ c.target := by rwa [hlocal]
        exact hxU hpI.2
      exact ⟨fun hx => ⟨⟨hmem.mp hx.1,hx.2⟩,hnP⟩,
        fun hx => ⟨hmem.mpr hx.1.1,hx.1.2⟩⟩
  exact ⟨C,hC,hCW,hWU,hdistinct,hpointC _ (mem_insert _ _),
    hpointC _ (mem_insert_of_mem _ (mem_singleton _)),D,hD,hDi,havoidD,hmap,hmapi,
    Φ,hΦ,hΦi,hfix,hzero,hone,hU,hUi,hformula,hlocal,havoid,hglobal⟩

end Poincare4D.ActualAdaptedWhitneyMove
