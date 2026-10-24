import OriginalDiskNativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence

/-- A chart descends through a genuine quotient when every fiber over its
TARGET is a singleton, even among points outside the chart. This global fiber
condition is essential for openness; injectivity on the chart alone is insufficient. -/
lemma quotient_chart_of_singleton_fibers {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty X]
    (q : Y → Z) (hq : IsQuotientMap q) (χ : OpenPartialHomeomorph X Y)
    (huniq : ∀ y∈χ.target, ∀ a, q a=q y → a=y) :
    ∃ ψ : OpenPartialHomeomorph X Z, ψ.source=χ.source ∧ ∀ x,ψ x=q (χ x) := by
  have hinj : InjOn (q ∘ χ) χ.source := by
    intro x hx y hy h
    apply χ.injOn hx hy
    exact huniq _ (χ.map_source hy) _ h
  let e : PartialEquiv X Z := hinj.toPartialEquiv (q ∘ χ) χ.source
  have hc : ContinuousOn e e.source := hq.continuous.comp_continuousOn χ.continuousOn
  have ho : IsOpenMap (e.source.domRestrict e) := by
    intro s hs
    let V : Set X := Subtype.val '' s
    have hv : IsOpen V := χ.open_source.isOpenMap_subtype_val _ hs
    have hvsub : V ⊆ χ.source := by
      rintro _ ⟨x,_,rfl⟩
      exact x.2
    have hχv : IsOpen (χ '' V) := χ.isOpen_image_of_subset_source hv hvsub
    have hχsub : χ '' V ⊆ χ.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact χ.map_source (hvsub hx)
    have hsat : q ⁻¹' (q '' (χ '' V)) = χ '' V := by
      ext a
      constructor
      · rintro ⟨b,hb,he⟩
        rw [huniq b (hχsub hb) a he.symm]
        exact hb
      · intro ha
        exact ⟨a,ha,rfl⟩
    have hqo : IsOpen (q '' (χ '' V)) := by
      apply hq.isCoinducing.isOpen_preimage.mp
      rwa [hsat]
    change IsOpen ((fun x : χ.source => q (χ x)) '' s)
    convert hqo using 1
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨χ x,⟨x,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨b,⟨a,⟨x,hx,rfl⟩,rfl⟩,hb⟩
      exact ⟨x,hx,hb⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e hc ho χ.open_source,rfl,?_⟩
  intro x
  rfl

/-- The original track chart has no other gluing representatives, because its
clock is strictly positive. In particular it never reaches the doubled seam. -/
lemma original_chart_singleton_gluing_fibers (T : LevelTree) (w : Vertex T 2)
    (χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁))
    (hform : ∀ x∈χ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
      ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁),
        χ x=Sum.inr ⟨(⟨x.1,h0⟩,ActualThirdCoreTrack.radialSource (T.kinkCount 2 w)
          (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2),h1⟩) :
    ∀ y∈χ.target, ∀ a, originalDiskGluing T w a=originalDiskGluing T w y → a=y := by
  intro y hy a he
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  obtain ⟨ht,-,-,-,h0,h1,hχ⟩ := hform x hx
  rw [hχ] at he ⊢
  rcases a with a|a
  · have hz := (diskGluing_cross T w a _ he).1
    exact False.elim ((ne_of_gt ht) hz)
  · exact congrArg Sum.inr (diskGluing_inr_injective T w he)

end Poincare4D.ActualOriginalC3TransverseAssembly
