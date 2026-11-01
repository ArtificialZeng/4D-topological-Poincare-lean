import RepairedNativeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ActualOriginalSameCapBoundaryFrame
open ActualImmersionNormalFrame
open ManifoldRelativeImmersion ActualImmersionSelfPairs
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem actual_mixed_sources_fst (f g : ℂ → X) (C : Set ℂ) :
    mixedSources f g C=Prod.fst '' mixedPairs f g C := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,heq⟩
    exact ⟨(x,y),⟨hx,hy,heq.symm⟩,rfl⟩
  · rintro ⟨p,⟨hp1,hp2,heq⟩,rfl⟩
    exact ⟨hp1,p.2,hp2,heq.symm⟩

theorem actual_mixed_sources_eq (f f' g : ℂ → X) (C : Set ℂ)
    (hp : mixedPairs f' g C=mixedPairs f g C) :
    mixedSources f' g C=mixedSources f g C := by
  rw [actual_mixed_sources_fst,actual_mixed_sources_fst,hp]

theorem actual_two_cap_transfer (f f' g : ℂ → X) (C : Set ℂ)
    (hs : ∀ x∈disk,∀ y∈disk,x≠y → (f' x=f' y ↔ f x=f y))
    (hm : ∀ x∈disk,∀ y∈C,(f' x=g y ↔ f x=g y))
    (ho : ∀ x∈disk,∀ x'∈disk,∀ y∈C,x≠x' → f x=f x' → f x=g y → False) :
    ∀ x∈disk,∀ x'∈disk,∀ y∈C,x≠x' → f' x=f' x' → f' x=g y → False := by
  intro x hx x' hx' y hy hne heq hmix
  exact ho x hx x' hx' y hy hne ((hs x hx x' hx' hne).mp heq)
    ((hm x hx y hy).mp hmix)

theorem actual_one_cap_transfer (f f' g : ℂ → X) (C : Set ℂ)
    (hm : ∀ x∈disk,∀ y∈C,(f' x=g y ↔ f x=g y))
    (ho : ∀ x∈disk,∀ y∈C,∀ y'∈C,y≠y' → g y=g y' → f x=g y → False) :
    ∀ x∈disk,∀ y∈C,∀ y'∈C,y≠y' → g y=g y' → f' x=g y → False := by
  intro x hx y hy y' hy' hne heq hmix
  exact ho x hx y hy y' hy' hne heq ((hm x hx y hy).mp hmix)

/-- BOTH original g source labels are used to exclude its physical double image. -/
theorem actual_g_double_images_clear (f g : ℂ → X) (C : Set ℂ)
    (ho : ∀ x∈disk,∀ y∈C,∀ y'∈C,y≠y' → g y=g y' → f x=g y → False) :
    Disjoint (f '' disk) (doublePointImages g C) := by
  rw [Set.disjoint_left]
  intro q hq hdouble
  rcases hq with ⟨x,hx,rfl⟩
  rcases hdouble with ⟨y,⟨p,hp,rfl⟩,heq⟩
  exact ho x hx p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2 heq.symm

/-- Physical image injection needs both distinct-source triple exclusions. -/
theorem actual_mixed_image_injective (f g : ℂ → X) (C : Set ℂ)
    (h2 : ∀ x∈disk,∀ x'∈disk,∀ y∈C,x≠x' → f x=f x' → f x=g y → False)
    (h1 : ∀ x∈disk,∀ y∈C,∀ y'∈C,y≠y' → g y=g y' → f x=g y → False) :
    Injective (fun p : mixedPairs f g C => f p.val.1) := by
  intro p q heq
  have hx : p.val.1=q.val.1 := by
    by_contra hn
    exact h2 p.val.1 p.prop.1 q.val.1 q.prop.1 p.val.2 p.prop.2.1 hn heq p.prop.2.2
  have hy : p.val.2=q.val.2 := by
    by_contra hn
    have he : g p.val.2=g q.val.2 := p.prop.2.2.symm.trans (heq.trans q.prop.2.2)
    exact h1 p.val.1 p.prop.1 p.val.2 p.prop.2.1 q.val.2 q.prop.2.1 hn he p.prop.2.2
  exact Subtype.ext (Prod.ext hx hy)
end Poincare4D.ActualRepairedCapNativeLedger
