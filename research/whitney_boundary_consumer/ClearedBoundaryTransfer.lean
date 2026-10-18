import ActualHalfDiskBoundaryData
import FiniteFamilyDiskClearing

/-! Transfer the original stationary boundary chart through the exact full-fibre
and source-germ agreement returned by finite disk clearing. The chart is
actually restricted on an open neighborhood of its whole boundary arc. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryConsumer
open Set Filter Metric Topology Function
open WhitneyBoundaryRealization CleanArcRealization
open CoreReembedding CoreReembedding.ActualArcDiskClearing
open CoreReembedding.FiniteFamilyDiskClearing
open CoreReembedding.BoundaryWhitneyMove CoreReembedding.FiniteWhitneyCancellation
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Full boundary fibres and their source germs suffice to restrict the old
chart around the entire stationary arc. No new chart or equality neighborhood
is an input. -/
theorem exists_stationary_chart_of_boundary_agreement
    {ι H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f k : N → FourSpace) (δ : ι → Plane → FourSpace)
    (hagree : BoundaryAgreement f k δ)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (σ T : Plane → FourSpace)
    (hatarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (haformula : ∀ u∈a.target,T u=f (a.symm u))
    (hashared : ∀ t∈Icc (-1 : ℝ) 1,T (t : Plane)=σ (UpperArc.circle t))
    (hboundary : ∀ t∈Icc (-1 : ℝ) 1,σ (UpperArc.circle t)∈boundaries δ)
    (hafull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,
      f x=σ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane)) :
    ∃ a' : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
      a'.source⊆a.source ∧
      (∀ x,a' x=a x) ∧ (∀ u,a'.symm u=a.symm u) ∧
      (∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a'.target) ∧
      (∀ u∈a'.target,T u=k (a'.symm u)) ∧
      ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,
        k x=σ (UpperArc.circle t) → x∈a'.source ∧ a' x=(t : Plane) := by
  let U : Set N := interior {x | k x=f x}
  have hU (x : N) (hx : f x∈boundaries δ) : x∈U :=
    mem_interior_iff_mem_nhds.mpr (hagree.2 x hx)
  let a' := restrictSourceOpen a U isOpen_interior
  refine ⟨a',inter_subset_left,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro t ht
    refine ⟨hatarget t ht,hU _ ?_⟩
    rw [← haformula _ (hatarget t ht),hashared t ht]
    exact hboundary t ht
  · intro u hu
    have he : k (a.symm u)=f (a.symm u) := interior_subset (s := {x : N | k x=f x}) hu.2
    exact (haformula u hu.1).trans he.symm
  · intro t ht x hx
    have hfx : f x=σ (UpperArc.circle t) := (hagree.1 x _ (hboundary t ht)).mp hx
    obtain ⟨hxa,hax⟩ := hafull t ht x hfx
    exact ⟨⟨hxa,hU x (hfx ▸ hboundary t ht)⟩,hax⟩

/-- Consume the actual finite-clearing output. Only the source-shape image
bridge remains explicit: the half-disk boundary lies on a selected cleared
unit-disk boundary and its strict interior lies in that disk's open image.
Closedness, the restricted stationary chart, all boundary fibres, and the
clean-interior hypothesis for the weak move are derived, not assumed anew. -/
theorem exists_boundaryData_and_move_of_family_clearing
    {ι N X : Type*} [Fintype ι]
    [TopologicalSpace N] [T2Space N] [ChartedSpace Plane N]
    [TopologicalSpace X] [T2Space X]
    (δ : ι → Plane → FourSpace) (E : ι → Set Plane) (q : ι → Plane) (i₀ : ι)
    (f k : C(N,FourSpace)) (hk : FamilyPosition k δ E q)
    (hclear : ∀ i,Disjoint (range k) (δ i '' ball (0 : Plane) 1))
    (hboundaryAgreement : BoundaryAgreement f k δ)
    (a : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) N Plane ∞)
    (g : C(X,FourSpace)) (b : OpenPartialHomeomorph X Plane)
    (σ χ T : Plane → FourSpace)
    (hσ : ContDiff ℝ ∞ σ) (hχ : ContDiff ℝ ∞ χ) (hT : ContDiff ℝ ∞ T)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns σ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) T t))
    (hpm : 0 < volumeCovector (boundaryColumns σ χ (-1)) (fderiv ℝ T (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns σ χ 1) (fderiv ℝ T (1 : Plane) Complex.I))
    (hatarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (haformula : ∀ u∈a.target,T u=f (a.symm u))
    (Ja : Set ℝ) (hJa : IsOpen Ja) (hIJa : Icc (-1 : ℝ) 1⊆Ja)
    (hashared : ∀ t∈Ja,T (t : Plane)=σ (UpperArc.circle t))
    (hafull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,
      f x=σ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,σ (t : Plane)∉range f)
    (hbtarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈b.target)
    (hbformula : ∀ u∈b.target,χ u=g (b.symm u))
    (Jb : Set ℝ) (hJb : IsOpen Jb) (hIJb : Icc (-1 : ℝ) 1⊆Jb)
    (hbshared : ∀ t∈Jb,χ (t : Plane)=σ (t : Plane))
    (d : C(Plane,FourSpace)) (J : Set Plane) (hJ : IsOpen J)
    (hΓJ : halfBoundary⊆J) (hagree : EqOn d σ J)
    (hboundaryImage : ∀ z∈halfBoundary,σ z∈δ i₀ '' sphere (0 : Plane) 1)
    (hinteriorImage : ∀ z : Plane,‖z‖<1 → 0<z.im → d z∈δ i₀ '' ball (0 : Plane) 1) :
    ∃ D : BoundaryData (range k) g,
      (∀ z : Base D.η,D.disk z=d z.val) ∧ range D.patch⊆b.source ∧
      ∃ C : Set X,IsCompact C ∧ C⊆range D.patch ∧ ∃ G : C(ℝ × X,FourSpace),
        (∀ t x,t≤0 → G (t,x)=g x) ∧
        (∀ t x,x∉C → G (t,x)=g x) ∧
        (∀ t x,1≤t → G (t,x)=G (1,x)) ∧
        ∀ x,G (1,x)∈range k ↔ x∉range D.patch ∧ g x∈range k := by
  have hsemiboundary (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) :
      σ (UpperArc.circle t)∈boundaries δ := by
    apply mem_iUnion.mpr
    refine ⟨i₀,hboundaryImage _ ?_⟩
    exact ⟨(UpperArc.norm_circle t).le,UpperArc.circle_im_nonneg ht,
      Or.inl (UpperArc.circle_normSq t)⟩
  obtain ⟨a',_,_,_,hatarget',haformula',hafull'⟩ :=
    exists_stationary_chart_of_boundary_agreement f k δ hboundaryAgreement a σ T
      hatarget haformula (fun t ht => hashared t (hIJa ht)) hsemiboundary hafull
  have hdiam' (t : ℝ) (ht : t∈Ioo (-1 : ℝ) 1) : σ (t : Plane)∉range k := by
    have htΓ : (t : Plane)∈halfBoundary := by
      refine ⟨?_,by simp,Or.inr (by simp)⟩
      simpa using (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    have hb : σ (t : Plane)∈boundaries δ := mem_iUnion.mpr ⟨i₀,hboundaryImage _ htΓ⟩
    rintro ⟨x,hx⟩
    exact hdiam t ht ⟨x,(hboundaryAgreement.1 x _ hb).mp hx⟩
  have hclean (z : Plane) (hz : ‖z‖<1) (him : 0<z.im) : d z∉range k := by
    intro hmem
    exact Set.disjoint_left.mp (hclear i₀) hmem (hinteriorImage z hz him)
  exact exists_boundaryData_and_move_of_clean_halfDisk_filling k
    (hk.position i₀).proper.isClosedMap a' g b σ χ T hσ hχ hT hmclean hsclean hpm hpp
    hatarget' haformula' Ja hJa hIJa hashared hafull' hdiam'
    hbtarget hbformula Jb hJb hIJb hbshared d J hJ hΓJ hagree hclean

end Poincare4D.WhitneyBoundaryConsumer
