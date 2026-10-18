import ManifoldArcWholeMove
import MatchedManifoldArcGerms

/-! Whole auxiliary-disk control for the same manifold-valued Casson family.
Only the actual half-plane source chart and fibers on the compact arc are
inputs. Closedness excludes every remote sheet. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ManifoldArcRealization
open Set Metric Topology Function Filter Manifold
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open ActualArcCassonTransport ActualArcWholeMove
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}

/-- The compact auxiliary-surface germ suffices; global chart containment or
a global equality outside the compact arc is not required. -/
theorem exists_manifold_auxiliary_disk_window {P : Type*} [TopologicalSpace P]
    (δ : P → M) (hclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P ActualArcDiskClearing.AuxiliaryHalfPlane)
    (β : Plane → M)
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (hDb : (fun z:Plane => D (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β)
    (haxis : ∀ t∈Icc (0:ℝ) 1,axis t∈D.source)
    (hcoord : ∀ p∈d.source,δ p=β (d p).val)
    (hfibers : ∀ p t,t∈Icc (0:ℝ) 1 → δ p=β (t:Plane) →
      p∈d.source ∧ (d p).val=(t:Plane)) :
    ∃ E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞,
      E.source⊆D.source ∧ (E : FourSpace → M)=D ∧
      (fun z:Plane => E (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β ∧
      (∀ t∈Icc (0:ℝ) 1,axis t∈E.source) ∧
      (∀ p,δ p∈E.target → ∃ v:Plane,(v,0)∈E.source ∧ v.re≤1 ∧ δ p=E (v,0)) := by
  let B : Set Plane := interior {z:Plane | D (z,0)=β z}
  have hB : IsOpen B := isOpen_interior
  have hTB : Complex.ofReal '' Icc (0:ℝ) 1⊆B :=
    subset_interior_iff_mem_nhdsSet.mpr hDb
  let O : Set ActualArcDiskClearing.AuxiliaryHalfPlane :=
    {q | (q.val,(0:Plane))∈D.source ∧ q.val∈B}
  have hO : IsOpen O :=
    (D.open_source.preimage (continuous_subtype_val.prodMk continuous_const)).inter
      (hB.preimage continuous_subtype_val)
  let U : Set P := d.source∩d ⁻¹' O
  have hU : IsOpen U := d.continuousOn.isOpen_inter_preimage d.open_source hO
  let C : Set M := β '' (Complex.ofReal '' Icc (0:ℝ) 1)
  have hpre : δ ⁻¹' C⊆U := by
    rintro p ⟨z,⟨t,ht,rfl⟩,he⟩
    obtain ⟨hpd,hpt⟩ := hfibers p t ht he.symm
    refine ⟨hpd,?_⟩
    change ((d p).val,0)∈D.source ∧ (d p).val∈B
    rw [hpt]
    exact ⟨haxis t ht,hTB ⟨t,ht,rfl⟩⟩
  obtain ⟨W,hW,hCW,hδW⟩ := StraightArcWholeMove.exists_clean_neighborhood δ hclosed hU hpre
  let E := manifoldAmbientWindow D W hW
  refine ⟨E,(fun q hq => hq.1),rfl,hDb,?_,?_⟩
  · intro t ht
    refine ⟨haxis t ht,?_⟩
    change D (axis t)∈W
    apply hCW
    refine ⟨(t:Plane),⟨t,ht,rfl⟩,?_⟩
    exact (hDb.self_of_nhdsSet ⟨t,ht,rfl⟩).symm
  · intro p hp
    have hpu := hδW hp.2
    have hpB : (d p).val∈B := hpu.2.2
    have hlocal : D ((d p).val,0)=β (d p).val := by
      have hh : (d p).val∈{z:Plane | D (z,0)=β z} := interior_subset hpB
      exact hh
    have he : δ p=D ((d p).val,0) := (hcoord p hpu.1).trans hlocal.symm
    refine ⟨(d p).val,⟨hpu.2.1,?_⟩,(d p).property,he⟩
    change D ((d p).val,0)∈W
    exact he ▸ hp.2

/-- An actual restriction retains the full auxiliary-disk description. -/
theorem manifold_disk_property_of_subordinate_chart {P : Type*}
    (δ : P → M)
    (D E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (hsub : E.source⊆D.source) (hED : (E : FourSpace → M)=D)
    (hdisk : ∀ p,δ p∈D.target → ∃ v:Plane,(v,0)∈D.source ∧ v.re≤1 ∧ δ p=D (v,0)) :
    ∀ p,δ p∈E.target → ∃ v:Plane,(v,0)∈E.source ∧ v.re≤1 ∧ δ p=E (v,0) := by
  intro p hp
  have hq : E.symm (δ p)∈E.source := E.map_target hp
  have heq : D (E.symm (δ p))=δ p := (congrFun hED _).symm.trans (E.right_inv hp)
  have hpD : δ p∈D.target := heq ▸ D.map_source (hsub hq)
  obtain ⟨v,hv,hvr,he⟩ := hdisk p hpD
  have hqv : E.symm (δ p)=(v,0) := D.injOn (hsub hq) hv (heq.trans he)
  refine ⟨v,hqv ▸ hq,hvr,?_⟩
  exact he.trans (congrFun hED _).symm

section WholeSource
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}
variable [T2Space M] [CompactlyCoherentSpace M]

def ManifoldWholeDiskMoveResult {P : Type*} (f : N → M) (δ : P → M)
    (a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞) : Prop :=
    Disjoint a.source b.source ∧ f ⁻¹' E.target⊆a.source∪b.source ∧
    (∀ x∈a.source,startAxis (a x)∈E.source ∧ f x=E (startAxis (a x))) ∧
    (∀ x∈b.source,exitAxis (b x)∈E.source ∧ f x=E (exitAxis (b x))) ∧
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,∃ hr : 0<r,4*r<R ∧
      closedBall (0 : Plane) R⊆a.target∩b.target ∧
      (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈E.source) ∧
    ∃ K : Set N,IsCompact K ∧ K⊆(sourcePatch a R).source ∧
    ∃ G : ℝ → N → M,
      ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => G p.1 p.2) ∧
      (∀ t x,IsDiffImmersionAt I J (G t) x) ∧
      (∀ x,G 0 x=f x) ∧ (∀ t x,x∉K → G t x=f x) ∧
      (∀ t,IsProperMap (G t)) ∧
      (∀ t x,x∈a.source → StraightArcCassonMove.move r hr t (a x)∈E.source ∧
        G t x=manifoldActualMove E r hr t (a x)) ∧
      (∀ x y,G 1 x=G 1 y ↔ f x=f y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x) ∧
      (∀ x p,G 1 x=δ p ↔ x∉a.source ∧ f x=δ p)


theorem exists_actual_manifold_clean_disk_move
    {P : Type*} [TopologicalSpace P]
    [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] [CompactSpace M]
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    {β f₀ f₁ : Plane → M}
    {Uβ U₀ U₁ : Set Plane} (hUβ : IsOpen Uβ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hβ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ β Uβ)
    (hf₀ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₀ U₀) (hf₁ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₁ U₁)
    (hTβ : Complex.ofReal '' Icc (0:ℝ) 1⊆Uβ) (hU₀0 : (0:Plane)∈U₀) (hU₁0 : (0:Plane)∈U₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t∈Icc (0 : ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,Plane) J β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,Plane) J f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,Plane) J f₁ 0 Complex.I∉LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I))
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha₀ : (0 : Plane)∈a₀.target) (hb₀ : (0 : Plane)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : N → M) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I J f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=β 0 → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=β 1 → x=b₀.symm 0)
    (hinterior : ∀ t∈Ioo (0 : ℝ) 1,β (t : Plane)∉range f)
    (δ : P → M) (hδclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P ActualArcDiskClearing.AuxiliaryHalfPlane)
    (hδcoord : ∀ p∈d.source,δ p=β (d p).val)
    (hδfibers : ∀ p t,t∈Icc (0 : ℝ) 1 → δ p=β (t : Plane) →
      p∈d.source ∧ (d p).val=(t : Plane)) :
    ∃ L : Plane ≃L[ℝ] Plane,
    ∃ a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
    ∃ E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞,
      (a : N → Plane)=reparamSource a₀ L ∧ (b : N → Plane)=b₀ ∧
      a.source⊆a₀.source ∧ b.source⊆b₀.source ∧
      ((fun z:Plane => E (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β) ∧ ManifoldWholeDiskMoveResult f δ a b E := by
  obtain ⟨L,D,ε,hε,hDb,hDbox,hDs',hDe'⟩ :=
    exists_whole_compact_matched_manifold_arc_germs hdim metric
      hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0 hβinj hβreg hstart hf₀reg htrans hexit hshared
  have haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source := by
    intro t ht
    have hh := hDbox t ht 0 0 (by simpa using hε.le)
    have he : (((⟨t,0⟩ : Plane),(0 : Plane)) : FourSpace)=axis t := by
      apply Prod.ext
      · apply Complex.ext <;> rfl
      · rfl
    exact he ▸ hh
  obtain ⟨Dδ,hDδsub,hDδD,hDδb,haxisδ,hdiskδ⟩ :=
    exists_manifold_auxiliary_disk_window δ hδclosed d β D hDb haxis hδcoord hδfibers
  have haxisβ (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : Dδ (axis t)=β (t:Plane) :=
    hDδb.self_of_nhdsSet ⟨t,ht,rfl⟩
  let a' := reparamSource a₀ L
  have ha' : (0 : Plane)∈a'.target := zero_mem_reparamSource_target a₀ L ha₀
  have hsource : a'.source=a₀.source := reparamSource_source a₀ L
  have hcenter : a'.symm 0=a₀.symm 0 := by
    change a₀.symm (L 0)=a₀.symm 0
    rw [map_zero]
  have hfa : ∀ x∈a'.source,f x=f₀ (L (a' x)) := by
    intro x hx
    rw [hca x (hsource ▸ hx)]
    change f₀ (a₀ x)=f₀ (L (L.symm (a₀ x)))
    rw [L.apply_symm_apply]
  have hab' : Disjoint a'.source b₀.source := hsource ▸ hab₀
  have hsg : (fun w => Dδ (startAxis w))=ᶠ[𝓝 0] (fun w => f₀ (L w)) := by
    filter_upwards [hDs'] with w hw
    exact (congrFun hDδD _).trans hw
  have heg : (fun z => Dδ (exitAxis z))=ᶠ[𝓝 0] f₁ := by
    filter_upwards [hDe'] with z hz
    exact (congrFun hDδD _).trans hz
  have hc₀ (x : N) (hx : f x=Dδ (axis 0)) : x=a'.symm 0 :=
    (hcenter₀ x (hx.trans (by simpa using haxisβ 0 (by norm_num)))).trans hcenter.symm
  have hc₁ (x : N) (hx : f x=Dδ (axis 1)) : x=b₀.symm 0 :=
    hcenter₁ x (hx.trans (by simpa using haxisβ 1 (by norm_num)))
  have hinner (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) : Dδ (axis t)∉range f := by
    rw [haxisβ t ⟨ht.1.le,ht.2.le⟩]
    exact hinterior t ht
  obtain ⟨a,b,E,hEsub,haeq,hbeq,hED,ha0,hb0,hasub,hbsub,hab,haxisE,hclean,hstartE,hexitE⟩ :=
    exists_manifold_clean_endpoint_charts a' b₀ ha' hb₀ hab' Dδ haxisδ f hproper.isClosedMap
      (fun w => f₀ (L w)) f₁ hfa hcb hsg heg hc₀ hc₁ hinner
  have hdiskE := manifold_disk_property_of_subordinate_chart δ Dδ E hEsub hED hdiskδ
  obtain ⟨R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,G,hG,hGi,hG0,hGfix,hGproper,hGlocal,hfibers⟩ :=
    exists_manifold_whole_move_in_clean_chart a b ha0 hb0 hab E haxisE f hf himm hproper hclean hstartE hexitE
  have hfixed (x : N) (hx : x∉a.source) : G 1 x=f x :=
    hGfix 1 x (fun hk => hx (hKp hk).1)
  have hclear (x : N) (p : P) : G 1 x=δ p ↔ x∉a.source ∧ f x=δ p :=
    StraightArcWholeMove.whole_final_disk_intersections a.toOpenPartialHomeomorph
      E.toOpenPartialHomeomorph f (G 1) δ r hr hdiskE
      (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2) hfixed x p
  have hEβ : (fun z:Plane => E (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β := by
    filter_upwards [hDδb] with z hz
    exact (congrFun hED _).trans hz
  refine ⟨L,a,b,E,haeq,hbeq,?_,hbsub,hEβ,hab,hclean,hstartE,hexitE,
    R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,G,hG,hGi,hG0,hGfix,hGproper,hGlocal,hfibers,hclear⟩
  exact fun x hx => hsource ▸ hasub hx

end WholeSource
end Poincare4D.ManifoldArcRealization
