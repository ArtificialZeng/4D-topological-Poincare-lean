import ActualArcRelativeDiskMove

/-! A whole actual Casson disk move inside an arbitrary ambient open
neighborhood of the entire actual central arc. The matched chart is genuinely
restricted first; remote-sheet exclusion and radius choice occur afterward.
All relative conclusions concern the same constructed whole-source family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.CoreReembedding.ActualArcDiskClearing
open Set Metric Topology Function Filter CleanArcRealization
open ActualArcCassonTransport ActualArcWholeMove
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

/-- Proved output, never an input: the original whole-disk move fields
plus actual ambient containment and whole-time relative support for this
same family. -/
def AmbientWholeDiskMoveResult {P : Type*} (f : N → FourSpace) (δ : P → FourSpace) (O : Set FourSpace)
    (a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (E : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞) : Prop :=
    E.target⊆O ∧ Disjoint a.source b.source ∧ f ⁻¹' E.target⊆a.source∪b.source ∧
    (∀ x∈a.source,startAxis (a x)∈E.source ∧ f x=E (startAxis (a x))) ∧
    (∀ x∈b.source,exitAxis (b x)∈E.source ∧ f x=E (exitAxis (b x))) ∧
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,∃ hr : 0<r,4*r<R ∧
      closedBall (0 : Plane) R⊆a.target∩b.target ∧
      (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈E.source) ∧
    ∃ K : Set N,IsCompact K ∧ K⊆(sourcePatch a R).source ∧
    ∃ G : ℝ → N → FourSpace,
      ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,FourSpace) ∞ (fun p : ℝ × N => G p.1 p.2) ∧
      (∀ t x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) (G t) x) ∧
      (∀ x,G 0 x=f x) ∧ (∀ t x,x∉K → G t x=f x) ∧
      (∀ t,IsProperMap (G t)) ∧
      (∀ t x,x∈a.source → StraightArcCassonMove.move r hr t (a x)∈E.source ∧
        G t x=actualMove E r hr t (a x)) ∧
      (∀ t x,x∈a.source → G t x∈O) ∧
      (∀ t x,x∉a.source → G t x=f x) ∧
      (∀ x y,G 1 x=G 1 y ↔ f x=f y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x) ∧
      (∀ x p,G 1 x=δ p ↔ x∉a.source ∧ f x=δ p)


omit [T2Space N] in
/-- The ambient-relative result retains the complete original result. -/
theorem AmbientWholeDiskMoveResult.toWholeDiskMoveResult {P : Type*}
    {f : N → FourSpace} {δ : P → FourSpace} {O : Set FourSpace}
    {a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞}
    {E : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞}
    (h : AmbientWholeDiskMoveResult f δ O a b E) : WholeDiskMoveResult f δ a b E := by
  obtain ⟨hEO,hab,hclean,hstart,hexit,R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,
    G,hG,hGi,hG0,hGfix,hGp,hGl,hGin,hGout,hfibers,hclear⟩ := h
  exact ⟨hab,hclean,hstart,hexit,R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,
    G,hG,hGi,hG0,hGfix,hGp,hGl,hfibers,hclear⟩

/-- Genuine ambient-open and source-open relative actual whole-disk move.
Only the original central arc is required to lie in the ambient open set;
the complete moving trace and fixed complement are proved for one family. -/
theorem exists_actual_clean_disk_move_within_ambient
    {P : Type*} [TopologicalSpace P]
    {β f₀ f₁ : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t∈Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I))
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha₀ : (0 : Plane)∈a₀.target) (hb₀ : (0 : Plane)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=β 0 → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=β 1 → x=b₀.symm 0)
    (hinterior : ∀ t∈Ioo (0 : ℝ) 1,β (t : Plane)∉range f)
    (δ : P → FourSpace) (hδclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P AuxiliaryHalfPlane)
    (hδcoord : ∀ p∈d.source,δ p=β (d p).val)
    (hδfibers : ∀ p t,t∈Icc (0 : ℝ) 1 → δ p=β (t : Plane) →
      p∈d.source ∧ (d p).val=(t : Plane))
    (O : Set FourSpace) (hO : IsOpen O)
    (hOarc : ∀ t∈Icc (0 : ℝ) 1,β (t : Plane)∈O)
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U) :
    ∃ L : Plane ≃L[ℝ] Plane,
    ∃ a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
    ∃ E : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      (a : N → Plane)=reparamSource a₀ L ∧ (b : N → Plane)=b₀ ∧
      a.source⊆a₀.source ∧ a.source⊆U ∧ b.source⊆b₀.source ∧
      (∀ z : Plane,E (z,0)=β z) ∧ AmbientWholeDiskMoveResult f δ O a b E := by
  let aStart := restrictSourceOpen a₀ U hU
  have haStart : (0 : Plane)∈aStart.target :=
    zero_mem_restrictSourceOpen_target a₀ ha₀ U hU hcenterU
  have habStart : Disjoint aStart.source b₀.source := hab₀.mono inter_subset_left (Subset.refl _)
  have hcaStart (x : N) (hx : x∈aStart.source) : f x=f₀ (aStart x) := hca x hx.1
  obtain ⟨L,n,D₀,ε,hε,hDb,hDbox,hDs,hDe,hDs',hDe'⟩ :=
    exists_whole_matched_arc hβ hf₀ hf₁ hβinj hβreg hstart hf₀reg htrans hexit hshared
  let D := ambientWindow D₀ O hO
  have haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source := by
    intro t ht
    have hh := hDbox t ht 0 0 (by simpa using hε.le)
    have he : (((⟨t,0⟩ : Plane),(0 : Plane)) : FourSpace)=axis t := by
      apply Prod.ext
      · apply Complex.ext <;> rfl
      · rfl
    refine ⟨he ▸ hh,?_⟩
    change D₀ ((t : Plane),0)∈O
    rw [hDb]
    exact hOarc t ht
  obtain ⟨Dδ,hDδsub,hDδD,hDδb,haxisδ,hdiskδ⟩ :=
    exists_auxiliary_disk_window δ hδclosed d β D hDb haxis hδcoord hδfibers
  let a' := reparamSource aStart L
  have ha' : (0 : Plane)∈a'.target := zero_mem_reparamSource_target aStart L haStart
  have hsource : a'.source=aStart.source := reparamSource_source aStart L
  have hcenter : a'.symm 0=a₀.symm 0 := by
    change a₀.symm (L 0)=a₀.symm 0
    rw [map_zero]
  have hfa : ∀ x∈a'.source,f x=f₀ (L (a' x)) := by
    intro x hx
    rw [hcaStart x (hsource ▸ hx)]
    change f₀ (a₀ x)=f₀ (L (L.symm (a₀ x)))
    rw [L.apply_symm_apply]
  have hab' : Disjoint a'.source b₀.source := hsource ▸ habStart
  have hsg : (fun w => Dδ (startAxis w))=ᶠ[𝓝 0] (fun w => f₀ (L w)) := by
    filter_upwards [hDs'] with w hw
    exact (congrFun hDδD _).trans hw
  have heg : (fun z => Dδ (exitAxis z))=ᶠ[𝓝 0] f₁ := by
    filter_upwards [hDe'] with z hz
    exact (congrFun hDδD _).trans hz
  have hc₀ (x : N) (hx : f x=Dδ (axis 0)) : x=a'.symm 0 :=
    (hcenter₀ x (hx.trans (hDδb 0))).trans hcenter.symm
  have hc₁ (x : N) (hx : f x=Dδ (axis 1)) : x=b₀.symm 0 :=
    hcenter₁ x (hx.trans (hDδb 1))
  have hinner (t : ℝ) (ht : t∈Ioo (0 : ℝ) 1) : Dδ (axis t)∉range f := by
    change Dδ ((t : Plane),0)∉range f
    rw [hDδb]
    exact hinterior t ht
  obtain ⟨a,b,E,hEsub,haeq,hbeq,hED,ha0,hb0,hasub,hbsub,hab,haxisE,hclean,hstartE,hexitE⟩ :=
    exists_clean_endpoint_charts_subordinate a' b₀ ha' hb₀ hab' Dδ haxisδ f hproper.isClosedMap
      (fun w => f₀ (L w)) f₁ hfa hcb hsg heg hc₀ hc₁ hinner
  have hdiskE := disk_property_of_subordinate_chart δ Dδ E hEsub hED hdiskδ
  obtain ⟨R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,G,hG,hGi,hG0,hGfix,hGproper,hGlocal,hfibers⟩ :=
    exists_whole_move_in_clean_chart a b ha0 hb0 hab E haxisE f hf himm hproper hclean hstartE hexitE
  have hfixed (x : N) (hx : x∉a.source) : G 1 x=f x :=
    hGfix 1 x (fun hk => hx (hKp hk).1)
  have hclear (x : N) (p : P) : G 1 x=δ p ↔ x∉a.source ∧ f x=δ p :=
    StraightArcWholeMove.whole_final_disk_intersections a.toOpenPartialHomeomorph
      E.toOpenPartialHomeomorph f (G 1) δ r hr hdiskE
      (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2) hfixed x p
  have hEO : E.target⊆O := by
    intro y hy
    have hx : E.symm y∈D.source := hDδsub (hEsub (E.map_target hy))
    have hyD : D (E.symm y)=y :=
      (congrFun hDδD _).symm.trans ((congrFun hED _).symm.trans (E.right_inv hy))
    exact hyD ▸ hx.2
  have hGinside (t : ℝ) (x : N) (hx : x∈a.source) : G t x∈O := by
    rw [(hGlocal t x hx).2]
    exact hEO (E.map_source (hGlocal t x hx).1)
  have hGoutside (t : ℝ) (x : N) (hx : x∉a.source) : G t x=f x :=
    hGfix t x (fun hk => hx (hKp hk).1)
  have hEβ (z : Plane) : E (z,0)=β z := (congrFun hED _).trans (hDδb z)
  refine ⟨L,a,b,E,haeq,hbeq,?_,?_,hbsub,hEβ,hEO,hab,hclean,hstartE,hexitE,
    R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,G,hG,hGi,hG0,hGfix,hGproper,hGlocal,hGinside,hGoutside,hfibers,hclear⟩
  · exact fun x hx => (hsource ▸ hasub hx).1
  · exact fun x hx => (hsource ▸ hasub hx).2


end Poincare4D.CoreReembedding.ActualArcDiskClearing
