import ActualArcDiskClearing

/-! Relative clean-disk moves. The actual original starting chart is first
restricted to a prescribed source-open set containing its center. No support
or output relative condition is assumed. The same global family is then
constructed by the frozen actual whole-disk move theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ActualArcDiskClearing
open Set Metric Topology Function Filter CleanArcRealization
open ActualArcCassonTransport ActualArcWholeMove
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

section SourceRestriction
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

/-- Genuine source restriction. Both underlying coordinate maps are retained,
while the target is restricted by the actual inverse source coordinate. -/
def restrictSourceOpen (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (U : Set N) (hU : IsOpen U) : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞ where
  toFun := a
  invFun := a.symm
  source := a.source∩U
  target := a.target∩a.symm ⁻¹' U
  map_source' x hx := ⟨a.map_source hx.1,by
    change a.symm (a x)∈U
    exact (a.left_inv hx.1).symm ▸ hx.2⟩
  map_target' z hz := ⟨a.map_target hz.1,hz.2⟩
  left_inv' x hx := a.left_inv hx.1
  right_inv' z hz := a.right_inv hz.1
  open_source := a.open_source.inter hU
  open_target := a.symm.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_target hU
  contMDiffOn_toFun := a.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := a.symm.contMDiffOn.mono inter_subset_left

@[simp] theorem restrictSourceOpen_apply
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (U : Set N) (hU : IsOpen U) (x : N) : restrictSourceOpen a U hU x=a x := rfl

@[simp] theorem restrictSourceOpen_symm_apply
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (U : Set N) (hU : IsOpen U) (z : Plane) : (restrictSourceOpen a U hU).symm z=a.symm z := rfl

@[simp] theorem restrictSourceOpen_source
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (U : Set N) (hU : IsOpen U) : (restrictSourceOpen a U hU).source=a.source∩U := rfl

theorem zero_mem_restrictSourceOpen_target
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha : (0 : Plane)∈a.target) (U : Set N) (hU : IsOpen U)
    (hcenterU : a.symm 0∈U) : (0 : Plane)∈(restrictSourceOpen a U hU).target :=
  ⟨ha,hcenterU⟩

variable [T2Space N]

/-- The actual entire clean-disk move can be supported inside any given
source-open neighborhood of its original moving center. All hypotheses of
the frozen actual move are retained; only an actual source-open set is added.
The original exit chart is passed through unchanged. -/
theorem exists_actual_clean_disk_move_within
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
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U) :
    ∃ L : Plane ≃L[ℝ] Plane,
    ∃ a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
    ∃ E : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      (a : N → Plane)=reparamSource a₀ L ∧ (b : N → Plane)=b₀ ∧
      a.source⊆a₀.source ∧ a.source⊆U ∧ b.source⊆b₀.source ∧
      (∀ z : Plane,E (z,0)=β z) ∧ WholeDiskMoveResult f δ a b E := by
  let aU := restrictSourceOpen a₀ U hU
  have haU : (0 : Plane)∈aU.target := zero_mem_restrictSourceOpen_target a₀ ha₀ U hU hcenterU
  have habU : Disjoint aU.source b₀.source := hab₀.mono inter_subset_left (Subset.refl _)
  have hcaU (x : N) (hx : x∈aU.source) : f x=f₀ (aU x) := hca x hx.1
  have hcU (x : N) (hx : f x=β 0) : x=aU.symm 0 := hcenter₀ x hx
  obtain ⟨L,a,b,E,haeq,hbeq,hasub,hbsub,hEβ,hmove⟩ :=
    exists_actual_clean_disk_move hβ hf₀ hf₁ hβinj hβreg hstart hf₀reg htrans hexit hshared
      aU b₀ haU hb₀ habU f hf himm hproper hcaU hcb hcU hcenter₁ hinterior
      δ hδclosed d hδcoord hδfibers
  exact ⟨L,a,b,E,haeq,hbeq,(fun x hx => (hasub hx).1),(fun x hx => (hasub hx).2),hbsub,hEβ,hmove⟩

end SourceRestriction

/-- The actual protected boundary image is closed, hence its complement
pulls back to a genuine source-open set. -/
theorem isOpen_avoiding_auxiliary_boundary {N : Type*} [TopologicalSpace N]
    (f : N → FourSpace) (hf : Continuous f) (δ : Plane → FourSpace) (hδ : Continuous δ) :
    IsOpen (f ⁻¹' (δ '' sphere (0 : Plane) 1)ᶜ) :=
  (((isCompact_sphere (0 : Plane) 1).image hδ).isClosed.isOpen_compl).preimage hf

/-- An interior auxiliary point with a unique full closed-disk fiber cannot
lie on the entire protected auxiliary boundary image. This gives the actual
source-center condition needed for the relative move. -/
theorem source_center_avoids_auxiliary_boundary {N : Type*}
    (f : N → FourSpace) (δ : Plane → FourSpace) (x : N) (p : Plane)
    (hp : ‖p‖<1) (hfx : f x=δ p)
    (hunique : ∀ q∈closedBall (0 : Plane) 1,δ q=δ p → q=p) :
    x∈f ⁻¹' (δ '' sphere (0 : Plane) 1)ᶜ := by
  rintro ⟨q,hq,he⟩
  have hqn : ‖q‖=1 := by simpa [Metric.mem_sphere] using hq
  have hqc : q∈closedBall (0 : Plane) 1 := sphere_subset_closedBall hq
  have hqp : q=p := hunique q hqc (he.trans hfx)
  have hpn : ‖p‖=1 := hqp ▸ hqn
  exact (lt_irrefl 1) (hpn ▸ hp)

end Poincare4D.CoreReembedding.ActualArcDiskClearing
