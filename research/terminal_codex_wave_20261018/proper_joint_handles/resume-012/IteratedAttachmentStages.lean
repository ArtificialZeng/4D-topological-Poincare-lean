import ActualRegularGaps

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.OrderedInteriorSlabs
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeFiniteCluster NativeFiniteClusterFlow NativeCriticalAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a t : ℝ)

/-- The realized result of the recursive construction. The base is the literal
original lower sublevel; new carriers are constructed as actual adjunctions. -/
structure RealizedStage where
  carrier : Type
  topology : TopologicalSpace carrier
  homeo : @Homeomorph carrier (SublevelSpace g t) topology inferInstance
  base : SublevelSpace g a→carrier
  base_continuous : @Continuous _ _ inferInstance topology base
  ends : ∀z,((homeo z).val∈range (bottom (U:Set P)) ↔
    ∃x : SublevelSpace g a,x.val∈range (bottom (U:Set P)) ∧ z=base x) ∧
    ((homeo z).val∈range (top (U:Set P)) ↔
    ∃x : SublevelSpace g a,x.val∈range (top (U:Set P)) ∧ z=base x)
  depth : ℝ
  depth_lt : depth<a
  deep_fixed : ∀x : SublevelSpace g a,g x.val≤depth→(homeo (base x)).val=x.val
attribute [instance] RealizedStage.topology

namespace RealizedStage
variable {U g a t}

def initial (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a : ℝ) : RealizedStage U g a a where
  carrier := SublevelSpace g a
  topology := inferInstance
  homeo := Homeomorph.refl _
  base := id
  base_continuous := continuous_id
  ends := fun z=>⟨⟨fun hz=>⟨z,hz,rfl⟩,fun ⟨x,hx,h⟩=>h ▸ hx⟩,
    ⟨fun hz=>⟨z,hz,rfl⟩,fun ⟨x,hx,h⟩=>h ▸ hx⟩⟩
  depth := a-1
  depth_lt := by linarith
  deep_fixed := fun _ _=>rfl

def recast {t' : ℝ} (S : RealizedStage U g a t) (h : t=t') : RealizedStage U g a t' where
  carrier := S.carrier
  topology := S.topology
  homeo := S.homeo.trans (Homeomorph.setCongr (by rw [h]))
  base := S.base
  base_continuous := S.base_continuous
  ends := S.ends
  depth := S.depth
  depth_lt := S.depth_lt
  deep_fixed := S.deep_fixed

def transport {b : ℝ} (S : RealizedStage U g a t) (R : RegularTransport U g t b) :
    RealizedStage U g a b where
  carrier := S.carrier
  topology := S.topology
  homeo := S.homeo.trans R.map
  base := S.base
  base_continuous := S.base_continuous
  ends := fun z=>⟨(R.map_ends (S.homeo z)).1.trans (S.ends z).1,
    (R.map_ends (S.homeo z)).2.trans (S.ends z).2⟩
  depth := min S.depth R.depth
  depth_lt := (min_le_left _ _).trans_lt S.depth_lt
  deep_fixed := by
    intro x hx
    have hs := S.deep_fixed x (hx.trans (min_le_left _ _))
    change (R.map (S.homeo (S.base x))).val=x.val
    rw [R.map_deep _ (by rw [hs]; exact hx.trans (min_le_right _ _)),hs]

end RealizedStage

variable [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable {U g} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

namespace CrossingAt
variable (C : CrossingAt U F c) {a : ℝ}
  (S : RealizedStage U g a (c-C.scales.b/4))

/-- The full ORIGINAL attaching map transported through the inverse of the
already constructed previous-stage (including gap) homeomorphism. -/
def attaching : (Sigma C.scales.faceSpace)→S.carrier := S.homeo.symm ∘ C.scales.sigmaAttaching
abbrev model := AdjunctionSpace C.scales.sigmaInclusion (C.attaching S)

def lowerTransport : C.model S ≃ₜ C.scales.adjunction :=
  adjunctionHomeoOfLowerEquiv C.scales.sigmaInclusion C.scales.sigmaAttaching S.homeo.symm

omit [T2Space P] in
theorem lowerTransport_lower (x : S.carrier) :
    C.lowerTransport S (adjunctionLower (C.attaching S) x)=C.scales.lowerCopy (S.homeo x) := rfl

omit [T2Space P] in
theorem lowerTransport_cell (d : Sigma C.scales.cellSpace) :
    C.lowerTransport S (adjunctionCell C.scales.sigmaInclusion (C.attaching S) d)=C.scales.cellCopy d := rfl

variable (hg : Continuous g) (hcompact : IsCompact {x | g x≤c-C.scales.b/4})

def stepHomeomorph : C.model S ≃ₜ SublevelSpace g (c+C.scales.b/4) :=
  (C.lowerTransport S).trans (C.dynamics.finiteEntireUpperAttachment hg hcompact)

theorem stepHomeomorph_lower (x : S.carrier) :
    (C.stepHomeomorph S hg hcompact (adjunctionLower (C.attaching S) x)).val=
      (C.dynamics.flow (C.scales.simultaneousLower hg (S.homeo x),0) 1).1 := rfl

theorem stepHomeomorph_cell (i : C.scales.index) (d : C.scales.cellSpace i) :
    (C.stepHomeomorph S hg hcompact
      (adjunctionCell C.scales.sigmaInclusion (C.attaching S) ⟨i,d⟩)).val=
      (C.dynamics.flow (handleRoundEmbedding (F.interior.hk i.val) c (C.scales.q i).ε
        (C.scales.q i).r (C.scales.q i).δ (C.scales.q i).θ (C.scales.chart i) d,0) 1).1 :=
  C.dynamics.finiteEntireUpperAttachment_cell hg hcompact i d

/-- Exact inherited base preimages, used separately for the two original ends. -/
theorem step_preimage (E : Set (CappedCylinder (U:Set P)))
    (hC : ∀z,(C.dynamics.finiteEntireUpperAttachment hg hcompact z).val∈E ↔
      ∃y : C.scales.lowerSpace,y.val∈E ∧ z=C.scales.lowerCopy y)
    (hS : ∀z,(S.homeo z).val∈E ↔ ∃x : SublevelSpace g a,x.val∈E ∧ z=S.base x)
    (z : C.model S) : (C.stepHomeomorph S hg hcompact z).val∈E ↔
      ∃x : SublevelSpace g a,x.val∈E ∧ z=adjunctionLower (C.attaching S) (S.base x) := by
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := (hC (C.lowerTransport S z)).mp hz
    have hsy : (S.homeo (S.homeo.symm y)).val∈E := by rwa [Homeomorph.apply_symm_apply]
    obtain ⟨x,hx,hs⟩ := (hS (S.homeo.symm y)).mp hsy
    refine ⟨x,hx,?_⟩
    apply (C.lowerTransport S).injective
    rw [C.lowerTransport_lower,←hs,Homeomorph.apply_symm_apply]
    exact he
  · rintro ⟨x,hx,rfl⟩
    apply (hC _).mpr
    refine ⟨S.homeo (S.base x),(hS _).mpr ⟨x,hx,rfl⟩,?_⟩
    exact C.lowerTransport_lower S (S.base x)

def attach : RealizedStage U g a (c+C.scales.b/4) where
  carrier := C.model S
  topology := inferInstance
  homeo := C.stepHomeomorph S hg hcompact
  base := adjunctionLower (C.attaching S) ∘ S.base
  base_continuous := (continuous_adjunctionLower C.scales.sigmaInclusion (C.attaching S)).comp S.base_continuous
  ends := fun z=>⟨C.step_preimage S hg hcompact _
      (fun y=>(C.dynamics.finiteEntireUpperAttachment_ends hg hcompact y).1)
      (fun y=>(S.ends y).1) z,
    C.step_preimage S hg hcompact _
      (fun y=>(C.dynamics.finiteEntireUpperAttachment_ends hg hcompact y).2)
      (fun y=>(S.ends y).2) z⟩
  depth := min S.depth (c-C.scales.b/4-((Real.sqrt C.scales.b/2)^2+C.scales.b/20)/2)
  depth_lt := (min_le_left _ _).trans_lt S.depth_lt
  deep_fixed := by
    intro x hx
    have hs := S.deep_fixed x (hx.trans (min_le_left _ _))
    change (C.dynamics.finiteEntireUpperAttachment hg hcompact
      (C.scales.lowerCopy (S.homeo (S.base x)))).val=x.val
    rw [C.dynamics.finiteEntireUpperAttachment_deep hg hcompact _
      (by rw [hs]; exact hx.trans (min_le_right _ _)),hs]

end CrossingAt
end Poincare4D.OrderedInteriorSlabs
