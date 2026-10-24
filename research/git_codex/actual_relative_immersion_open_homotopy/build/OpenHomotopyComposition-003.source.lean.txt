import OpenHomotopyTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The compact support, old germs and open controls concern one actual path. -/
def ControlledReplacement {ι : Type*} (δ d : ℂ→X) (U : Set ℂ)
    (A : ι→Set ℂ) (O : ι→Set X) : Prop :=
  Continuous d ∧ ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧
    (∀ z, z∉C → d=ᶠ[𝓝 z] δ) ∧ ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧
      (∀ t z, z∉U → H (t,z)=δ z) ∧ ∀ i t z, z∈A i → H (t,z)∈O i

variable {ι κ : Type*} {δ d f : ℂ→X} {U V : Set ℂ}
  {A : ι→Set ℂ} {O : ι→Set X}

theorem controlled_to_relative (h : ControlledReplacement δ d U A O) : RelativeReplacement δ d U := by
  rcases h with ⟨hd,C,hC,hCU,hg,H,he,hf,_⟩
  exact ⟨hd,C,hC,hCU,hg,H,he,hf⟩

theorem controlled_endpoint (h : ControlledReplacement δ d U A O) : ∀ i, MapsTo d (A i) (O i) := by
  rcases h with ⟨_,_,_,_,_,H,he,_,ho⟩
  intro i z hz
  rw [← (he z).2]
  exact ho i 1 z hz

theorem controlled_refl (δ : ℂ→X) (hδ : Continuous δ) (U : Set ℂ)
    (A : ι→Set ℂ) (O : ι→Set X) (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ControlledReplacement δ δ U A O := by
  exact ⟨hδ,∅,isCompact_empty,empty_subset _,fun _ _=>Filter.EventuallyEq.rfl,
    ⟨fun p=>δ p.2,hδ.comp continuous_snd⟩,fun _=>⟨rfl,rfl⟩,fun _ _ _=>rfl,
    fun i _ z hz=>hAO i hz⟩

theorem controlled_mono (h : ControlledReplacement δ d U A O) (hUV : U⊆V) :
    ControlledReplacement δ d V A O := by
  rcases h with ⟨hd,C,hC,hCU,hg,H,he,hf,ho⟩
  exact ⟨hd,C,hC,hCU.trans hUV,hg,H,he,fun t z hz=>hf t z (fun h=>hz (hUV h)),ho⟩

theorem controlled_reindex (h : ControlledReplacement δ d U A O) (j : κ→ι) :
    ControlledReplacement δ d U (fun k=>A (j k)) (fun k=>O (j k)) := by
  rcases h with ⟨hd,C,hC,hCU,hg,H,he,hf,ho⟩
  exact ⟨hd,C,hC,hCU,hg,H,he,hf,fun k=>ho (j k)⟩

theorem controlled_trans (hδ : Continuous δ)
    (h01 : ControlledReplacement δ d U A O) (h12 : ControlledReplacement d f V A O) :
    ControlledReplacement δ f (U∪V) A O := by
  rcases h01 with ⟨hd,C,hC,hCU,hgC,H,hendH,hfixH,hopenH⟩
  rcases h12 with ⟨hf,D,hD,hDV,hgD,G,hendG,hfixG,hopenG⟩
  let F : ContinuousMap.Homotopy ⟨δ,hδ⟩ ⟨d,hd⟩ :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hendH z).1, map_one_left:=fun z=>(hendH z).2 }
  let F' : ContinuousMap.Homotopy ⟨d,hd⟩ ⟨f,hf⟩ :=
    { toContinuousMap:=G, map_zero_left:=fun z=>(hendG z).1, map_one_left:=fun z=>(hendG z).2 }
  refine ⟨hf,C∪D,hC.union hD,union_subset_union hCU hDV,?_,
    (F.trans F').toContinuousMap,?_,?_,?_⟩
  · intro z hz
    exact (hgD z (fun h=>hz (Or.inr h))).trans (hgC z (fun h=>hz (Or.inl h)))
  · intro z
    exact ⟨(F.trans F').map_zero_left z,(F.trans F').map_one_left z⟩
  · intro t z hz
    have hzU : z∉U := fun h=>hz (Or.inl h)
    have hzV : z∉V := fun h=>hz (Or.inr h)
    change (F.trans F') (t,z)=δ z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hfixH _ z hzU
    · exact (hfixG _ z hzV).trans ((hgC z (fun h=>hzU (hCU h))).self_of_nhds)
  · intro i t z hz
    change (F.trans F') (t,z)∈O i
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hopenH i _ z hz
    · exact hopenG i _ z hz

/-- Expose the existing actual chartPath, retaining its all-time constraint. -/
theorem chartPaste_controlled
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ→X) (hδ : Continuous δ) (c g : ℂ→Ambient) (hc : Continuous c) (hg : Continuous g)
    {U C : Set ℂ} (hU : IsOpen U) (hC : IsCompact C) (hCU : C⊆U)
    (hchart : MapsTo δ U e.source) (heq : EqOn c (e ∘ δ) U)
    (hrange : ∀ t z, z∈U → coordinateSegment c g (t,z)∈e.target)
    (hfixed : ∀ z, z∉C → g=ᶠ[𝓝 z] c)
    (A : ι→Set ℂ) (O : ι→Set X)
    (hopen : ∀ (t : unitInterval) i, MapsTo (fun z=>chartPath e δ c g U (t,z)) (A i) (O i)) :
    ControlledReplacement δ (chartPaste e δ g U) U A O := by
  have hcont := chartPath_continuous e δ hδ c g hc hg hU hCU hchart heq hrange hfixed
  have hend := chartPath_endpoints e δ c g hchart heq
  have he : (fun z=>chartPath e δ c g U (1,z))=chartPaste e δ g U := funext (fun z=>(hend z).2)
  refine ⟨?_,C,hC,hCU,?_,⟨chartPath e δ c g U,hcont⟩,hend,?_,?_⟩
  · rw [←he]
    exact hcont.comp (continuous_const.prodMk continuous_id)
  · intro z hz
    exact chartPaste_fixed_germ e δ c g hchart heq (hfixed z hz)
  · intro t z hz
    exact ite_eq_right hz
  · intro i t z hz
    exact hopen t i hz

end Poincare4D.ActualRelativeImmersionOpenHomotopy
