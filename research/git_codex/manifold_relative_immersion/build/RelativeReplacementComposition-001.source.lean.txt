import ChartPatchSmoothing
import Mathlib.Topology.Homotopy.Basic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual empty-step replacement, with empty support and constant path. -/
theorem relativeReplacement_refl (δ : ℂ→X) (hδ : Continuous δ) (U : Set ℂ) :
    RelativeReplacement δ δ U := by
  refine ⟨hδ,∅,isCompact_empty,empty_subset _,fun _ _=>Filter.EventuallyEq.rfl,
    ⟨fun p=>δ p.2,hδ.comp continuous_snd⟩,fun _=>⟨rfl,rfl⟩,fun _ _ _=>rfl⟩

/-- Genuine homotopies concatenate and genuine source germs compose. No
successful approximation is assumed in an analytic target by this lemma. -/
theorem relativeReplacement_trans {δ d f : ℂ→X} (hδ : Continuous δ)
    {U V : Set ℂ} (h01 : RelativeReplacement δ d U) (h12 : RelativeReplacement d f V) :
    RelativeReplacement δ f (U∪V) := by
  rcases h01 with ⟨hd,C,hC,hCU,hgC,H,hendH,hfixH⟩
  rcases h12 with ⟨hf,D,hD,hDV,hgD,G,hendG,hfixG⟩
  let F : ContinuousMap.Homotopy ⟨δ,hδ⟩ ⟨d,hd⟩ :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hendH z).1, map_one_left:=fun z=>(hendH z).2 }
  let F' : ContinuousMap.Homotopy ⟨d,hd⟩ ⟨f,hf⟩ :=
    { toContinuousMap:=G, map_zero_left:=fun z=>(hendG z).1, map_one_left:=fun z=>(hendG z).2 }
  refine ⟨hf,C∪D,hC.union hD,union_subset_union hCU hDV,?_,
    (F.trans F').toContinuousMap,?_,?_⟩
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

theorem relativeReplacement_mono {δ d : ℂ→X} {U V : Set ℂ}
    (h : RelativeReplacement δ d U) (hUV : U⊆V) : RelativeReplacement δ d V := by
  rcases h with ⟨hd,C,hC,hCU,hg,H,hend,hfix⟩
  exact ⟨hd,C,hC,hCU.trans hUV,hg,H,hend,fun t z hz=>hfix t z (fun h=>hz (hUV h))⟩

/-- Actual finite-chain composition, including n=0. Analytic construction of
such a chain from a native atlas remains a separate obligation. -/
theorem finite_chain_replacement (f : ℕ→ℂ→X) (U : Set ℂ) (h0 : Continuous (f 0))
    (n : ℕ) (hstep : ∀ i<n, RelativeReplacement (f i) (f (i+1)) U) :
    RelativeReplacement (f 0) (f n) U := by
  induction n with
  | zero => exact relativeReplacement_refl (f 0) h0 U
  | succ n ih =>
    have hp := ih (fun i hi=>hstep i (Nat.lt_succ_of_lt hi))
    simpa only [union_self] using relativeReplacement_trans h0 hp (hstep n (Nat.lt_succ_self n))

end Poincare4D.ManifoldRelativeImmersion
