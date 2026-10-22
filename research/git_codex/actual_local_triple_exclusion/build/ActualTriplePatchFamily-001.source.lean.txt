import ActualTripleBumps

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open FiniteNativePatchFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def bumpsPair (ρ η : ℂ→ℝ) : Fin 2→ℂ→ℝ := ![ρ,η]

/-- The actual two-parameter sum patch is identified with the proved finite
master family, with all source/target containments derived from raw supports. -/
theorem exists_actual_two_parameter_patch
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ→X)
    (hd : ContMDiff IPlane JFour ∞ d) (ρ η : ℂ→ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η)
    (hρc : HasCompactSupport ρ) (hηc : HasCompactSupport η)
    (hbound : ∀t,ρ t∈Icc (0:ℝ) 1 ∧ η t∈Icc (0:ℝ) 1)
    (hρs : tsupport ρ⊆d ⁻¹' e.source) (hηs : tsupport η⊆d ⁻¹' e.source) :
    ∃δ : ℝ,0<δ ∧ ContMDiffOn (JointModel 2) JFour ∞
      (fun q : TripleParameters × ℂ=>triplePatch e d ρ η q.1 q.2) (ball 0 δ ×ˢ univ) ∧
      ∀p : TripleParameters,‖p‖<δ → ∀x,d x∈e.source →
        triplePatch e d ρ η p x∈e.source ∧
          e (triplePatch e d ρ η p x)=e (d x)-ρ x • p 0-η x • p 1 := by
  let E : Fin 2→PartialDiffeomorph JFour ICoord X Ambient ∞ := fun _=>e
  let R := bumpsPair ρ η
  let K : Fin 2→Set ℂ := fun i=>tsupport (R i)
  have hR : ∀i,ContDiff ℝ ∞ (R i) := by
    intro i; fin_cases i
    · exact hρ
    · exact hη
  have hK : ∀i,IsCompact (K i) := by
    intro i; fin_cases i
    · exact hρc
    · exact hηc
  have hB : ∀i t,‖R i t‖≤1 := by
    intro i t; fin_cases i
    · exact (Real.norm_of_nonneg (hbound t).1.1).trans_le (hbound t).1.2
    · exact (Real.norm_of_nonneg (hbound t).2.1).trans_le (hbound t).2.2
  have hC : ∀i,MapsTo d (K i) (E i).source := by
    intro i; fin_cases i
    · exact hρs
    · exact hηs
  obtain ⟨_hz,_hfix,V,hVo,h0V,hsm,_hfuture,htarget⟩ :=
    finiteNativePatchFamilyTarget_holds 2 X d hd E R hR K hK (fun _=>Subset.rfl) hB hC
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds h0V)
  have hpV (p : TripleParameters) (hp : ‖p‖<δ) : p∈V :=
    hδV (by simpa only [mem_ball,dist_zero_right] using hp)
  have hcoords (p : TripleParameters) (hp : p∈V) (x : ℂ) (hx : d x∈e.source) :
      masterFamily E R d p x=triplePatch e d ρ η p x ∧
        triplePatch e d ρ η p x∈e.source ∧
          e (triplePatch e d ρ η p x)=e (d x)-ρ x • p 0-η x • p 1 := by
    let f : ℂ→X := e.patchMap d (fun t=>e (d t)-ρ t • p 0)
    have hT0 : e (d x)-ρ x • p 0∈e.target := htarget p hp (0:Fin 2) x hx
    have hf : f x∈e.source := e.patchMap_mem_source d _ hx hT0
    have hcf : e (f x)=e (d x)-ρ x • p 0 := e.apply_patchMap d _ hx hT0
    have hT1 : e (f x)-η x • p 1∈e.target := htarget p hp (1:Fin 2) x hf
    have hT : e (d x)-ρ x • p 0-η x • p 1∈e.target := by rw [←hcf]; exact hT1
    refine ⟨?_,e.patchMap_mem_source d _ hx hT,e.apply_patchMap d _ hx hT⟩
    change e.patchMap f (fun t=>e (f t)-η t • p 1) x=triplePatch e d ρ η p x
    rw [e.patchMap_of_mem f _ hf,show triplePatch e d ρ η p x=e.symm
      (e (d x)-ρ x • p 0-η x • p 1) from e.patchMap_of_mem d _ hx,hcf]
  have hEq (p : TripleParameters) (hp : p∈V) (x : ℂ) :
      triplePatch e d ρ η p x=masterFamily E R d p x := by
    by_cases hx : d x∈e.source
    · exact (hcoords p hp x hx).1.symm
    · let f : ℂ→X := e.patchMap d (fun t=>e (d t)-ρ t • p 0)
      have hf0 : f x=d x := e.patchMap_of_not_mem d _ hx
      have hfx : f x∉e.source := by rw [hf0]; exact hx
      change triplePatch e d ρ η p x=e.patchMap f (fun t=>e (f t)-η t • p 1) x
      rw [e.patchMap_of_not_mem f _ hfx,hf0]
      exact e.patchMap_of_not_mem d _ hx
  have hmaster : ContMDiffOn (JointModel 2) JFour ∞ (uncurry (masterFamily E R d))
      (ball 0 δ ×ˢ univ) := by
    have hh := hsm (2:Fin 3)
    change ContMDiffOn (JointModel 2) JFour ∞ (uncurry (prefixFamily E R d 2)) _ at hh
    rw [prefix_length] at hh
    exact hh.mono (prod_mono hδV subset_rfl)
  refine ⟨δ,hδ,hmaster.congr (fun q hq=>hEq q.1 (hδV hq.1) q.2),?_⟩
  intro p hp x hx
  exact (hcoords p (hpV p hp) x hx).2

/-- Genuine compact-support germs and radial parameter homotopy for the
same actual two-parameter patch. -/
theorem triple_patch_relative_replacement
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ→X) (ρ η : ℂ→ℝ)
    (hρc : HasCompactSupport ρ) (hηc : HasCompactSupport η)
    (U : Set ℂ) (hρU : tsupport ρ⊆U) (hηU : tsupport η⊆U)
    (δ : ℝ) (hjoint : ContMDiffOn (JointModel 2) JFour ∞
      (fun q : TripleParameters × ℂ=>triplePatch e d ρ η q.1 q.2) (ball 0 δ ×ˢ univ))
    (p : TripleParameters) (hp : ‖p‖<δ) : RelativeReplacement d (triplePatch e d ρ η p) U := by
  let Ψ : TripleParameters × ℂ→X := fun q=>triplePatch e d ρ η q.1 q.2
  have hmap (q : unitInterval × ℂ) : ((q.1:ℝ) • p,q.2)∈ball 0 δ ×ˢ (univ:Set ℂ) := by
    refine ⟨?_,mem_univ _⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg p) q.1.property.2).trans_lt hp
  have hcont : Continuous (fun q : unitInterval × ℂ=>Ψ ((q.1:ℝ) • p,q.2)) :=
    hjoint.continuousOn.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd) hmap
  have hfixed (v : TripleParameters) (t : ℂ) (hρt : t∉tsupport ρ) (hηt : t∉tsupport η) :
      triplePatch e d ρ η v t=d t := by
    apply e.patchMap_eq_self
    rw [image_eq_zero_of_notMem_tsupport hρt,image_eq_zero_of_notMem_tsupport hηt,
      zero_smul,zero_smul,sub_zero,sub_zero]
  refine ⟨hjoint.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun t=>⟨by simpa only [mem_ball,dist_zero_right] using hp,mem_univ t⟩),
    tsupport ρ∪tsupport η,hρc.union hηc,union_subset hρU hηU,?_,⟨_,hcont⟩,?_,?_⟩
  · intro t ht
    filter_upwards [((isClosed_tsupport ρ).union (isClosed_tsupport η)).isOpen_compl.mem_nhds ht] with s hs
    exact hfixed p s (fun h=>hs (Or.inl h)) (fun h=>hs (Or.inr h))
  · intro t
    constructor
    · change triplePatch e d ρ η ((0:ℝ) • p) t=d t
      apply e.patchMap_eq_self
      simp only [zero_smul,Pi.zero_apply,smul_zero,sub_zero]
    · change triplePatch e d ρ η ((1:ℝ) • p) t=triplePatch e d ρ η p t
      rw [one_smul]
  · intro t s hs
    exact hfixed ((t:ℝ) • p) s (fun h=>hs (hρU h)) (fun h=>hs (hηU h))
end Poincare4D.ActualLocalTripleExclusion
