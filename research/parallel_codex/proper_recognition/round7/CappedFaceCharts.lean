import ControlledRegularEnds
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts

/-! Adapted ambient smooth charts for the ACTUAL frontier at each native face.
Tangential regularity forces the joint map (f,height) to be a submersion.
The charts flatten the actual frontier to a hyperplane cut by a half-space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology Filter Function Manifold ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- Tangential regularity on a full face gives joint ambient submersion of
(f,height). This is the actual differential condition for charts at the faces. -/
theorem joint_height_mfderiv_surjective (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f)
    (p : P) (t : ℝ)
    (hne : mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,t)) p ≠ 0) :
    Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ × ℝ)
      (fun z => (f z,z.2)) (p,t)) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))
  let A : (Euclidean4 × ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ,ℝ) f (p,t)
  let a : Euclidean4 →L[ℝ] ℝ := mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,t)) p
  have hfaceder : mfderiv (𝓘(ℝ,Euclidean4)) I (fun y : P => (y,t)) p =
      (ContinuousLinearMap.id ℝ Euclidean4).prod (0 : Euclidean4 →L[ℝ] ℝ) := by
    exact ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const t p)).mfderiv
  have hchain : a = A.comp ((ContinuousLinearMap.id ℝ Euclidean4).prod (0 : Euclidean4 →L[ℝ] ℝ)) := by
    have h := mfderiv_comp p ((hf (p,t)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    simp only [id_eq] at h
    rw [hfaceder] at h
    exact h
  have hah (v : Euclidean4) : a v = A (v,0) := by
    rw [hchain]
    rfl
  have has : Surjective a := by
    apply (LinearMap.surjective (f := a.toLinearMap))
    intro hz
    apply hne
    ext v
    exact congrArg (fun L : Euclidean4 →ₗ[ℝ] ℝ => L v) hz
  have hd : mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun z => (f z,z.2)) (p,t) =
      A.prod (ContinuousLinearMap.snd ℝ Euclidean4 ℝ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    erw [mfderiv_prodMk ((hf (p,t)).mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_snd]
    rfl

  have hsur : Surjective (A.prod (ContinuousLinearMap.snd ℝ Euclidean4 ℝ)) := by
    intro q
    obtain ⟨v,hv⟩ := has (q.1 - A (0,q.2))
    refine ⟨(v,q.2),Prod.ext ?_ rfl⟩
    change A (v,q.2) = q.1
    have he : (v,q.2) = (v,0) + (0,q.2) := by ext <;> simp
    rw [he,map_add,← hah,hv]
    ring
  intro q
  obtain ⟨v,hv⟩ := hsur q
  exact ⟨v,(congrArg (fun L : (Euclidean4 × ℝ) →L[ℝ] (ℝ × ℝ) => L v) hd).trans hv⟩

/-- Actual smooth coordinates recording f and height simultaneously. The
remaining kernel coordinates vanish at the specified face point. -/
theorem exists_level_height_chart (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f)
    (p : P) (t : ℝ)
    (hne : mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,t)) p ≠ 0) :
    ∃ Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
        𝓘(ℝ,(ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞,
      (p,t) ∈ Φ.source ∧ (∀ z ∈ Φ.source, (Φ z).1 = (f z,z.2)) ∧ (Φ (p,t)).2 = 0 := by
  have h := DifferentialGeometry.Manifold.RegularLevel.exists_interior_submersion_coordinates
    (E' := Euclidean4 × ℝ) (I := (𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
    (Q' := ℝ × ℝ) (Q := fun z : P × ℝ => (f z,z.2))
    (hf.prodMk_space contMDiff_snd) BoundarylessManifold.isInteriorPoint
    (joint_height_mfderiv_surjective f hf p t hne)
  exact h

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem mem_range_ambient (U : TopologicalSpace.Opens P) (z : P × ℝ) :
    z ∈ range (ambientInclusion U) ↔
      0 ≤ z.2 ∧ z.2 ≤ 1 ∧ (z.2 < 1 ∨ z.1 ∈ U) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val.2.property.1,w.val.2.property.2,w.property⟩
  · rintro ⟨h0,h1,hU⟩
    exact ⟨⟨(z.1,⟨z.2,h0,h1⟩),hU⟩,rfl⟩

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem height_chart_level_image (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ)
    (Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      𝓘(ℝ,((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ))) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞)
    (hΦ : ∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2)) (σ : ℝ → Prop)
    (hcap : ∀ y ∈ Φ.source, y ∈ range (ambientInclusion U) ↔ σ y.2) :
    Φ '' (Φ.source ∩ ambientInclusion U '' {w | f (ambientInclusion U w) = r}) =
      Φ.target ∩ {q | q.1.1 = r ∧ σ q.1.2} := by
  ext q
  constructor
  · rintro ⟨y,⟨hy,⟨w,hw,he⟩⟩,rfl⟩
    have hf : f y = r := by change f (ambientInclusion U w) = r at hw; rwa [he] at hw
    refine ⟨Φ.map_source hy,?_,?_⟩
    · exact (congrArg Prod.fst (hΦ y hy)).trans hf
    · rw [congrArg Prod.snd (hΦ y hy)]
      exact (hcap y hy).mp ⟨w,he⟩
  · rintro ⟨hq,hf,hσ⟩
    have hy := Φ.map_target hq
    have he0 := hΦ (Φ.symm q) hy
    have he : q.1 = (f (Φ.symm q),(Φ.symm q).2) :=
      (congrArg Prod.fst (Φ.right_inv hq)).symm.trans he0
    have hfy : f (Φ.symm q) = r := (congrArg Prod.fst he).symm.trans hf
    have hs : σ (Φ.symm q).2 := by rw [← congrArg Prod.snd he]; exact hσ
    obtain ⟨w,hw⟩ := (hcap (Φ.symm q) hy).mpr hs
    refine ⟨Φ.symm q,⟨hy,⟨w,?_,hw⟩⟩,Φ.right_inv hq⟩
    change f (ambientInclusion U w) = r
    rw [hw]
    exact hfy

/-- An adapted ambient smooth chart at the actual bottom frontier point.
The exact image equation identifies the entire local frontier with a
hyperplane cut by the native lower half-space. -/
theorem exists_bottom_frontier_chart (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)
    (p : P) (hp : f (p,0) = r) :
    ∃ Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      𝓘(ℝ,((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ))) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞,
      (p,0) ∈ Φ.source ∧
      (∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2)) ∧
      (∀ y ∈ Φ.source, y ∈ {y : P × ℝ | y.2 < 1}) ∧
      Φ '' (Φ.source ∩ ambientInclusion U '' frontier {w | r ≤ f (ambientInclusion U w)}) =
        Φ.target ∩ {q | q.1.1 = r ∧ 0 ≤ q.1.2} := by
  obtain ⟨θ,hpθ,hθ,_⟩ := exists_level_height_chart f hf p 0 (h0 p hp)
  let V : Set (P × ℝ) := {y : P × ℝ | y.2 < 1}
  have hV : IsOpen V := isOpen_lt continuous_snd continuous_const
  let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict θ V hV
  have hΦ : ∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2) := fun y hy => hθ y hy.1
  refine ⟨Φ,⟨hpθ,by norm_num [V]⟩,hΦ,fun _ hy => hy.2,?_⟩
  rw [(capped_regular_frontier_formulas U f hf.continuous r ha h0 h1).2.2]
  apply height_chart_level_image U f r Φ hΦ (fun t => 0 ≤ t)
  intro y hy
  rw [mem_range_ambient U y]
  exact ⟨fun h => h.1,fun h => ⟨h,hy.2.le,Or.inl hy.2⟩⟩

/-- An adapted ambient smooth chart at the actual top frontier point.
The exact image equation identifies the entire local frontier with a
hyperplane cut by the native upper half-space. -/
theorem exists_top_frontier_chart (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)
    (p : U) (hp : f (p.val,1) = r) :
    ∃ Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      𝓘(ℝ,((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ))) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞,
      (p.val,1) ∈ Φ.source ∧
      (∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2)) ∧
      (∀ y ∈ Φ.source, y ∈ {y : P × ℝ | y.1 ∈ U ∧ 0 < y.2}) ∧
      Φ '' (Φ.source ∩ ambientInclusion U '' frontier {w | r ≤ f (ambientInclusion U w)}) =
        Φ.target ∩ {q | q.1.1 = r ∧ q.1.2 ≤ 1} := by
  obtain ⟨θ,hpθ,hθ,_⟩ := exists_level_height_chart f hf p.val 1 (h1 p.val hp)
  let V : Set (P × ℝ) := {y : P × ℝ | y.1 ∈ U ∧ 0 < y.2}
  have hV : IsOpen V := (U.isOpen.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict θ V hV
  have hΦ : ∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2) := fun y hy => hθ y hy.1
  refine ⟨Φ,⟨hpθ,⟨p.property,by norm_num⟩⟩,hΦ,fun _ hy => hy.2,?_⟩
  rw [(capped_regular_frontier_formulas U f hf.continuous r ha h0 h1).2.2]
  apply height_chart_level_image U f r Φ hΦ (fun t => t ≤ 1)
  intro y hy
  rw [mem_range_ambient U y]
  exact ⟨fun h => h.2.1,fun h => ⟨hy.2.2.le,h,Or.inr hy.2.1⟩⟩

end Poincare4D.RegularProperEnds
