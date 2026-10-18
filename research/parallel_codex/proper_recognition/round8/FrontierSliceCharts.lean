import CappedFaceCharts

/-! Slice charts for the actual capped frontier image in the boundaryless
ambient P × ℝ. The three cases use ambient and BOTH tangential regularities. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Function Topology ProperCobordism DifferentialGeometry.Manifold.RegularLevel
open scoped Manifold ContDiff
universe u
variable {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- The exact ambient image of the relative frontier, written without an atlas. -/
def FrontierImage (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ)
    (z : P × ℝ) : Prop :=
  z ∈ range (ambientInclusion U) ∧ f z = r

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem range_ambient_iff (U : TopologicalSpace.Opens P) (z : P × ℝ) :
    z ∈ range (ambientInclusion U) ↔
      0 ≤ z.2 ∧ z.2 ≤ 1 ∧ (z.2 < 1 ∨ z.1 ∈ U) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val.2.property.1,w.val.2.property.2,w.property⟩
  · rintro ⟨h0,h1,hU⟩
    exact ⟨⟨(z.1,⟨z.2,h0,h1⟩),hU⟩,rfl⟩

private theorem nonzero_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] ℝ} (h : A ≠ 0) : Surjective A := by
  apply LinearMap.surjective (f := A.toLinearMap)
  intro hz
  apply h
  ext v
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => L v) hz

set_option backward.isDefEq.respectTransparency false in
/-- At EVERY actual frontier point construct the exact half-space slice chart,
including its genuine boundary test. The ambient dimension is 5, slice 4. -/
theorem exists_frontier_slice_chart
    (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)
    (z : P × ℝ) (hz : FrontierImage U f r z) :
    ∃ p : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
        ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (P × ℝ) (EuclideanHalfSpace 4 × ℝ) ∞ × ℝ,
      0 ≤ p.2 ∧ z ∈ p.1.source ∧
      (∀ y ∈ p.1.source, FrontierImage U f r y ↔
        ((p.1 y).2 = 0 ∧ p.2 ≤ (p.1 y).1.1 0)) ∧
      ((p.1 z).1.1 0 = p.2 ↔ z.2 = 0 ∨ z.2 = 1) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))
  let Ψ : P × ℝ → ℝ := fun y => f y - r
  have hΨ : ContMDiff I 𝓘(ℝ,ℝ) ∞ Ψ := hf.sub contMDiff_const
  have hder (y : P × ℝ) : mfderiv I 𝓘(ℝ,ℝ) Ψ y = mfderiv I 𝓘(ℝ,ℝ) f y := by
    dsimp only [Ψ]
    erw [mfderiv_sub ((hf y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const,sub_zero]
  have hdim : Module.finrank ℝ (Euclidean4 × ℝ) = 3+1+Module.finrank ℝ ℝ := by
    simp [Module.finrank_prod,Euclidean4]
  have hzC := (range_ambient_iff U z).mp hz.1
  by_cases hz0 : z.2 = 0
  · have hzpair : z = (z.1,0) := Prod.ext rfl hz0
    have hj := joint_height_mfderiv_surjective f hf z.1 0 (h0 z.1 (by rw [← hzpair]; exact hz.2))
    have hj' : Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (Ψ y,y.2)) z) := by
      have he : (fun y : P × ℝ => (Ψ y,y.2)) =
          (fun y : P × ℝ => (f y,y.2)) - fun _ => (r,0) := by funext y; simp [Ψ]
      erw [he,mfderiv_sub ((hf.prodMk_space contMDiff_snd z).mdifferentiableAt (by simp)) mdifferentiableAt_const,mfderiv_const,sub_zero]
      rw [hzpair]; exact hj
    obtain ⟨Φ,hzΦ,he,hΦ⟩ := exists_sliceChart_of_zero hdim hΨ
      (contMDiff_snd : ContMDiff I 𝓘(ℝ,ℝ) ∞ Prod.snd)
      BoundarylessManifold.isInteriorPoint hz0 hj'
    let V : Set (P × ℝ) := {y | y.2 < 1}
    have hV : IsOpen V := isOpen_lt continuous_snd continuous_const
    let θ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ V hV
    refine ⟨(θ,1),by norm_num,⟨hzΦ,by simp [V,hz0]⟩,?_,?_⟩
    · intro y hy
      change FrontierImage U f r y ↔ ((Φ y).2 = 0 ∧ (1:ℝ) ≤ (Φ y).1.1 0)
      rw [← hΦ y hy.1]
      change (y ∈ range (ambientInclusion U) ∧ f y = r) ↔ (f y-r=0 ∧ 0≤y.2)
      rw [range_ambient_iff]
      have ht : y.2 < 1 := hy.2
      constructor
      · intro h; exact ⟨sub_eq_zero.mpr h.2,h.1.1⟩
      · intro h; exact ⟨⟨h.2,ht.le,Or.inl ht⟩,sub_eq_zero.mp h.1⟩
    · exact iff_of_true he (Or.inl hz0)
  by_cases hz1 : z.2 = 1
  · have hzpair : z = (z.1,1) := Prod.ext rfl hz1
    have hj := joint_height_mfderiv_surjective f hf z.1 1 (h1 z.1 (by rw [← hzpair]; exact hz.2))
    let B : P × ℝ → ℝ := fun y => 1-y.2
    have hB : ContMDiff I 𝓘(ℝ,ℝ) ∞ B := contMDiff_const.sub contMDiff_snd
    have hj' : Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (Ψ y,B y)) z) := by
      have hmap : (fun y : P × ℝ => (Ψ y,B y)) =
          (fun q : ℝ × ℝ => (q.1-r,1-q.2)) ∘ (fun y => (f y,y.2)) := rfl
      have haff : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1-r,1-q.2)) := by fun_prop
      have hd : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ)
          (fun q : ℝ × ℝ => (q.1-r,1-q.2)) (f z,z.2) =
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
        rw [mfderiv_eq_fderiv]
        exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := (f z,z.2))).sub_const r).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (f z,z.2))).const_sub (1:ℝ))).fderiv
      erw [hmap,mfderiv_comp z (haff.contMDiff.mdifferentiableAt (by simp))
        ((hf.prodMk_space contMDiff_snd z).mdifferentiableAt (by simp)),hd]
      · have hjz : Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,y.2)) z) := by rw [hzpair]; exact hj
        intro q
        obtain ⟨v,hv⟩ := hjz (q.1,-q.2)
        refine ⟨v,?_⟩
        change ((mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,y.2)) z v).1,
          -(mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,y.2)) z v).2) = q
        rw [hv]
        simp

    obtain ⟨Φ,hzΦ,he,hΦ⟩ := exists_sliceChart_of_zero hdim hΨ hB
      BoundarylessManifold.isInteriorPoint (by simp [B,hz1]) hj'
    let V : Set (P × ℝ) := {y | y.1 ∈ U ∧ 0 < y.2}
    have hV : IsOpen V := (U.isOpen.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have hzU : z.1 ∈ U := hzC.2.2.resolve_left (by simp [hz1])
    let θ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ V hV
    refine ⟨(θ,1),by norm_num,⟨hzΦ,hzU,by simp [hz1]⟩,?_,?_⟩
    · intro y hy
      change FrontierImage U f r y ↔ ((Φ y).2 = 0 ∧ (1:ℝ) ≤ (Φ y).1.1 0)
      rw [← hΦ y hy.1]
      change (y ∈ range (ambientInclusion U) ∧ f y = r) ↔ (f y-r=0 ∧ 0≤1-y.2)
      rw [range_ambient_iff]
      have ht : y.1 ∈ U ∧ 0 < y.2 := hy.2
      constructor
      · intro h; exact ⟨sub_eq_zero.mpr h.2,sub_nonneg.mpr h.1.2.1⟩
      · intro h; exact ⟨⟨ht.2.le,sub_nonneg.mp h.2,Or.inr ht.1⟩,sub_eq_zero.mp h.1⟩
    · exact iff_of_true he (Or.inr hz1)
  · have hj : Surjective (mfderiv I 𝓘(ℝ,ℝ) Ψ z) := by rw [hder]; exact nonzero_surjective (E := Euclidean4 × ℝ) (ha z hz.2)
    obtain ⟨Φ,hzΦ,hpos,hΦ⟩ := exists_sliceChart_of_pos hdim hΨ
      (contMDiff_const : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : P × ℝ => (1:ℝ)))
      BoundarylessManifold.isInteriorPoint (by norm_num : (0:ℝ)<1) hj
    let V : Set (P × ℝ) := {y | 0 < y.2 ∧ y.2 < 1}
    have hV : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    let θ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ V hV
    refine ⟨(θ,0),le_rfl,⟨hzΦ,lt_of_le_of_ne hzC.1 (Ne.symm hz0),lt_of_le_of_ne hzC.2.1 hz1⟩,?_,?_⟩
    · intro y hy
      change FrontierImage U f r y ↔ ((Φ y).2 = 0 ∧ (0:ℝ) ≤ (Φ y).1.1 0)
      rw [← hΦ y hy.1]
      change (y ∈ range (ambientInclusion U) ∧ f y = r) ↔ (f y-r=0 ∧ (0:ℝ)≤1)
      have ht : 0 < y.2 ∧ y.2 < 1 := hy.2
      constructor
      · intro h; exact ⟨sub_eq_zero.mpr h.2,by norm_num⟩
      · intro h; exact ⟨(range_ambient_iff U y).mpr ⟨ht.1.le,ht.2.le,Or.inl ht.2⟩,sub_eq_zero.mp h.1⟩
    · constructor
      · intro h; exact False.elim (ne_of_gt (hpos z hzΦ) h)
      · exact fun h => False.elim (h.elim hz0 hz1)

end Poincare4D.RegularProperEnds
