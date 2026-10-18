import CriticalDescentObstruction
import CappedSlabHandles

/-! Complete inward product half-handles in the literal capped W.
Their thickness is obtained by compactness, not a target-containment premise. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperMorseSlabCrossing
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts

variable {P K : Type*} [TopologicalSpace P] [TopologicalSpace K] (U : Opens P)

/-- The actual bottom inward ray, compressed uniformly below the missing top. -/
def bottomRay (h : K→P) (q : K×unitInterval) : CappedCylinder (U:Set P) :=
  ⟨(h q.1,⟨(q.2:ℝ)/2,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩),
    Or.inl (by change (q.2:ℝ)/2<1; linarith [q.2.property.2])⟩

def topRay (h : K→U) (q : K×unitInterval) : CappedCylinder (U:Set P) :=
  ⟨((h q.1).val,⟨1-(q.2:ℝ)/2,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩),
    Or.inr (h q.1).property⟩

private theorem continuous_bottomRay {h : K→P} (hh : Continuous h) :
    Continuous (bottomRay U h) := by unfold bottomRay;fun_prop
private theorem continuous_topRay {h : K→U} (hh : Continuous h) :
    Continuous (topRay U h) := by unfold topRay;fun_prop

private def scaleTime (e : unitInterval) (t : unitInterval) : unitInterval :=
  ⟨(e:ℝ)*(t:ℝ),⟨mul_nonneg e.property.1 t.property.1,by
    nlinarith [e.property.1,e.property.2,t.property.1,t.property.2]⟩⟩

/-- The entire product uses the same closed base handle and normal time. -/
def bottomHalf (h : K→P) (e : unitInterval) (q : K×unitInterval) :
    CappedCylinder (U:Set P) := bottomRay U h (q.1,scaleTime e q.2)
def topHalf (h : K→U) (e : unitInterval) (q : K×unitInterval) :
    CappedCylinder (U:Set P) := topRay U h (q.1,scaleTime e q.2)

private theorem compact_uniform_time [CompactSpace K] {X : Type*} [TopologicalSpace X]
    (F : K×unitInterval→X) (hF : Continuous F) (O : Set X) (hO : IsOpen O)
    (hzero : ∀q,F (q,0)∈O) :
    ∃e : unitInterval,0<(e:ℝ) ∧ (e:ℝ)<1 ∧
      ∀q : K×unitInterval,F (q.1,scaleTime e q.2)∈O := by
  have hev : ∀ᶠ t : unitInterval in 𝓝 0,∀q∈(univ:Set K),F (q,t)∈O := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro q _
    exact (hO.preimage (hF.comp (continuous_snd.prodMk continuous_fst))).mem_nhds (hzero q)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
  let e : unitInterval := ⟨min (r/2) (1/2),by
    constructor
    · exact le_min (half_pos hr).le (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have he : 0<(e:ℝ) := lt_min (half_pos hr) (by norm_num)
  refine ⟨e,he,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro q
  apply hball ?_ q.1 (mem_univ _)
  rw [Metric.mem_ball]
  change dist ((e:ℝ)*(q.2:ℝ)) 0<r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg e.property.1 q.2.property.1)]
  have hle : (e:ℝ)≤r/2 := min_le_left _ _
  nlinarith [q.2.property.1,q.2.property.2]

theorem isClosedEmbedding_bottomHalf [CompactSpace K] [T2Space P]
    (h : K→P) (hh : Continuous h) (hi : Injective h)
    (e : unitInterval) (he : 0<(e:ℝ)) : IsClosedEmbedding (bottomHalf U h e) := by
  apply ((continuous_bottomRay U hh).comp (by unfold scaleTime;fun_prop)).isClosedEmbedding
  intro p q hpq
  apply Prod.ext
  · exact hi (congrArg (fun z : CappedCylinder (U:Set P)=>z.val.1) hpq)
  · apply Subtype.ext
    have ht:=congrArg (fun z : CappedCylinder (U:Set P)=>(z.val.2:ℝ)) hpq
    change (e:ℝ)*(p.2:ℝ)/2=(e:ℝ)*(q.2:ℝ)/2 at ht
    nlinarith

theorem isClosedEmbedding_topHalf [CompactSpace K] [T2Space P]
    (h : K→U) (hh : Continuous h) (hi : Injective h)
    (e : unitInterval) (he : 0<(e:ℝ)) : IsClosedEmbedding (topHalf U h e) := by
  apply ((continuous_topRay U hh).comp (by unfold scaleTime;fun_prop)).isClosedEmbedding
  intro p q hpq
  apply Prod.ext
  · apply hi
    exact Subtype.ext (congrArg (fun z : CappedCylinder (U:Set P)=>z.val.1) hpq)
  · apply Subtype.ext
    have ht:=congrArg (fun z : CappedCylinder (U:Set P)=>(z.val.2:ℝ)) hpq
    change 1-(e:ℝ)*(p.2:ℝ)/2=1-(e:ℝ)*(q.2:ℝ)/2 at ht
    nlinarith

/-- Compactness selects a genuine full bottom half-handle in the prescribed
original slab and product-germ neighborhood. -/
theorem exists_bottom_half_handle [CompactSpace K] [T2Space P]
    (h : K→P) (hh : Continuous h) (hi : Injective h)
    (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g) (f₀ : P→ℝ)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hBN : range (bottom (U:Set P))⊆N)
    (hform : EqOn g (fun z=>f₀ z.val.1+(z.val.2:ℝ)) N)
    (a b : ℝ) (hband : ∀q,a<f₀ (h q) ∧ f₀ (h q)<b) :
    ∃e : unitInterval,0<(e:ℝ) ∧ (e:ℝ)<1 ∧
      IsClosedEmbedding (bottomHalf U h e) ∧
      (∀q,bottomHalf U h e q∈N ∧ a<g (bottomHalf U h e q) ∧ g (bottomHalf U h e q)<b) ∧
      (∀q,g (bottomHalf U h e q)=f₀ (h q.1)+(e:ℝ)*(q.2:ℝ)/2) ∧
      (∀q,bottomHalf U h e (q,0)=bottom (U:Set P) (h q)) := by
  have hz (q:K) : bottomRay U h (q,0)∈N := by
    have he : bottomRay U h (q,0)=bottom (U:Set P) (h q) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [bottomRay,bottom]
    rw [he]
    exact hBN ⟨h q,rfl⟩
  have hzband (q:K) : g (bottomRay U h (q,0))∈Ioo a b := by
    rw [hform (hz q)]
    simpa [bottomRay] using hband q
  obtain ⟨e,he,he1,heO⟩ := compact_uniform_time (bottomRay U h)
    (continuous_bottomRay U hh) (N∩g ⁻¹' Ioo a b)
    (hN.inter (isOpen_Ioo.preimage hg)) (fun q=>⟨hz q,hzband q⟩)
  refine ⟨e,he,he1,isClosedEmbedding_bottomHalf U h hh hi e he,heO,?_,?_⟩
  · intro q
    exact hform (heO q).1
  · intro q
    apply Subtype.ext
    simp [bottomHalf,bottomRay,scaleTime,bottom]

theorem exists_top_half_handle [CompactSpace K] [T2Space P]
    (h : K→U) (hh : Continuous h) (hi : Injective h)
    (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g) (f₁ : U→ℝ)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hTN : range (top (U:Set P))⊆N)
    (hform : EqOn g (fun z=>if hp:z.val.1∈U then
      f₁ ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0) N)
    (a b : ℝ) (hband : ∀q,a<f₁ (h q) ∧ f₁ (h q)<b) :
    ∃e : unitInterval,0<(e:ℝ) ∧ (e:ℝ)<1 ∧
      IsClosedEmbedding (topHalf U h e) ∧
      (∀q,topHalf U h e q∈N ∧ a<g (topHalf U h e q) ∧ g (topHalf U h e q)<b) ∧
      (∀q,g (topHalf U h e q)=f₁ (h q.1)+(e:ℝ)*(q.2:ℝ)/2) ∧
      (∀q,topHalf U h e (q,0)=top (U:Set P) (h q)) := by
  have hz (q:K) : topRay U h (q,0)∈N := by
    have he : topRay U h (q,0)=top (U:Set P) (h q) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [topRay,top]
    rw [he]
    exact hTN ⟨h q,rfl⟩
  have hzband (q:K) : g (topRay U h (q,0))∈Ioo a b := by
    rw [hform (hz q)]
    simpa [topRay] using hband q
  obtain ⟨e,he,he1,heO⟩ := compact_uniform_time (topRay U h)
    (continuous_topRay U hh) (N∩g ⁻¹' Ioo a b)
    (hN.inter (isOpen_Ioo.preimage hg)) (fun q=>⟨hz q,hzband q⟩)
  refine ⟨e,he,he1,isClosedEmbedding_topHalf U h hh hi e he,heO,?_,?_⟩
  · intro q
    change g (topRay U h (q.1,scaleTime e q.2))=_
    rw [hform (heO q).1]
    change (if hp:(h q.1).val∈U then
      f₁ ⟨(h q.1).val,hp⟩+(1-(1-(e:ℝ)*(q.2:ℝ)/2)) else 0)=_
    rw [dite_eq_left (h q.1).property]
    ring
  · intro q
    apply Subtype.ext
    simp [topHalf,topRay,scaleTime,top]

omit [TopologicalSpace K] in
theorem disjoint_bottom_halves {L : Type*} [TopologicalSpace L]
    (h : K→P) (h' : L→P) (e e' : unitInterval) (hd : Disjoint (range h) (range h')) :
    Disjoint (range (bottomHalf U h e)) (range (bottomHalf U h' e')) := by
  apply disjoint_left.mpr
  rintro x ⟨p,rfl⟩ ⟨q,he⟩
  exact disjoint_left.mp hd ⟨p.1,rfl⟩
    ⟨q.1,congrArg (fun z : CappedCylinder (U:Set P)=>z.val.1) he⟩

omit [TopologicalSpace K] in
theorem disjoint_top_halves {L : Type*} [TopologicalSpace L]
    (h : K→U) (h' : L→U) (e e' : unitInterval) (hd : Disjoint (range h) (range h')) :
    Disjoint (range (topHalf U h e)) (range (topHalf U h' e')) := by
  apply disjoint_left.mpr
  rintro x ⟨p,rfl⟩ ⟨q,he⟩
  exact disjoint_left.mp hd ⟨p.1,rfl⟩
    ⟨q.1,Subtype.ext (congrArg (fun z : CappedCylinder (U:Set P)=>z.val.1) he)⟩

omit [TopologicalSpace K] in
theorem disjoint_opposite_halves {L : Type*} [TopologicalSpace L]
    (h : K→P) (h' : L→U) (e e' : unitInterval)
    (he : (e:ℝ)<1) (he' : (e':ℝ)<1) :
    Disjoint (range (bottomHalf U h e)) (range (topHalf U h' e')) := by
  apply disjoint_left.mpr
  rintro x ⟨p,rfl⟩ ⟨q,hq⟩
  have ht:=congrArg (fun z : CappedCylinder (U:Set P)=>(z.val.2:ℝ)) hq
  change 1-(e':ℝ)*(q.2:ℝ)/2=(e:ℝ)*(p.2:ℝ)/2 at ht
  have hp : (e:ℝ)*(p.2:ℝ)≤(e:ℝ) :=
    mul_le_of_le_one_right e.property.1 p.2.property.2
  have hq' : (e':ℝ)*(q.2:ℝ)≤(e':ℝ) :=
    mul_le_of_le_one_right e'.property.1 q.2.property.2
  linarith
end Poincare4D.ProperMorseSlabCrossing
