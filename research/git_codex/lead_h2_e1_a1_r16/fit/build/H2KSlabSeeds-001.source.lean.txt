import H2KSlabGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J H2R5 A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem slab_pocket (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    ∃ x ∈ interior (slabTriad O i j).carrier,
      x ∉ (slabTriad O i j).boundary ∧ slabHeight O i j x = 1/2 := by
  let A := baseFor O i j
  let K := boundaryCollar U
  let d := shortDepth O i
  have hpos : 0 < (d:ℝ) := shortDepth_pos O i
  have hle : (d:ℝ) < 2 := by change 2*squeezeScale O i < 2; linarith [squeezeScale_le O i]
  let a : WidthTwo := ⟨(d:ℝ)/2,⟨by linarith,by linarith⟩⟩
  let S := interior A ×ˢ Ioo collarZero d
  have hS : IsOpen (K.map '' S) :=
    collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo)
      (fun z hz => lt_trans (show (z.2:ℝ) < (d:ℝ) from hz.2.2) hle)
  have hsub : K.map '' S ⊆ (slabTriad O i j).carrier :=
    image_mono (fun _ hx => ⟨interior_subset hx.1,Ioo_subset_Icc_self hx.2⟩)
  obtain ⟨p,hp⟩ := baseFor_resident O i j
  let x := K.map (p,a)
  have h₀ : collarZero < a := by change 0 < (d:ℝ)/2; positivity
  have h₁ : a < d := by change (d:ℝ)/2 < d; linarith
  have hxI : x ∈ interior (slabTriad O i j).carrier :=
    (interior_maximal hsub hS) (mem_image_of_mem _ (show (p,a) ∈ S from ⟨hp,h₀,h₁⟩))
  refine ⟨x,hxI,?_,?_⟩
  · intro hx
    rw [(slabTriad O i j).boundary_eq] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨q,hq,he⟩ := hx
      have h := K.embedding.injective (show K.map q = K.map (p,a) from he)
      have e : a = collarZero := (congrArg Prod.snd h).symm.trans hq.2
      exact (ne_of_gt h₀) e
    · obtain ⟨q,hq,he⟩ := hx
      have h := K.embedding.injective (show K.map q = K.map (p,a) from he)
      have heq : q.1 = p := congrArg Prod.fst h
      have hqf : q.1 ∈ frontier A := hq.1
      have eh : p ∈ frontier A := heq ▸ hqf
      exact eh.2 hp
    · obtain ⟨q,hq,he⟩ := hx
      have h := K.embedding.injective (show K.map q = K.map (p,a) from he)
      have e : a = d := (congrArg Prod.snd h).symm.trans hq.2
      exact h₁.ne e
  · change slabHeight O i j (K.map (p,a)) = 1/2
    rw [slabHeight_read O i j (interior_subset hp)]
    change ((d:ℝ)/2)/(d:ℝ) = 1/2
    field_simp

theorem slab_boundary_in_carrier (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    (slabTriad O i j).boundary ⊆ (slabTriad O i j).carrier := by
  let S := slabTriad O i j
  rw [S.boundary_eq]
  exact union_subset (union_subset S.lower_in S.side_in) S.upper_in

/-- The actual frozen collar line on a slab. The same horizontal base is
kept throughout the closed endpoint-height interval. -/
def slabLine (O : AnchoredOutput seed) (i : ℕ) (p : P ⊕ U) (a : WidthTwo) (t : ℝ) : W U :=
  (boundaryCollar U).map (p,projIcc 0 2 (by norm_num)
    ((a:ℝ)-(shortDepth O i:ℝ)*t))

theorem slabLine_continuous (O : AnchoredOutput seed) (i : ℕ) (p : P ⊕ U) (a : WidthTwo) :
    Continuous (slabLine O i p a) :=
  (boundaryCollar U).map.continuous.comp (continuous_const.prodMk
    (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_id))))

theorem slabLine_height {O : AnchoredOutput seed} {i : ℕ} {j : SlabRole}
    {p : P ⊕ U} (hp : p ∈ baseFor O i j) (a : WidthTwo) {t : ℝ}
    (ht : t ∈ Icc ((a:ℝ)/(shortDepth O i:ℝ)-1) ((a:ℝ)/(shortDepth O i:ℝ))) :
    slabLine O i p a t ∈ (slabTriad O i j).carrier ∧
      slabHeight O i j (slabLine O i p a t) = (a:ℝ)/(shortDepth O i:ℝ)-t := by
  let d := (shortDepth O i:ℝ)
  have hd : 0 < d := shortDepth_pos O i
  have he : ((a:ℝ)/d)*d = a := div_mul_cancel₀ _ hd.ne'
  have h₁ := mul_le_mul_of_nonneg_right ht.1 hd.le
  have h₂ := mul_le_mul_of_nonneg_right ht.2 hd.le
  rw [he] at h₂
  rw [sub_mul,he,one_mul] at h₁
  have hh : (a:ℝ)-d*t ∈ Icc (0:ℝ) d := ⟨by nlinarith,by nlinarith⟩
  let z : WidthTwo := projIcc 0 2 (by norm_num) ((a:ℝ)-d*t)
  have hz : (z:ℝ) = (a:ℝ)-d*t :=
    congrArg Subtype.val (projIcc_of_mem (by norm_num) ⟨hh.1,hh.2.trans (shortDepth O i).property.2⟩)
  have hs : z ∈ Icc collarZero (shortDepth O i) := ⟨by change 0 ≤ (z:ℝ); rw [hz]; exact hh.1,
    by change (z:ℝ) ≤ d; rw [hz]; exact hh.2⟩
  refine ⟨⟨(p,z),⟨hp,hs⟩,rfl⟩,?_⟩
  change slabHeight O i j ((boundaryCollar U).map (p,z)) = _
  rw [slabHeight_read O i j hp,hz]
  change ((a:ℝ)-d*t)/d = (a:ℝ)/d-t
  field_simp

end Poincare4D.H2K
