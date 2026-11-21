import I3CExchangeSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure HalfArcAttachment (X D : Set (W U)) (s : Side) where
  chart : unitInterval ≃ₜ D
  side : D ⊆ sideSet U s
  endpoints : ∀ t : unitInterval, (chart t).val ∈ X ↔ t = 0 ∨ t = 1

def HalfArcAttachment.left {X D : Set (W U)} {s : Side} (A : HalfArcAttachment X D s) : X :=
  ⟨(A.chart 0).val,(A.endpoints 0).mpr (Or.inl rfl)⟩

def HalfArcAttachment.right {X D : Set (W U)} {s : Side} (A : HalfArcAttachment X D s) : X :=
  ⟨(A.chart 1).val,(A.endpoints 1).mpr (Or.inr rfl)⟩

/-- The exact flat arc of an outward boundary cut attaches only at its
two endpoints. This conclusion depends only on its prescribed image. -/
theorem outward_half_cut_has_attached_arc {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E)
    (hOut : ∀ t ∈ Ioo C.a C.d, (E.boundary C.i).upper t ∉ X)
    (M : HalfExchange B N)
    (hSide : M.side = (E.presentation.mark C.i).side)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d) :
    M.mode = .attach ∧ Nonempty (HalfArcAttachment X M.site.disk M.side) := by
  let L : ℝ := C.d - C.a
  have hL : 0 < L := sub_pos.mpr C.ordered
  let u (t : unitInterval) : ℝ := C.a + L * t.val
  let f := (E.boundary C.i).upper ∘ u
  have hu (t : unitInterval) : u t ∈ Icc C.a C.d := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hL.le t.property.1)
    · have h := mul_le_mul_of_nonneg_left t.property.2 hL.le
      dsimp [u,L] at *
      linarith
  have hf : Continuous f := (E.boundary C.i).upper_smooth.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
  have huI : Injective u := by
    intro p q h
    apply Subtype.ext
    exact (mul_left_cancel₀ hL.ne' (add_left_cancel h))
  have hfI : Injective f := fun p q he =>
    huI ((E.boundary C.i).upper_inj (C.interval (hu p)) (C.interval (hu q)) he)
  have hRange : range f = M.site.disk := by
    rw [hDisk]
    apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨u t,hu t,rfl⟩
    · rintro _ ⟨v,hv,rfl⟩
      let t : unitInterval := ⟨(v-C.a)/L,
        ⟨div_nonneg (sub_nonneg.mpr hv.1) hL.le,(div_le_one₀ hL).mpr (sub_le_sub_right hv.2 _)⟩⟩
      refine ⟨t,congrArg (E.boundary C.i).upper ?_⟩
      change C.a + L * ((v-C.a)/L) = v
      field_simp [hL.ne']
      ring
  let f' (t : unitInterval) : M.site.disk := ⟨f t,hRange ▸ mem_range_self t⟩
  have hf' : Continuous f' := hf.subtype_mk _
  have hb : Bijective f' :=
    ⟨fun x y he => hfI (congrArg Subtype.val he),fun z => by
      have hz : z.val ∈ range f := by rw [hRange]; exact z.property
      obtain ⟨t,ht⟩ := hz
      exact ⟨t,Subtype.ext ht⟩⟩
  let e' := Equiv.ofBijective f' hb
  let e : unitInterval ≃ₜ M.site.disk :=
    { toEquiv := e', continuous_toFun := hf', continuous_invFun := by
        apply continuous_iff_isClosed.mpr
        intro K hK
        have hSet : e'.symm ⁻¹' K = f' '' K := by
          ext z
          constructor
          · intro hz
            exact ⟨e'.symm z,hz,e'.apply_symm_apply z⟩
          · rintro ⟨t,ht,rfl⟩
            change e'.symm (e' t) ∈ K
            simpa only [e'.symm_apply_apply] using ht
        change IsClosed (e'.symm ⁻¹' K)
        rw [hSet]
        exact (hK.isCompact.image hf').isClosed }
  have hc (t : unitInterval) : (e t).val = f t := rfl
  have hu0 : u 0 = C.a := by simp [u]
  have hu1 : u 1 = C.d := by simp [u,L]
  have hMem (t : unitInterval) : f t ∈ X ↔ t = 0 ∨ t = 1 := by
    constructor
    · intro ht
      by_contra! h
      have h₀ : 0 < t.val := t.property.1.lt_of_ne' (fun hz => h.1 (Subtype.ext hz))
      have h₁ : t.val < 1 := t.property.2.lt_of_ne (fun hz => h.2 (Subtype.ext hz))
      have hs : u t ∈ Ioo C.a C.d := by
        constructor
        · exact lt_add_of_pos_right _ (mul_pos hL h₀)
        · have h' := mul_lt_mul_of_pos_left h₁ hL
          dsimp [u,L] at *
          linarith
      exact hOut _ hs ht
    · rintro (rfl | rfl)
      · have hLevel : N.ρ (f 0) = N.c := by
          change N.ρ ((E.boundary C.i).upper (u 0)) = N.c
          rw [hu0,C.a_level]
        exact (neat_isClosed N).frontier_subset (by rw [neat_frontier_eq N]; exact hLevel)
      · have hLevel : N.ρ (f 1) = N.c := by
          change N.ρ ((E.boundary C.i).upper (u 1)) = N.c
          rw [hu1,C.d_level]
        exact (neat_isClosed N).frontier_subset (by rw [neat_frontier_eq N]; exact hLevel)
  have hOn : M.site.disk ⊆ sideSet U M.side := by
    rw [hSide,hDisk]
    rintro _ ⟨v,hv,rfl⟩
    exact (E.boundary C.i).upper_side (C.interval hv)
  refine ⟨?_,⟨⟨e,hOn,fun t => by rw [hc]; exact hMem t⟩⟩⟩
  let t : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  let x := f t
  have hx : x ∈ M.site.disk := hRange ▸ mem_range_self t
  have hxX : x ∉ X := fun h => by
    have ht := (hMem t).mp h
    rcases ht with ht | ht
    · have hh := congrArg Subtype.val ht
      norm_num [t] at hh
    · have hh := congrArg Subtype.val ht
      norm_num [t] at hh
  obtain ⟨z,hz,he⟩ := hx
  have hCoreOut : M.site.core z ∉ X := fun h => hxX (he ▸ h)
  have hNotAttach : z ∉ attachArc M.site.placement M.site.k := by
    intro ha
    exact hCoreOut ((neat_isClosed N).frontier_subset (M.site.attaching (mem_image_of_mem _ ha)))
  have hCore := M.site.side (mem_image_of_mem M.site.core ⟨hz,hNotAttach⟩)
  cases hm : M.mode
  · rfl
  · exact False.elim (hCoreOut (interior_subset (by simpa only [hm,coreSide] using hCore)))

end Poincare4D.H1.Handle.I3U
