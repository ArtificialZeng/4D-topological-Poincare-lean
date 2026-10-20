import ActualWholeHalfhandleSeparation
import ActualFilledRegularTailIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHalfhandleTailAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualWholeCalibratedHalfhandle ActualWholeHalfhandleSeparation
  ActualFilledRegularTailIdentity ActualCompactEndCollar ManifoldArcRealization
  RegularEmbeddedArcTube ActualOriginalNeatTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- The literal original closed retained tail: the same subset of the same
ambient `W` that the original regular stage retains. -/
def Aold (m : ℕ) : Set (CappedCylinder (U:Set P)) := retainedSet R m

/-- The original retained tail is closed because it is the complement of the
interior of the literal filled compactum of the same stage. -/
theorem Aold_closed (m : ℕ) : IsClosed (Aold R m) := by
  rw [Aold, original_retained_eq_compl_interior_filledHull R m]
  exact isOpen_interior.isClosed_compl

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The physical bottom inclusion is injective on the original ambient `P`. -/
theorem bottom_injective : Function.Injective (bottom (U:Set P)) := by
  intro x y h
  have h' := congrArg (fun w : CappedCylinder (U:Set P) => w.val.1) h
  simpa [bottom] using h'

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The physical top inclusion is injective on the original `U`-valued points. -/
theorem top_injective : Function.Injective (top (U:Set P)) := by
  intro x y h
  have h' := congrArg (fun w : CappedCylinder (U:Set P) => w.val.1) h
  apply Subtype.ext
  simpa [top] using h'

/-- The actual single bottom addition: the original closed tail together with
the whole actual image of one bottom whole calibrated half-handle. -/
def AplusB {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (m : ℕ) (F : BottomWholeCalibratedHalfhandle R C H) :
    Set (CappedCylinder (U:Set P)) :=
  Aold R m ∪ range F.map

/-- On the bottom physical end the new whole image meets the zero face exactly
in the actual base range. -/
theorem bottom_preimage_range_map {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) :
    bottom (U:Set P) ⁻¹' range F.map = range F.base.map := by
  apply Subset.antisymm
  · rintro x ⟨q, hq⟩
    have hmem : F.map q ∈ range (bottom (U:Set P)) := by
      rw [hq]
      exact ⟨x, rfl⟩
    have hq2 : (q.2 : ℝ) = 0 := (F.mem_bottom_iff q).mp hmem
    have hqeq : q = (q.1, (0 : unitInterval)) := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      simpa using hq2
    refine ⟨q.1, ?_⟩
    apply bottom_injective (U:=U)
    calc
      bottom (U:Set P) (F.base.map q.1) = F.map (q.1, (0 : unitInterval)) :=
        (F.zero q.1).symm
      _ = F.map q := by rw [← hqeq]
      _ = bottom (U:Set P) x := hq
  · rintro x ⟨z, rfl⟩
    exact ⟨(z, (0 : unitInterval)), F.zero z⟩

/-- A positive-normal point of a bottom whole image is not an old physical
bottom boundary point. -/
theorem positive_normal_not_bottom {D : Set P} {p q : P}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) (hq : 0 < (q.2 : ℝ)) :
    F.map q ∉ range (bottom (U:Set P)) := by
  intro h
  exact hq.ne' ((F.mem_bottom_iff q).mp h)

/-- A bottom whole image never meets the top physical end. -/
theorem top_preimage_range_map {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) :
    top (U:Set P) ⁻¹' range F.map = ∅ := by
  ext x
  exact ⟨fun ⟨q, hq⟩ => F.not_top q ⟨x, hq.symm⟩, by simp⟩

/-- Single-bottom checkpoint: the actual one-handle bottom addition is closed,
its bottom trace is exactly the original bottom trace together with the actual
base range, and its top trace is exactly the original top trace. -/
theorem bottom_single_isClosed_and_traces {D : Set P} {p q : P}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (m : ℕ) (F : BottomWholeCalibratedHalfhandle R C H) :
    IsClosed (AplusB R m F) ∧
      bottom (U:Set P) ⁻¹' AplusB R m F =
        bottom (U:Set P) ⁻¹' Aold R m ∪ range F.base.map ∧
      top (U:Set P) ⁻¹' AplusB R m F = top (U:Set P) ⁻¹' Aold R m := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Aold_closed R m).union F.closed_embedding.isClosed_range
  · rw [AplusB, preimage_union, bottom_preimage_range_map]
  · rw [AplusB, preimage_union, top_preimage_range_map, union_empty]

/-- The actual single top addition: the original closed tail together with the
whole actual image of one top whole calibrated half-handle. -/
def AplusT {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (m : ℕ) (G : TopWholeCalibratedHalfhandle R C H) :
    Set (CappedCylinder (U:Set P)) :=
  Aold R m ∪ range G.map

/-- On the top physical end the new whole image meets the one face exactly in
the actual `U`-valued base range. -/
theorem top_preimage_range_map_top {D : Set U} {p q : U}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (G : TopWholeCalibratedHalfhandle R C H) :
    top (U:Set P) ⁻¹' range G.map = range G.base.map := by
  apply Subset.antisymm
  · rintro x ⟨q, hq⟩
    have hmem : G.map q ∈ range (top (U:Set P)) := by
      rw [hq]
      exact ⟨x, rfl⟩
    have hq2 : (q.2 : ℝ) = 0 := (G.mem_top_iff q).mp hmem
    have hqeq : q = (q.1, (0 : unitInterval)) := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      simpa using hq2
    refine ⟨q.1, ?_⟩
    apply top_injective (U:=U)
    calc
      top (U:Set P) (G.base.map q.1) = G.map (q.1, (0 : unitInterval)) :=
        (G.zero q.1).symm
      _ = G.map q := by rw [← hqeq]
      _ = top (U:Set P) x := hq
  · rintro x ⟨z, rfl⟩
    exact ⟨(z, (0 : unitInterval)), G.zero z⟩

/-- A positive-normal point of a top whole image is not an old physical top
boundary point. -/
theorem positive_normal_not_top {D : Set U} {p q : U}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (G : TopWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain G.base.radius) (hq : 0 < (q.2 : ℝ)) :
    G.map q ∉ range (top (U:Set P)) := by
  intro h
  exact hq.ne' ((G.mem_top_iff q).mp h)

/-- A top whole image never meets the bottom physical end. -/
theorem bottom_preimage_range_map_top {D : Set U} {p q : U}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (G : TopWholeCalibratedHalfhandle R C H) :
    bottom (U:Set P) ⁻¹' range G.map = ∅ := by
  ext x
  exact ⟨fun ⟨q, hq⟩ => G.not_bottom q ⟨x, hq.symm⟩, by simp⟩

/-- Single-top checkpoint: the actual one-handle top addition is closed, its
top trace is exactly the original top trace together with the actual base
range, and its bottom trace is exactly the original bottom trace. -/
theorem top_single_isClosed_and_traces {D : Set U} {p q : U}
    {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (m : ℕ) (G : TopWholeCalibratedHalfhandle R C H) :
    IsClosed (AplusT R m G) ∧
      top (U:Set P) ⁻¹' AplusT R m G =
        top (U:Set P) ⁻¹' Aold R m ∪ range G.base.map ∧
      bottom (U:Set P) ⁻¹' AplusT R m G = bottom (U:Set P) ⁻¹' Aold R m := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Aold_closed R m).union G.closed_embedding.isClosed_range
  · rw [AplusT, preimage_union, top_preimage_range_map_top]
  · rw [AplusT, preimage_union, bottom_preimage_range_map_top, union_empty]

section Finite

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {ab : Ib → ℝ} {atop : Jt → ℝ}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (ab i)
  {x | bottom (U:Set P) x ∈ retained {y | ab i ≤ R.function y}}}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (atop j)
  {x | top (U:Set P) x ∈ retained {y | atop j ≤ R.function y}}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

/-- The actual finite enlarged tail: the original closed tail together with
finitely many whole bottom images and finitely many whole top images. -/
def Aplus (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j)) :
    Set (CappedCylinder (U:Set P)) :=
  Aold R m ∪ (⋃ i, range (Fb i).map) ∪ (⋃ j, range (Ft j).map)

/-- A finite union of actual closed whole images is closed; this is a FINITE
union only. -/
theorem Aplus_closed (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j)) :
    IsClosed (Aplus R m Fb Ft) := by
  unfold Aplus
  apply IsClosed.union
  · apply IsClosed.union
    · exact Aold_closed R m
    · exact isClosed_iUnion_of_finite
        (fun i => (Fb i).closed_embedding.isClosed_range)
  · exact isClosed_iUnion_of_finite
      (fun j => (Ft j).closed_embedding.isClosed_range)

omit [Fintype Ib] [Fintype Jt] in
/-- The exact bottom trace of the finite enlarged tail.  The top whole images
contribute nothing to the bottom physical end. -/
theorem Aplus_bottom_preimage (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j)) :
    bottom (U:Set P) ⁻¹' Aplus R m Fb Ft =
      bottom (U:Set P) ⁻¹' Aold R m ∪ (⋃ i, range (Fb i).base.map) := by
  unfold Aplus
  rw [preimage_union, preimage_union, preimage_iUnion, preimage_iUnion]
  simp_rw [bottom_preimage_range_map, bottom_preimage_range_map_top]
  simp

omit [Fintype Ib] [Fintype Jt] in
/-- The exact top trace of the finite enlarged tail.  The bottom whole images
contribute nothing to the top physical end. -/
theorem Aplus_top_preimage (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j)) :
    top (U:Set P) ⁻¹' Aplus R m Fb Ft =
      top (U:Set P) ⁻¹' Aold R m ∪ (⋃ j, range (Ft j).base.map) := by
  unfold Aplus
  rw [preimage_union, preimage_union, preimage_iUnion, preimage_iUnion]
  simp_rw [top_preimage_range_map, top_preimage_range_map_top]
  simp

omit [Fintype Ib] [Fintype Jt] in
/-- The original closed tail is literally contained in the enlarged tail. -/
theorem Aold_subset_Aplus (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j)) :
    Aold R m ⊆ Aplus R m Fb Ft := by
  intro x hx
  unfold Aplus
  exact Or.inl (Or.inl hx)

omit [Fintype Ib] [Fintype Jt] in
/-- Every whole bottom image is literally contained in the enlarged tail. -/
theorem bottom_range_subset_Aplus (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j))
    (i : Ib) : range (Fb i).map ⊆ Aplus R m Fb Ft := by
  intro x hx
  unfold Aplus
  exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))

omit [Fintype Ib] [Fintype Jt] in
/-- Every whole top image is literally contained in the enlarged tail. -/
theorem top_range_subset_Aplus (m : ℕ)
    (Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i))
    (Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j))
    (j : Jt) : range (Ft j).map ⊆ Aplus R m Fb Ft := by
  intro x hx
  unfold Aplus
  exact Or.inr (mem_iUnion.mpr ⟨j, hx⟩)

end Finite

/-- Actual finite enlarged closed tail from original data only.  The whole
families are chosen internally from the original tubes, collars, saved charts
and signed original-axis derivatives (the DS139 producer).  The resulting
literal subset of the same `W` is closed, has both physical traces exactly,
contains the old tail and every whole image, and its entire whole images are
pairwise disjoint. -/
theorem exists_finite_enlarged_closed_tail
    {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
    {Db : Ib → Set P} {pb qb : Ib → P}
    (Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i))
    (ab : Ib → ℝ)
    (Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (ab i)
      {x | bottom (U:Set P) x ∈ retained {y | ab i ≤ R.function y}})
    (Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P)))
    (hdb0 : ∀ i, deriv (fun t => R.bottom_function ((Tb i).center t)) 0 < 0)
    (hdb1 : ∀ i, 0 < deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (hCb : Pairwise fun (i : Ib) (j : Ib) =>
      Disjoint (range (Cb i).neat.map) (range (Cb j).neat.map))
    {Dt : Jt → Set U} {pt qt : Jt → U}
    (Tt : ∀ j : Jt, RegularArcTube (Dt j) (pt j) (qt j))
    (atop : Jt → ℝ)
    (Ct : ∀ j : Jt, CollaredNeatTube (Tt j) R.top_function (atop j)
      {x | top (U:Set P) x ∈ retained {y | atop j ≤ R.function y}})
    (Ht : ∀ j : Jt, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P)))
    (hdt0 : ∀ j : Jt, deriv (fun t => R.top_function ((Tt j).center t)) 0 < 0)
    (hdt1 : ∀ j : Jt, 0 < deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (hCt : Pairwise fun (i : Jt) (j : Jt) =>
      Disjoint (range (Ct i).neat.map) (range (Ct j).neat.map))
    (m : ℕ) :
    ∃ Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i),
      ∃ Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j),
        IsClosed (Aplus R m Fb Ft) ∧
        bottom (U:Set P) ⁻¹' Aplus R m Fb Ft =
          bottom (U:Set P) ⁻¹' Aold R m ∪
            (⋃ i, range (Fb i).base.map) ∧
        top (U:Set P) ⁻¹' Aplus R m Fb Ft =
          top (U:Set P) ⁻¹' Aold R m ∪
            (⋃ j, range (Ft j).base.map) ∧
        Aold R m ⊆ Aplus R m Fb Ft ∧
        (∀ i, range (Fb i).map ⊆ Aplus R m Fb Ft) ∧
        (∀ j, range (Ft j).map ⊆ Aplus R m Fb Ft) ∧
        Set.univ.PairwiseDisjoint (fun s : Sum Ib Jt =>
          match s with
          | Sum.inl i => range (Fb i).map
          | Sum.inr j => range (Ft j).map) := by
  classical
  obtain ⟨Fb, Ft, _, _, _, _, _, _, hdisj⟩ :=
    finite_whole_halfhandle_separation R Tb ab Cb Hb hdb0 hdb1 hCb
      Tt atop Ct Ht hdt0 hdt1 hCt
  exact ⟨Fb, Ft, Aplus_closed R m Fb Ft, Aplus_bottom_preimage R m Fb Ft,
    Aplus_top_preimage R m Fb Ft, Aold_subset_Aplus R m Fb Ft,
    (fun i => bottom_range_subset_Aplus R m Fb Ft i),
    (fun j => top_range_subset_Aplus R m Fb Ft j), hdisj⟩

end Poincare4D.ActualWholeHalfhandleTailAdjunction
