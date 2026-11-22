import H345Sanity

/-! Suspect #3: `LiveWholeMotionLeaf.support` restricts `(I.b.Bmove i).support` to ONLY
the `K⁺` tubes `⋃ j, (H.returns.Bchosen i j).tube.box.target`. This fixes BOTH `casson`
AND `whitney` outside the `K⁺` tubes, refuting `LiveWholeMotionLeaf` from `OneMoveActionR4.offB`
(e.g. whenever `Bconstructed m .count = 0` with a raw `B` hit) and from `XSideR4.delta`
(at any unmatched `K⁻_{i+1}` hit in `M²_i` outside the `K⁺_{i+1}` tubes). -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.MHA

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H3 H45 H345

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {Ho : H4ReadR4 Pk}

/-- Under `LiveWholeMotionLeaf`, the Whitney half is also pointwise fixed outside the `K⁺` tubes. -/
theorem whitney_fixed_outside_plus (I : H5ReadR4 Pk Ho) (h : LiveWholeMotionLeaf I)
    (i : ℕ) (t : unitInterval) (x : W U)
    (hx : x ∉ ⋃ j, (Ho.returns.Bchosen i j).tube.box.target) :
    (I.b.whitney i).map t x = x := by
  have hcas : (Pk.a.bsys i).casson.map 1 x = x := casson_fixed_outside_plus I h i 1 x hx
  have hbm : (I.b.Bmove i).map (secondHalf t) x = x :=
    wholeMotion_fixed_outside I h i (secondHalf t) x hx
  rw [I.b.half_whitney i t x, hcas] at hbm
  exact hbm

/-- Any raw intersection of `Bdescending m k` and `Bascending m j` outside the `K⁺` tubes
refutes `LiveWholeMotionLeaf` directly via `OneMoveActionR4.offB`. -/
theorem liveWholeMotion_refuted_by_raw_B_intersection (I : H5ReadR4 Pk Ho)
    (m : ℕ) (k : Fin (B.core.raw.Bhandles m).three) (j : Fin (B.core.raw.Bhandles m).two)
    (x : W U)
    (hd : x ∈ (Pk.T.withPostPass Pk.X).Bdescending m k)
    (ha : x ∈ (Pk.T.withPostPass Pk.X).Bascending m j)
    (hout : x ∉ ⋃ t, (Ho.returns.Bchosen m t).tube.box.target) :
    ¬ LiveWholeMotionLeaf I := by
  intro h
  have hfix : (I.b.Bmove m).map 1 x = x := wholeMotion_fixed_outside I h m 1 x hout
  have hmem : x ∈ (I.b.Bmove m).map 1 '' (Pk.T.withPostPass Pk.X).Bdescending m k :=
    ⟨x, hd, hfix⟩
  exact Set.disjoint_left.mp (I.b.offB m k j) hmem ha

/-- Concrete degenerate instance: whenever Casson moves alone separate `d` and `a` on chunk `m`
(so `(Pk.T.Bconstructed m).count = 0` and zero `K⁺` tubes exist), any raw intersection of
`Bdescending m k` and `Bascending m j` refutes `LiveWholeMotionLeaf I`. -/
theorem liveWholeMotion_refuted_by_zero_towers_raw_B_hit (I : H5ReadR4 Pk Ho)
    (m : ℕ) (hzero : (Pk.T.Bconstructed m).count = 0)
    (k : Fin (B.core.raw.Bhandles m).three) (j : Fin (B.core.raw.Bhandles m).two)
    (hinter : ((Pk.T.withPostPass Pk.X).Bdescending m k ∩
      (Pk.T.withPostPass Pk.X).Bascending m j).Nonempty) :
    ¬ LiveWholeMotionLeaf I := by
  obtain ⟨x, hd, ha⟩ := hinter
  refine liveWholeMotion_refuted_by_raw_B_intersection I m k j x hd ha ?_
  intro hx
  obtain ⟨t, _⟩ := mem_iUnion.mp hx
  exact Fin.elim0 (hzero ▸ t)

/-- Any unmatched `K⁻_{i+1}` intersection with `movedD i k` lying outside the `K⁺_{i+1}` tubes
refutes `LiveWholeMotionLeaf I` directly via `XSideR4.delta`. -/
theorem liveWholeMotion_refuted_by_unmatched_Kminus_hit (I : H5ReadR4 Pk Ho)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three)
    (c : ConnectedComponents (Pk.T.K.minus (i + 1)))
    (hne : Pk.N.matching i k ≠ Sum.inr (Sum.inr c))
    (x : W U)
    (hD : x ∈ movedD Pk I.x.Xmove i k)
    (hA : x ∈ (Pk.T.withPostPass Pk.X).Xascending i (Sum.inr (Sum.inr c)))
    (hout : x ∉ ⋃ j, (Ho.returns.Bchosen (i + 1) j).tube.box.target) :
    ¬ LiveWholeMotionLeaf I := by
  intro h
  have hfix : (I.b.Bmove (i + 1)).map 1 x = x :=
    wholeMotion_fixed_outside I h (i + 1) 1 x hout
  have hmem : x ∈ movedA Pk I.b.Bmove i (Sum.inr (Sum.inr c)) := ⟨x, hA, hfix⟩
  exact Set.disjoint_left.mp ((I.x.delta i k (Sum.inr (Sum.inr c))).2 hne) hD hmem

/-- Any unmatched `K⁺_i` intersection with `movedD i k` lying outside the `K⁺_i` tubes
also refutes `LiveWholeMotionLeaf I` directly via `XSideR4.delta`. -/
theorem liveWholeMotion_refuted_by_unmatched_Kplus_hit (I : H5ReadR4 Pk Ho)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three)
    (c : ConnectedComponents (Pk.T.K.plus i))
    (hne : Pk.N.matching i k ≠ Sum.inr (Sum.inl c))
    (x : W U)
    (hD : x ∈ movedD Pk I.x.Xmove i k)
    (hA : x ∈ (Pk.T.withPostPass Pk.X).Xascending i (Sum.inr (Sum.inl c)))
    (hout : x ∉ ⋃ j, (Ho.returns.Bchosen i j).tube.box.target) :
    ¬ LiveWholeMotionLeaf I := by
  intro h
  have hfix : (I.b.Bmove i).map 1 x = x :=
    wholeMotion_fixed_outside I h i 1 x hout
  have hmem : x ∈ movedA Pk I.b.Bmove i (Sum.inr (Sum.inl c)) := ⟨x, hA, hfix⟩
  exact Set.disjoint_left.mp ((I.x.delta i k (Sum.inr (Sum.inl c))).2 hne) hD hmem

end Poincare4D.MHA
