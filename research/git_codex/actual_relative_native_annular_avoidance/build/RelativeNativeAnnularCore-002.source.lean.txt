import RelativeNativeAnnularRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeNativeAnnularAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open DifferentialGeometry.Topology (loopCircle)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)

/-- Literal finite end-circle set is compact, without an input compactness claim. -/
theorem nativeEnds_compact {n : ℕ} (sign : Fin n → Bool) {κ : Type} [Finite κ]
    (k : κ → Fin n) (r s : κ → I) : IsCompact (nativeEnds sign k r s) := by
  apply isCompact_iUnion
  intro l
  exact (isCompact_range ((ActualTerminalCompactChartCover.nativeBand_continuous sign
    (k l) (r l) (s l)).comp (continuous_id.prodMk continuous_const))).union
    (isCompact_range ((ActualTerminalCompactChartCover.nativeBand_continuous sign
      (k l) (r l) (s l)).comp (continuous_id.prodMk continuous_const)))

/-- Only the two native embedding statements are supplied here; the final Main
consumes their actual proof. All relative-support and inverse-isotopy work is done here. -/
theorem relative_of_native_embeddings
    (he : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
      0 < (r : ℝ) → r < s → IsClosedEmbedding (nativeBand sign k r s))
    (hd : ∀ (n : ℕ) (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I),
      k ≠ k' → 0 < (r : ℝ) → r < s → 0 < (r' : ℝ) → r' < s' →
      Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s'))) :
    relativeNativeAnnularTarget := by
  intro n sign κ _ k r s hrs ι _ c D f U hD hf hfs hU hAU hAE
  let A : Set (FiniteKinkPlumbing.Space sign) :=
    ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))
  let E := nativeEnds sign k r s
  have hE : IsCompact E := nativeEnds_compact sign k r s
  have hU' : IsOpen (U \ E) := IsOpen.inter hU hE.isClosed.isOpen_compl
  have hAU' : A ∩ (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆ U \ E := by
    intro x hx
    exact ⟨hAU hx,fun hxE => Set.disjoint_left.mp hAE hx.1 hxE⟩
  obtain ⟨H,K,hc,hi,hzero,htail,hK,hKU,hfix,hclosure,hbd,hclear,hQ⟩ :=
    ActualNativeMultibandAvoidance.nativeMultibandAvoidanceTarget_holds
      n sign κ k r s hrs ι c D f (U \ E) hD hf hfs hU' hAU'
  let G : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign :=
    fun t => (H t).symm
  have hKE : Disjoint K E := Set.disjoint_left.mpr (fun _ hx hy => (hKU hx).2 hy)
  have hends : ∀ t x, x ∈ E → G t x = x := by
    intro t x hx
    exact (hfix t x (fun hxK => Set.disjoint_left.mp hKE hxK hx)).2
  refine ⟨G,K,hi,hc,?_,?_,hK,(fun _ hx => (hKU hx).1),hKE,?_,?_,?_,?_,?_,?_,?_⟩
  · change (H 0).symm = Homeomorph.refl _
    rw [hzero]
    rfl
  · intro t ht
    exact congrArg Homeomorph.symm (htail t ht)
  · intro t x hx
    exact ⟨(hfix t x hx).2,(hfix t x hx).1⟩
  · intro t
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact Classical.byContradiction (fun hnot => hx (hfix t x hnot).2)
  · intro t x hx
    exact ⟨(hbd t x hx).2,(hbd t x hx).1⟩
  · intro t l u
    exact ⟨hends t _ (mem_iUnion.mpr ⟨l,Or.inl ⟨u,rfl⟩⟩),
      hends t _ (mem_iUnion.mpr ⟨l,Or.inr ⟨u,rfl⟩⟩)⟩
  · intro t l
    exact (G t).isClosedEmbedding.comp (he n sign (k l) (r l) (s l) (hrs l).1 (hrs l).2.1)
  · intro t l l' hll
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    have hpq := (G t).injective (hp.trans hq.symm)
    exact Set.disjoint_left.mp
      (hd n sign (k l) (k l') (r l) (s l) (r l') (s l') hll
        (hrs l).1 (hrs l).2.1 (hrs l').1 (hrs l').2.1) ⟨p,rfl⟩ ⟨q,hpq.symm⟩
  · apply Set.disjoint_left.mpr
    intro x hx hxA
    obtain ⟨l,p,hp⟩ := mem_iUnion.mp hx
    apply Set.disjoint_left.mp hclear (show nativeBand sign (k l) (r l) (s l) p ∈ H 1 '' A from ?_)
      (mem_iUnion.mpr ⟨l,p,rfl⟩)
    refine ⟨x,hxA,?_⟩
    rw [← hp]
    exact (H 1).apply_symm_apply _

end Poincare4D.ActualRelativeNativeAnnularAvoidance
