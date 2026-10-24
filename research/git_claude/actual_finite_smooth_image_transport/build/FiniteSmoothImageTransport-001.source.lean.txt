import FiniteSmoothImageTransportTarget
import FiniteSmoothImageTransportRaw

/-! Proof of CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT: the compactness and the finite smooth transport of the WHOLE
current chart image under any `H` with root's `SmoothChartTransport` (06e3707c9).

Route:
- compactness of each chart image follows from compactness of the subtype preimage, and the finite union from
  `isCompact_iUnion`;
- apply `SmoothChartTransport` to EACH original piece and choose its two-piece data; the common family is indexed by
  `ι × Bool`;
- the pointwise marks give the exact image at every time through `iUnion`/image bookkeeping. There is no
  reparametrization. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteSmoothImageTransportProof
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)
open ActualFiniteSmoothImageTransportNext

/-- A compact subset of an original chart source has compact chart image. -/
theorem isCompact_chartImage {n : ℕ} (sign : Fin n → Bool) (i : ChartIndex n) {K : Set Ambient}
    (hK : IsCompact K) (hKs : K ⊆ sourceSet i) :
    IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) := by
  have h : IsCompact (Subtype.val ⁻¹' K : Set (sourceSet i)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKs]
    exact hK
  exact h.image (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).continuous

theorem finiteSmoothImageTransportTarget_holds : finiteSmoothImageTransportTarget := by
  intro n sign E _ _ ι _ c D f hD hf hfs
  classical
  let A : Set (FiniteKinkPlumbing.Space sign) :=
    ⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))
  have hA : IsCompact A := isCompact_iUnion fun j =>
    isCompact_chartImage sign (c j) ((hD j).image (hf j).continuous) (hfs j)
  refine ⟨hA, ?_⟩
  intro H hH
  have hT := fun j => hH E (c j) (D j) (f j) (hD j) (hf j) (hfs j)
  let c' : ι × Bool → ChartIndex n := fun jb => Classical.choose (hT jb.1) jb.2
  let D' : ι × Bool → Set E := fun jb => Classical.choose (Classical.choose_spec (hT jb.1)) jb.2
  let g : ι × Bool → ℝ × E → Ambient := fun jb =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hT jb.1))) jb.2
  have hspec : ∀ j, (⋃ b, D' (j, b)) = D j ∧ ∀ b, IsCompact (D' (j, b)) ∧ ContDiff ℝ ∞ (g (j, b)) ∧
      ∀ (t : ℝ) (x : E), x ∈ D' (j, b) → ∃ (hj : f j x ∈ sourceSet (c j))
        (hc : g (j, b) (t, x) ∈ sourceSet (c' (j, b))),
        H t (chartMap sign (c j) ⟨f j x, hj⟩) = chartMap sign (c' (j, b)) ⟨g (j, b) (t, x), hc⟩ :=
    fun j => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hT j)))
  have hD' : ∀ jb, D' jb ⊆ D jb.1 := by
    intro jb x hx
    rw [← (hspec jb.1).1]
    exact mem_iUnion.mpr ⟨jb.2, hx⟩
  have hg : ∀ jb (t : ℝ) x, x ∈ D' jb → g jb (t, x) ∈ sourceSet (c' jb) := by
    intro jb t x hx
    obtain ⟨_, hc, _⟩ := ((hspec jb.1).2 jb.2).2.2 t x hx
    exact hc
  have hmark : ∀ jb (t : ℝ) x (hx : x ∈ D' jb),
      chartMap sign (c' jb) ⟨g jb (t, x), hg jb t x hx⟩ =
        H t (chartMap sign (c jb.1) ⟨f jb.1 x, hfs jb.1 (mem_image_of_mem (f jb.1) (hD' jb hx))⟩) := by
    intro jb t x hx
    obtain ⟨_, _, he⟩ := ((hspec jb.1).2 jb.2).2.2 t x hx
    exact he.symm
  have hgs : ∀ jb, ContDiff ℝ ∞ (g jb) := fun jb => ((hspec jb.1).2 jb.2).2.1
  have hDc : ∀ jb, IsCompact (D' jb) := fun jb => ((hspec jb.1).2 jb.2).1
  refine ⟨c', D', g, hD', hg, hDc, fun j => (hspec j).1, hgs, hmark, ?_, ?_, ?_⟩
  · intro t
    ext y
    constructor
    · intro hy
      obtain ⟨jb, q, hq, rfl⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxq⟩ := hq
      have hqx : q = ⟨g jb (t, x), hg jb t x hx⟩ := Subtype.ext hxq.symm
      subst hqx
      rw [hmark jb t x hx]
      exact ⟨_, mem_iUnion.mpr ⟨jb.1, ⟨f jb.1 x, hfs jb.1 (mem_image_of_mem (f jb.1) (hD' jb hx))⟩,
        ⟨x, hD' jb hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, q', hq', rfl⟩ := mem_iUnion.mp ha
      obtain ⟨x, hx, hxq⟩ := hq'
      have hqx : q' = ⟨f j x, hfs j (mem_image_of_mem (f j) hx)⟩ := Subtype.ext hxq.symm
      subst hqx
      have hxu : x ∈ ⋃ b, D' (j, b) := by rw [(hspec j).1]; exact hx
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hxu
      exact mem_iUnion.mpr ⟨(j, b), ⟨g (j, b) (t, x), hg (j, b) t x hxb⟩, ⟨x, hxb, rfl⟩,
        hmark (j, b) t x hxb⟩
  · exact fun t jb => ⟨(hgs jb).comp (contDiff_const.prodMk contDiff_id), hDc jb⟩
  · exact fun t => hA.image (H t).continuous

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : finiteSmoothImageTransportTarget := exactRaw finiteSmoothImageTransportTarget_holds

end Poincare4D.ActualFiniteSmoothImageTransportProof

#print axioms Poincare4D.ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds
