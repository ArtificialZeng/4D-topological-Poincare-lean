import GPLStatements
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Topology
open scoped ContDiff
namespace Poincare4D.GPL

abbrev chartHaar : Measure E := (Module.finBasis ℝ E).addHaar

def difference (f g : ℂ → E) (p : E) : E := g p.2 - f p.1

def criticalValues (Φ : E → E) : Set E :=
  Φ '' {p | (fderiv ℝ Φ p).det = 0}

def RegularValue (Φ : E → E) (v : E) : Prop :=
  ∀ p, Φ p = v → (fderiv ℝ Φ p).det ≠ 0

theorem criticalValues_null {Φ : E → E} (hΦ : Differentiable ℝ Φ) :
    chartHaar (criticalValues Φ) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero chartHaar
    (fun p _ => (hΦ p).hasFDerivAt.hasFDerivWithinAt)
  exact fun p hp => hp

/-- Equal-dimension Sard, countably many maps and one arbitrarily small value. -/
theorem exists_small_common_regular {ι : Type*} [Countable ι]
    (Φ : ι → E → E) (hΦ : ∀ i, Differentiable ℝ (Φ i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i, RegularValue (Φ i) v := by
  have hnull : chartHaar (⋃ i, criticalValues (Φ i)) = 0 :=
    measure_iUnion_null (fun i => criticalValues_null (hΦ i))
  have hex : ∃ v : E, ‖v‖ < ε ∧ v ∉ ⋃ i, criticalValues (Φ i) := by
    by_contra hn
    push Not at hn
    have hsub : ball (0 : E) ε ⊆ ⋃ i, criticalValues (Φ i) := by
      intro v hv; exact hn v (mem_ball_zero_iff.mp hv)
    have hz : chartHaar (ball (0 : E) ε) = 0 := le_antisymm
      ((measure_mono hsub).trans hnull.le) bot_le
    exact (ne_of_gt (isOpen_ball.measure_pos chartHaar ⟨0, mem_ball_self hε⟩)) hz
  obtain ⟨v, hv, hgood⟩ := hex
  refine ⟨v, hv, fun i p hp hdet => hgood ?_⟩
  exact mem_iUnion.mpr ⟨i, p, hdet, hp⟩

theorem difference_differentiable {f g : ℂ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (difference f g) :=
  (hg.comp differentiable_snd).sub (hf.comp differentiable_fst)

theorem difference_derivative {f g : ℂ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p q : E) :
    fderiv ℝ (difference f g) p q =
      fderiv ℝ g p.2 q.2 - fderiv ℝ f p.1 q.1 := by
  have hd := ((hg p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub
    ((hf p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  change (fderiv ℝ (g ∘ Prod.snd - f ∘ Prod.fst) p) q = _
  rw [hd.fderiv]
  rfl

theorem derivative_injective_of_det_ne {L : E →L[ℝ] E} (h : L.det ≠ 0) :
    Function.Injective L := by
  apply LinearMap.ker_eq_bot.mp
  by_contra hn
  exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)

/-- A regular difference value is exactly the needed spanning condition.
No assertion of avoidance of two-dimensional surfaces is used. -/
theorem sheetTransverse_of_regular {f g : ℂ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) {v : E}
    (hv : RegularValue (difference f g) v) {z w : ℂ} (hi : g w - f z = v) :
    SheetTransverse f g z w := by
  have hinj := derivative_injective_of_det_ne (hv (z, w) hi)
  have hker : Function.Injective ((fderiv ℝ f z).coprod (fderiv ℝ g w)) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    have hzero : fderiv ℝ (difference f g) (z, w) (-q.1, q.2) = 0 := by
      rw [difference_derivative hf hg]
      have he : fderiv ℝ f z q.1 + fderiv ℝ g w q.2 = 0 := hq
      simpa only [map_neg, sub_neg_eq_add, add_comm] using he
    have heq := hinj (hzero.trans (map_zero _).symm)
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (neg_eq_zero.mp h1) h2
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hker)

theorem exists_small_transverse_translations {ι κ : Type*} [Countable ι] [Countable κ]
    (f : ι → ℂ → E) (g : κ → ℂ → E)
    (hf : ∀ i, Differentiable ℝ (f i)) (hg : ∀ j, Differentiable ℝ (g j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i j z w, f i z + v = g j w →
      SheetTransverse (fun x => f i x + v) (g j) z w := by
  obtain ⟨v, hv, hreg⟩ := exists_small_common_regular
    (fun ij : ι × κ => difference (f ij.1) (g ij.2))
    (fun ij => difference_differentiable (hf ij.1) (hg ij.2)) hε
  refine ⟨v, hv, fun i j z w hi => ?_⟩
  have hd : g j w - f i z = v := by rw [← hi]; abel
  have ht := sheetTransverse_of_regular (hf i) (hg j) (hreg (i, j)) hd
  simpa only [SheetTransverse, fderiv_add_const] using ht

/-- Native R34 transverse-point conclusion. Coordinate derivative identifications
are explicit: they must refer to the SAME oriented ambient chart. -/
theorem r34_transverseAt_of_sheet {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B]
    {M : Thm51Rows34.R2.IntersectionAmbient X}
    {f : C(A, X)} {g : C(B, X)}
    (F : Thm51Rows34.R2.ImmersedSurface M f)
    (G : Thm51Rows34.R2.ImmersedSurface M g) (a : A) (b : B)
    (ha : a ∈ F.source.regular) (hb : b ∈ G.source.regular) (hi : f a = g b)
    (fc gc : ℂ → E) (z w : ℂ)
    (hfc : fderiv ℝ (Thm51Rows34.R2.sheetCoordinates M F.source f a (f a))
      (F.source.chart a a) = fderiv ℝ fc z)
    (hgc : fderiv ℝ (Thm51Rows34.R2.sheetCoordinates M G.source g b (f a))
      (G.source.chart b b) = fderiv ℝ gc w)
    (ht : SheetTransverse fc gc z w) : Thm51Rows34.R2.TransverseAt F G a b := by
  refine ⟨ha, hb, hi, ?_⟩
  simpa only [Thm51Rows34.R2.intersectionDerivative, hfc, hgc, SheetTransverse] using ht

/-- Compact regular fibers are finite: the inverse function theorem isolates
every fiber point, including points on the compact parameter boundary. -/
theorem finite_regular_fiber {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ)
    {K : Set E} (hK : IsCompact K) {v : E}
    (hv : ∀ p ∈ K, Φ p = v → (fderiv ℝ Φ p).det ≠ 0) :
    {p | p ∈ K ∧ Φ p = v}.Finite := by
  let S : Set E := {p | p ∈ K ∧ Φ p = v}
  have hc : IsCompact S := hK.inter_right (isClosed_eq hΦ.continuous continuous_const)
  let : DiscreteTopology S := discreteTopology_subtype_iff'.mpr (by
    intro p hp
    let L : E ≃ₗ[ℝ] E := (fderiv ℝ Φ p).toLinearMap.equivOfDetNeZero (hv p hp.1 hp.2)
    let e : E ≃L[ℝ] E := L.toContinuousLinearEquiv
    have he : (e : E →L[ℝ] E) = fderiv ℝ Φ p := by
      apply ContinuousLinearMap.ext
      intro x
      change L x = (fderiv ℝ Φ p) x
      simp [L, LinearMap.equivOfDetNeZero]
    have hd : HasFDerivAt Φ (e : E →L[ℝ] E) p := by
      rw [he]; exact (hΦ.differentiable (by norm_num) p).hasFDerivAt
    let q := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hd (by norm_num)
    have hpq : p ∈ q.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by norm_num)
    refine ⟨q.source, q.open_source, ?_⟩
    ext x
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mpr (q.injOn hx.1 hpq (hx.2.2.trans hp.2.symm))
    · intro hx
      have hx' : x = p := Set.mem_singleton_iff.mp hx
      subst x; exact ⟨hpq, hp⟩)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  exact finite_coe_iff.mp (finite_of_compact_of_discrete (X := S))

/-- One small translation gives finite transverse incidences on every pair of
compact pieces. Global C¹ extensions handle the parameter boundaries. -/
theorem exists_small_finite_transverse {ι κ : Type*} [Countable ι] [Countable κ]
    (f : ι → ℂ → E) (g : κ → ℂ → E)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (I : ι → Set ℂ) (J : κ → Set ℂ)
    (hI : ∀ i, IsCompact (I i)) (hJ : ∀ j, IsCompact (J j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i j,
      {p : E | p.1 ∈ I i ∧ p.2 ∈ J j ∧ f i p.1 + v = g j p.2}.Finite ∧
      ∀ z ∈ I i, ∀ w ∈ J j, f i z + v = g j w →
        SheetTransverse (fun x => f i x + v) (g j) z w := by
  have hfd i := (hf i).differentiable (by norm_num)
  have hgd j := (hg j).differentiable (by norm_num)
  obtain ⟨v, hv, hr⟩ := exists_small_common_regular
    (fun ij : ι × κ => difference (f ij.1) (g ij.2))
    (fun ij => difference_differentiable (hfd ij.1) (hgd ij.2)) hε
  refine ⟨v, hv, fun i j => ⟨?_, ?_⟩⟩
  · have hc : ContDiff ℝ 1 (difference (f i) (g j)) :=
      ((hg j).comp contDiff_snd).sub ((hf i).comp contDiff_fst)
    have hfin := finite_regular_fiber hc ((hI i).prod (hJ j))
      (fun p _ hp => hr (i, j) p hp)
    apply hfin.subset
    intro p hp
    refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
    change g j p.2 - f i p.1 = v
    rw [← hp.2.2]; abel
  · intro z _ w _ hi
    have hd : g j w - f i z = v := by rw [← hi]; abel
    have ht := sheetTransverse_of_regular (hfd i) (hgd j) (hr (i, j)) hd
    simpa only [SheetTransverse, fderiv_add_const] using ht

end Poincare4D.GPL
