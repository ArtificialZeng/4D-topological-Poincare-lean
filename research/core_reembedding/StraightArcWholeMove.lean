import StraightArcCassonMove
import TransportedMarkedCasson

/-! Actual crossing signs and full-source fiber control for the arbitrarily
narrow Casson move. The full-source result distinguishes the moving patch,
the fixed exit patch, and all other source points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.StraightArcWholeMove
open Set Filter Metric Topology
open StraightArcCassonMove
open scoped ContDiff

set_option maxHeartbeats 2000000 in
theorem det_crossing (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : |x| < 2*r) :
    ((fderiv ℝ (move r hr 1) (x : ℂ)).coprod
      (fderiv ℝ exitSheet ((x : ℂ)*Complex.I))).toLinearMap.det = slope r x := by
  rw [(hasFDerivAt_move_crossing r hr x hx).fderiv,(hasFDerivAt_exitSheet _).fderiv]
  let B := (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hm : LinearMap.toMatrix B B ((movingDerivative r x).coprod exitDerivative).toLinearMap =
      (!![slope r x,0,0,0; 0,0,1,0; 1,0,0,1; 0,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,B,Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply,finSumFinEquiv,Fin.addCases,movingDerivative,
        exitDerivative,Complex.real_smul]
  rw [← LinearMap.det_toMatrix B,hm]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,
    Matrix.det_fin_one,Fin.sum_univ_succ,Fin.succAbove]

theorem opposite_crossing_signs (r : ℝ) (hr : 0 < r) :
    ((fderiv ℝ (move r hr 1) (r : ℂ)).coprod
      (fderiv ℝ exitSheet ((r : ℂ)*Complex.I))).toLinearMap.det < 0 ∧
    0 < ((fderiv ℝ (move r hr 1) (-r : ℂ)).coprod
      (fderiv ℝ exitSheet ((-r : ℂ)*Complex.I))).toLinearMap.det := by
  rw [← Complex.ofReal_neg,det_crossing r hr r (by rw [abs_of_pos hr]; linarith),
    det_crossing r hr (-r) (by rw [abs_neg,abs_of_pos hr]; linarith)]
  constructor
  · unfold StraightArcCassonMove.slope
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  · unfold StraightArcCassonMove.slope
    apply div_pos
    · nlinarith [sq_nonneg r]
    · positivity

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- Closedness of the actual original map excludes every remote sheet in an
open neighborhood of a clean compact arc. The entire preimage condition is
an output, derived from the fibers on the arc itself. -/
theorem exists_clean_neighborhood (f : N → M) (hf : IsClosedMap f)
    {U : Set N} (hU : IsOpen U) {A : Set M} (hA : f ⁻¹' A ⊆ U) :
    ∃ W : Set M, IsOpen W ∧ A ⊆ W ∧ f ⁻¹' W ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ,(hf _ hU.isClosed_compl).isOpen_compl,?_,?_⟩
  · intro y hy
    rintro ⟨x,hx,hxy⟩
    exact hx (hA (by simpa [hxy] using hy))
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

def crossingPair (a b : OpenPartialHomeomorph N ℂ) (r : ℝ) (x y : N) : Prop :=
  x ∈ a.source ∧ y ∈ b.source ∧
    ((a x = (r : ℂ) ∧ b y = (r : ℂ)*Complex.I) ∨
      (a x = (-r : ℂ) ∧ b y = (-r : ℂ)*Complex.I))

theorem original_fiber_unique
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f : N → M)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hstart : ∀ x ∈ a.source, f x = D (0,a x))
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hstartD : ∀ x ∈ a.source, (0,a x) ∈ D.source)
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    {x : N} (hx : x ∈ a.source) (y : N) (he : f x = f y) : x = y := by
  have hyD : f y ∈ D.target := by rw [← he,hstart x hx]; exact D.map_source (hstartD x hx)
  rcases hclean hyD with hy|hy
  · apply a.injOn hx hy
    have hh := D.injOn (hstartD x hx) (hstartD y hy)
      ((hstart x hx).symm.trans (he.trans (hstart y hy)))
    exact congrArg Prod.snd hh
  · have hh := D.injOn (hstartD x hx) (hexitD y hy)
      ((hstart x hx).symm.trans (he.trans (hexit y hy)))
    have hz := congrArg (fun p : Ambient => p.1.re) hh
    norm_num [exitSheet] at hz

theorem mixed_fiber_iff
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : N → M) (r : ℝ) (hr : 0 < r)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x)
    {x y : N} (hx : x ∈ a.source) (hy : y ∉ a.source) :
    g x = g y ↔ crossingPair a b r x y := by
  constructor
  · intro he
    have hyD : f y ∈ D.target := by rw [← hfixed y hy,← he,hlocal x hx]; exact D.map_source (htrace x hx)
    have hyb : y ∈ b.source := (hclean hyD).resolve_left hy
    have hh : move r hr 1 (a x) = exitSheet (b y) := by
      apply D.injOn (htrace x hx) (hexitD y hyb)
      rw [← hlocal x hx,← hexit y hyb,← hfixed y hy]
      exact he
    exact ⟨hx,hyb,(final_intersections r hr (a x) (b y)).mp hh⟩
  · rintro ⟨_,hyb,hpair⟩
    rw [hlocal x hx,hfixed y hy,hexit y hyb]
    exact congrArg D ((final_intersections r hr (a x) (b y)).mpr hpair)

/-- Every old fiber is preserved, and the only added fibers are the two
explicit crossing pairs and their reversals. Remote source points and the
entire cutoff transition are included in this assertion. -/
theorem whole_final_fibers
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : N → M) (r : ℝ) (hr : 0 < r)
    (hab : Disjoint a.source b.source)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hstart : ∀ x ∈ a.source, f x = D (0,a x))
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hstartD : ∀ x ∈ a.source, (0,a x) ∈ D.source)
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x) (x y : N) :
    g x = g y ↔ f x = f y ∨ crossingPair a b r x y ∨ crossingPair a b r y x := by
  have hba {u : N} (hu : u ∈ b.source) : u ∉ a.source :=
    fun ha => Set.disjoint_left.mp hab ha hu
  have hm {u v : N} (hu : u ∈ a.source) (hv : v ∉ a.source) :
      g u = g v ↔ crossingPair a b r u v :=
    mixed_fiber_iff a b D f g r hr hclean hexit hexitD htrace hlocal hfixed hu hv
  constructor
  · intro he
    by_cases hx : x ∈ a.source
    · by_cases hy : y ∈ a.source
      · have hh : a x = a y := move_injective r hr 1 (D.injOn (htrace x hx) (htrace y hy)
          ((hlocal x hx).symm.trans (he.trans (hlocal y hy))))
        exact Or.inl (congrArg f (a.injOn hx hy hh))
      · exact Or.inr (Or.inl ((hm hx hy).mp he))
    · by_cases hy : y ∈ a.source
      · exact Or.inr (Or.inr ((hm hy hx).mp he.symm))
      · exact Or.inl ((hfixed x hx).symm.trans (he.trans (hfixed y hy)))
  · rintro (he|hxy|hyx)
    · by_cases hx : x ∈ a.source
      · exact congrArg g (original_fiber_unique a b D f hclean hstart hexit hstartD hexitD hx y he)
      · by_cases hy : y ∈ a.source
        · exact congrArg g (original_fiber_unique a b D f hclean hstart hexit hstartD hexitD hy x he.symm).symm
        · rw [hfixed x hx,hfixed y hy,he]
    · exact (hm hxy.1 (hba hxy.2.1)).mpr hxy
    · exact ((hm hyx.1 (hba hyx.2.1)).mpr hyx).symm

/-- Exact deletion of intersections with the actual auxiliary disk: the
moving patch loses all of them and all other source points retain theirs.
The disk may have singularities away from this chart; its whole-image
condition here prevents an unseen disk sheet entering the moving trace. -/
theorem whole_final_disk_intersections {P : Type*}
    (a : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : N → M) (δ : P → M) (r : ℝ) (hr : 0 < r)
    (hdisk : ∀ z, δ z ∈ D.target →
      ∃ v : ℂ, (v,0) ∈ D.source ∧ v.re ≤ 1 ∧ δ z = D (v,0))
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x) (x : N) (z : P) :
    g x = δ z ↔ x ∉ a.source ∧ f x = δ z := by
  by_cases hx : x ∈ a.source
  · have hne : g x ≠ δ z := by
      intro he
      have hδ : δ z ∈ D.target := by rw [← he,hlocal x hx]; exact D.map_source (htrace x hx)
      obtain ⟨v,hv,hvr,hδv⟩ := hdisk z hδ
      have hh := D.injOn (htrace x hx) hv ((hlocal x hx).symm.trans (he.trans hδv))
      exact final_avoids_disk r hr (a x) v hvr hh
    simp [hx,hne]
  · rw [hfixed x hx]
    simp [hx]

end Poincare4D.CoreReembedding.StraightArcWholeMove
