import StraightArcDoubleCharts
import ImmersedRegularData

/-! Preserve the actual old double-point differentials and control the finite
new exceptional set of a Casson move. These are inputs for the next geometric
move and for the actual whole-image normal atlas of the final surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.CassonNormalPreservation
open Set Filter Topology
open StraightArcCassonMove StraightArcWholeMove
open Poincare4D.CoreNormalImmersionAtlas
open DifferentialNormalComplement
open scoped ContDiff Manifold
variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem double_data_transfer (f g : C(N,M)) (y : M)
    (h : DoubleDifferentialData f y)
    (hnear : ∀ x, f x = y → g =ᶠ[𝓝 x] f)
    (hfibers : ∀ x, g x = y ↔ f x = y) : DoubleDifferentialData g y := by
  obtain ⟨a,b,c,ha,hb,hc,hfa,hfb,hcy,hfiber,hA,hB,htrans⟩ := h
  have heA : WholeDoubleChart.branchCoordinates g a c =ᶠ[𝓝 0]
      WholeDoubleChart.branchCoordinates f a c := by
    filter_upwards [(hnear (a 0) hfa).comp_tendsto (a.continuousAt ha).tendsto] with z hz
    change c.symm (g (a z)) = c.symm (f (a z))
    exact congrArg c.symm hz
  have heB : WholeDoubleChart.branchCoordinates g b c =ᶠ[𝓝 0]
      WholeDoubleChart.branchCoordinates f b c := by
    filter_upwards [(hnear (b 0) hfb).comp_tendsto (b.continuousAt hb).tendsto] with z hz
    change c.symm (g (b z)) = c.symm (f (b z))
    exact congrArg c.symm hz
  refine ⟨a,b,c,ha,hb,hc,(hfibers _).mpr hfa,(hfibers _).mpr hfb,hcy,
    fun x hx => hfiber x ((hfibers x).mp hx),
    hA.congr_of_eventuallyEq heA,hB.congr_of_eventuallyEq heB,?_⟩
  rw [heA.fderiv_eq,heB.fderiv_eq]
  exact htrans

theorem exitSheet_injective : Function.Injective exitSheet := by
  intro z w he
  have hre := congrArg (fun q : Ambient => q.1.im) he
  have him := congrArg (fun q : Ambient => q.2.re) he
  exact Complex.ext (by simpa [exitSheet] using hre) (by simpa [exitSheet] using him)

theorem original_exit_fiber_unique
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f : N → M) (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hstart : ∀ x ∈ a.source, f x = D (0,a x))
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hstartD : ∀ x ∈ a.source, (0,a x) ∈ D.source)
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    {x : N} (hx : x ∈ b.source) (y : N) (he : f x = f y) : x = y := by
  have hyD : f y ∈ D.target := by rw [← he,hexit x hx]; exact D.map_source (hexitD x hx)
  rcases hclean hyD with hy|hy
  · exact (original_fiber_unique a b D f hclean hstart hexit hstartD hexitD hy x he.symm).symm
  · apply b.injOn hx hy
    apply exitSheet_injective
    exact D.injOn (hexitD x hx) (hexitD y hy)
      ((hexit x hx).symm.trans (he.trans (hexit y hy)))

def newPoints (a b : OpenPartialHomeomorph N ℂ) (r : ℝ) : Set N :=
  {a.symm (r : ℂ),a.symm (-r : ℂ),b.symm ((r : ℂ)*Complex.I),b.symm ((-r : ℂ)*Complex.I)}

theorem finite_newPoints (a b : OpenPartialHomeomorph N ℂ) (r : ℝ) : (newPoints a b r).Finite := by
  simp [newPoints]

theorem pair_left_mem_newPoints {a b : OpenPartialHomeomorph N ℂ} {r : ℝ} {x y : N}
    (h : crossingPair a b r x y) : x ∈ newPoints a b r := by
  rcases h.2.2 with hp|hn
  · have hx : x = a.symm (r : ℂ) := by rw [← hp.1,a.left_inv h.1]
    simp [newPoints,hx]
  · have hx : x = a.symm (-r : ℂ) := by rw [← hn.1,a.left_inv h.1]
    simp [newPoints,hx]

theorem pair_right_mem_newPoints {a b : OpenPartialHomeomorph N ℂ} {r : ℝ} {x y : N}
    (h : crossingPair a b r x y) : y ∈ newPoints a b r := by
  rcases h.2.2 with hp|hn
  · have hy : y = b.symm ((r : ℂ)*Complex.I) := by rw [← hp.2,b.left_inv h.2.1]
    simp [newPoints,hy]
  · have hy : y = b.symm ((-r : ℂ)*Complex.I) := by rw [← hn.2,b.left_inv h.2.1]
    simp [newPoints,hy]

/-- Any old double point outside the moving/exit chart retains its complete
actual differential data. Compact support gives equality of germs; full
trace control and original whole-preimage control give equality of fibers. -/
theorem old_double_data_preserved
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : C(N,M)) (r : ℝ) (hr : 0 < r) {K : Set N}
    (hK : IsClosed K) (hKa : K ⊆ a.source)
    (hfixK : ∀ x, x ∉ K → g x = f x)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hstart : ∀ x ∈ a.source, f x = D (0,a x))
    (hstartD : ∀ x ∈ a.source, (0,a x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (x : N) (hx : x ∉ a.source ∪ b.source)
    (hdata : DoubleDifferentialData f (f x)) : DoubleDifferentialData g (g x) := by
  have hxK : x ∉ K := fun h => hx (Or.inl (hKa h))
  rw [hfixK x hxK]
  have hyD : f x ∉ D.target := fun h => hx (hclean h)
  have hout (z : N) (hz : z ∉ a.source) : g z = f z := hfixK z (fun hk => hz (hKa hk))
  apply double_data_transfer f g (f x) hdata
  · intro z hz
    have hzK : z ∉ K := by
      intro hk
      apply hyD
      rw [← hz,hstart z (hKa hk)]
      exact D.map_source (hstartD z (hKa hk))
    filter_upwards [hK.isOpen_compl.mem_nhds hzK] with w hw
    exact hfixK w hw
  · intro z
    by_cases hza : z ∈ a.source
    · have hgn : g z ≠ f x := by
        intro he
        apply hyD
        rw [← he,hlocal z hza]
        exact D.map_source (htrace z hza)
      have hfn : f z ≠ f x := by
        intro he
        apply hyD
        rw [← he,hstart z hza]
        exact D.map_source (hstartD z hza)
      simp [hgn,hfn]
    · rw [hout z hza]

/-- The actual final non-singleton fibers are contained in an explicit
finite set: the old exceptions outside both endpoint patches, and four
displayed source preimages of the new pair of double points. -/
theorem unique_off_final_exception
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
    (hfixed : ∀ x, x ∉ a.source → g x = f x)
    {E : Set N} (hunique : ∀ x ∉ E, ∀ y, f y = f x → y = x)
    {x : N} (hx : x ∉ (E \ (a.source ∪ b.source)) ∪ newPoints a b r)
    (y : N) (he : g y = g x) : y = x := by
  have hxnew : x ∉ newPoints a b r := fun h => hx (Or.inr h)
  rcases (whole_final_fibers a b D f g r hr hab hclean hstart hexit hstartD hexitD
    htrace hlocal hfixed y x).mp he with hf|hpair|hpair
  · by_cases hxa : x ∈ a.source
    · exact (original_fiber_unique a b D f hclean hstart hexit hstartD hexitD hxa y hf.symm).symm
    · by_cases hxb : x ∈ b.source
      · exact (original_exit_fiber_unique a b D f hclean hstart hexit hstartD hexitD hxb y hf.symm).symm
      · apply hunique x (fun hxE => hx (Or.inl ⟨hxE,fun h => h.elim hxa hxb⟩)) y hf
  · exact False.elim (hxnew (pair_right_mem_newPoints hpair))
  · exact False.elim (hxnew (pair_left_mem_newPoints hpair))

theorem new_double_data_on_newPoints
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : C(N,M)) (r : ℝ) (hr : 0 < r)
    (hab : Disjoint a.source b.source)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (hfixed : ∀ x, x ∉ a.source → g x = f x)
    (haPts : ∀ s : ℝ, s = r ∨ s = -r → (s : ℂ) ∈ a.target)
    (hbPts : ∀ s : ℝ, s = r ∨ s = -r → (s : ℂ)*Complex.I ∈ b.target)
    {x : N} (hx : x ∈ newPoints a b r) : DoubleDifferentialData g (g x) := by
  have hd (s : ℝ) (hs : s = r ∨ s = -r) :
      DoubleDifferentialData g (g (a.symm (s : ℂ))) :=
    StraightArcDoubleCharts.new_double_differential_data a b D f g r hr hab hclean
      hexit hexitD htrace hlocal hfixed s hs (haPts s hs) (hbPts s hs)
  have he (s : ℝ) (hs : s = r ∨ s = -r) :
      g (b.symm ((s : ℂ)*Complex.I)) = g (a.symm (s : ℂ)) := by
    have ha := a.map_target (haPts s hs)
    have hb := b.map_target (hbPts s hs)
    rw [hfixed _ (fun h => Set.disjoint_left.mp hab h hb),hexit _ hb,
      b.right_inv (hbPts s hs),hlocal _ ha,a.right_inv (haPts s hs)]
    apply congrArg D
    apply ((final_intersections r hr (s : ℂ) ((s : ℂ)*Complex.I)).mpr ?_).symm
    rcases hs with h|h
    · left; simp [h]
    · right; simp [h]
  simp only [newPoints,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with hx|hx|hx|hx
  · rw [hx]
    exact hd r (Or.inl rfl)
  · rw [hx]
    simpa only [Complex.ofReal_neg] using hd (-r) (Or.inr rfl)
  · rw [hx,he r (Or.inl rfl)]
    exact hd r (Or.inl rfl)
  · rw [hx]
    have hh := hd (-r) (Or.inr rfl)
    rw [← he (-r) (Or.inr rfl)] at hh
    simpa only [Complex.ofReal_neg] using hh

/-- A genuine Casson move preserves the complete normal-crossing class of
the whole immersed surface. Both old double data and all four new exceptional
source points are accounted for; ordinary charts follow from the actual
global immersion, and the final whole-image atlas is constructed. -/
theorem final_normal_data
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    [ChartedSpace Ambient M] [IsManifold 𝓘(ℝ,Ambient) ∞ M]
    (a b : OpenPartialHomeomorph N ℂ) (D : OpenPartialHomeomorph Ambient M)
    (f g : C(N,M)) (r : ℝ) (hr : 0 < r) {K E : Set N}
    (hK : IsClosed K) (hKa : K ⊆ a.source) (hE : E.Finite)
    (hfixK : ∀ x, x ∉ K → g x = f x)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ g)
    (hgimm : ∀ x, IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) g x)
    (hgclosed : IsClosedMap g)
    (hunique : ∀ x ∉ E, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E, DoubleDifferentialData f (f x))
    (hab : Disjoint a.source b.source)
    (hclean : f ⁻¹' D.target ⊆ a.source ∪ b.source)
    (hstart : ∀ x ∈ a.source, f x = D (0,a x))
    (hexit : ∀ x ∈ b.source, f x = D (exitSheet (b x)))
    (hstartD : ∀ x ∈ a.source, (0,a x) ∈ D.source)
    (hexitD : ∀ x ∈ b.source, exitSheet (b x) ∈ D.source)
    (htrace : ∀ x ∈ a.source, move r hr 1 (a x) ∈ D.source)
    (hlocal : ∀ x ∈ a.source, g x = D (move r hr 1 (a x)))
    (haPts : ∀ s : ℝ, s = r ∨ s = -r → (s : ℂ) ∈ a.target)
    (hbPts : ∀ s : ℝ, s = r ∨ s = -r → (s : ℂ)*Complex.I ∈ b.target) :
    ∃ E' : Set N, E'.Finite ∧
      (∀ x ∉ E', ∀ y, g y = g x → y = x) ∧
      (∀ x ∈ E', DoubleDifferentialData g (g x)) ∧
      ∀ y ∈ range g, ∃ (c : OpenPartialHomeomorph Ambient M) (crossing : Bool),
        (0 : Ambient) ∈ c.source ∧ c 0 = y ∧
        ∀ p ∈ c.source, c p ∈ range g ↔
          p ∈ Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing := by
  let E' := (E \ (a.source ∪ b.source)) ∪ newPoints a b r
  have hE' : E'.Finite := hE.sdiff.union (finite_newPoints a b r)
  have hfixed (x : N) (hx : x ∉ a.source) : g x = f x := hfixK x (fun hk => hx (hKa hk))
  have hu : ∀ x ∉ E', ∀ y, g y = g x → y = x := by
    intro x hx y he
    exact unique_off_final_exception a b D f g r hr hab hclean hstart hexit hstartD hexitD
      htrace hlocal hfixed hunique hx y he
  have hd : ∀ x ∈ E', DoubleDifferentialData g (g x) := by
    intro x hx
    rcases hx with hx|hx
    · exact old_double_data_preserved a b D f g r hr hK hKa hfixK hclean hstart hstartD
        htrace hlocal x hx.2 (hdouble x hx.1)
    · exact new_double_data_on_newPoints a b D f g r hr hab hclean hexit hexitD htrace
        hlocal hfixed haPts hbPts hx
  exact ⟨E',hE',hu,hd,ImmersedRegularData.whole_normal_atlas_of_immersion g hgclosed hg hgimm hu hd⟩

end Poincare4D.CoreReembedding.CassonNormalPreservation
