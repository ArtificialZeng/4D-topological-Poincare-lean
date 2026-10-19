import LocalRegularAmbientFactorization
import Mathlib.Topology.Compactness.Compact

noncomputable section
set_option autoImplicit false
open Set Topology Metric Function Poincare4D LashofHandleContract
open scoped ContinuousMap

namespace LashofFiniteFixedFactorization

variable {P : Type*} [TopologicalSpace P]

/-- Output of the actual local producer, before any future front or germ choice.
The source changes act on the SAME whole original collar in both directions. -/
structure FixedChart (g : RegularFamily P collar Euclidean4) (C : Set Euclidean4) where
  center : P
  V : TopologicalSpace.Opens P
  center_mem : center ∈ V
  support : Set collar
  compact_support : IsCompact support
  R : V → collar ≃ₜ collar
  continuous_forward : Continuous (fun z : V × collar => R z.1 z.2)
  continuous_inverse : Continuous (fun z : V × collar => (R z.1).symm z.2)
  base_identity : R ⟨center,center_mem⟩ = Homeomorph.refl collar
  fixed_off_support : ∀ p (x : collar), x ∉ support → R p x = x ∧ (R p).symm x = x
  L : TopologicalSpace.Opens Euclidean4
  window_subset : C ⊆ L
  source_subset : L ≤ collar
  factorization : ∀ (p : V) (x : L),
    g.eval (center,R p ⟨x.val,source_subset x.property⟩) =
      g.eval (p.val,⟨x.val,source_subset x.property⟩)

namespace FixedChart
variable {g : RegularFamily P collar Euclidean4} {C : Set Euclidean4}

/-- The chart map is the original fiber, not a chosen inverse branch. -/
def tau (c : FixedChart g C) : collar → Euclidean4 := fun x => g.eval (c.center,x)

theorem tau_isLocalHomeomorph (c : FixedChart g C) : IsLocalHomeomorph c.tau :=
  IsLocalHomeomorph.fiber_of_prod g.regular c.center

theorem tau_factorization (c : FixedChart g C) (p : c.V) (x : c.L) :
    c.tau (c.R p ⟨x.val,c.source_subset x.property⟩) =
      g.eval (p.val,⟨x.val,c.source_subset x.property⟩) := c.factorization p x

end FixedChart

/-- A chart with its ORIGINAL chosen center is produced by the actual local
source-ambient theorem; no global injectivity of g is required. -/
theorem exists_centered_chart [T2Space P] (g : RegularFamily P collar Euclidean4)
    (p₀ : P) (C : Set Euclidean4) (hC : IsCompact C) (hCU : C ⊆ collar) :
    ∃ c : FixedChart g C, c.center = p₀ := by
  have h4 : Module.finrank ℝ Euclidean4 = 4 := by simp
  obtain ⟨V,hp₀,S,hS,R,hR,hRi,hRzero,hRfix,L,hCL,hLU,hfactor⟩ :=
    LashofLocalRegularAmbient.exists_local_regular_ambient_factorization
      h4 collar g p₀ C hC hCU
  exact ⟨{
    center := p₀
    V := V
    center_mem := hp₀
    support := S
    compact_support := hS
    R := R
    continuous_forward := hR
    continuous_inverse := hRi
    base_identity := hRzero
    fixed_off_support := hRfix
    L := L
    window_subset := hCL
    source_subset := hLU
    factorization := hfactor },rfl⟩

/-- Finite fixed charts are constructed from the SAME g and fixed compact C.
All their data precede every later front domain, attaching germ or cubical map. -/
theorem exists_finite_fixed_factorization_cover [T2Space P] [CompactSpace P]
    (g : RegularFamily P collar Euclidean4)
    (C : Set Euclidean4) (hC : IsCompact C) (hCU : C ⊆ collar) :
    ∃ (s : Finset P) (c : s → FixedChart g C),
      (∀ j, (c j).center = j.val) ∧ (∀ p : P, ∃ j : s, p ∈ (c j).V) := by
  classical
  choose c hc using fun p => exists_centered_chart g p C hC hCU
  have hp (p : P) : p ∈ (c p).V := by
    have h := (c p).center_mem
    rw [hc p] at h
    exact h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => ((c p).V : Set P)) (fun p => (c p).V.isOpen)
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  refine ⟨s,fun j => c j.val,fun j => hc j.val,?_⟩
  intro p
  obtain ⟨j,hj,hpV⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨⟨j,hj⟩,hpV⟩

/-- A fixed concrete compact band with margins about the entire attaching set.
It is independent of g, all parameter choices and every later front/germ. -/
def attachingWindow : Set Euclidean4 :=
  {x | (3/4 : ℝ) ≤ |x 0| ∧ |x 0| ≤ 5/4 ∧ ‖transverse x‖ ≤ 5/4}

/-- Literal coordinate splitting; proof template from the preserved
SampleCollarRegions/CompactModelWindow coordinate arguments, rebuilt here. -/
private def splitCoordinates : Euclidean4 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0,transverse x)
  invFun z := WithLp.toLp 2 (Fin.cons z.1 z.2)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; rfl; ext i; rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk continuous_transverse
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private theorem compact_rectangle (a b : ℝ) :
    IsCompact {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
  have hp := (isCompact_Icc : IsCompact (Icc (-a) a)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) b)
  have he : splitCoordinates.symm ''
      (Icc (-a) a ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b) =
      {x : Euclidean4 | |x 0| ≤ a ∧ ‖transverse x‖ ≤ b} := by
    ext x
    constructor
    · rintro ⟨⟨s,z⟩,⟨hs,hz⟩,rfl⟩
      have ht : transverse (splitCoordinates.symm (s,z)) = z := by ext i; rfl
      exact ⟨abs_le.mpr hs,by rw [ht]; simpa only [mem_closedBall_zero_iff] using hz⟩
    · intro hx
      exact ⟨splitCoordinates x,⟨abs_le.mp hx.1,by
        rw [mem_closedBall_zero_iff]; exact hx.2⟩,splitCoordinates.symm_apply_apply x⟩
  rw [← he]
  exact hp.image splitCoordinates.symm.continuous

theorem isCompact_attachingWindow : IsCompact attachingWindow := by
  have hc : IsClosed attachingWindow :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0).abs).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
        (isClosed_le continuous_transverse.norm continuous_const))
  exact (compact_rectangle (5/4) (5/4)).of_isClosed_subset hc
    (fun _ hx => ⟨hx.2.1,hx.2.2⟩)

theorem attaching_subset_window : attaching ⊆ attachingWindow := by
  intro x hx
  refine ⟨?_,?_,?_⟩ <;> linarith [hx.1,hx.2]

theorem attachingWindow_subset_collar : attachingWindow ⊆ collar := by
  intro x hx
  refine ⟨?_,?_,?_⟩ <;> linarith [hx.1,hx.2.1,hx.2.2]

/-- The actual collar/attaching consumer needs only the original g and compact
Hausdorff parameter P. It supplies all finite chart data, not a cover premise. -/
theorem exists_finite_attaching_factorization_cover [T2Space P] [CompactSpace P]
    (g : RegularFamily P collar Euclidean4) :
    ∃ (s : Finset P) (c : s → FixedChart g attachingWindow),
      (∀ j, (c j).center = j.val) ∧ (∀ p : P, ∃ j : s, p ∈ (c j).V) :=
  exists_finite_fixed_factorization_cover g attachingWindow
    isCompact_attachingWindow attachingWindow_subset_collar

end LashofFiniteFixedFactorization
