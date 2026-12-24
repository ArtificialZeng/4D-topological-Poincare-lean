import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalEditBookkeeping4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SingleCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Signed effects of compactly supported sheet edits, including exact
mixed-label preservation for the stationary-disc clearance moves. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem p1a_transverseSign_congr_nhds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y =
      manifoldTransverseSign4D orient α' β' x y := by
  have hx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hx]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  rw [(hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq,
    (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq]

/-- Complete pointwise support tracking: no old or new point is moved
from or to the exterior of the support. -/
def CoreEditSupported {X M : Type*} (f g : X → M) (U : Set M) : Prop :=
  ∀ x, g x = f x ∨ (f x ∈ U ∧ g x ∈ U)

lemma CoreEditSupported.eq_of_old_outside {X M : Type*} {f g : X → M} {U : Set M}
    (h : CoreEditSupported f g U) {x : X} (hx : f x ∉ U) : g x = f x :=
  (h x).resolve_right (fun h => hx h.1)

lemma CoreEditSupported.eq_of_new_outside {X M : Type*} {f g : X → M} {U : Set M}
    (h : CoreEditSupported f g U) {x : X} (hx : g x ∉ U) : g x = f x :=
  (h x).resolve_right (fun h => hx h.2)

lemma CoreEditSupported.outside_iff {X M : Type*} {f g : X → M} {U : Set M}
    (h : CoreEditSupported f g U) (x : X) : g x ∉ U ↔ f x ∉ U := by
  constructor <;> intro hx
  · rwa [h.eq_of_new_outside hx] at hx
  · rw [h.eq_of_old_outside hx]; exact hx

/-- A local supported edit with no old or new signed point changes
is a signed replacement with empty deletion/insertion sets. -/
theorem SignedLocalReplacement.of_eq {α : Type*} {S T : Set α} {s t : α → ℤ}
    (h : T = S) (hs : ∀ x ∈ S, t x = s x) :
    SignedLocalReplacement S T s t := by
  subst T
  refine ⟨∅,∅,Set.empty_subset _,IsAlgebraicallyBalanced.empty _,IsAlgebraicallyBalanced.empty _,
    Set.disjoint_empty _,by simp,?_⟩
  intro x hx
  exact hs x hx.1

/-- The coincidence decomposition into a deleted supported part, the
unchanged outside part, and a new supported part is exact. -/
theorem SignedLocalReplacement.of_supported_coincidences
    {X Y M : Type*} {f f' : X → M} {g g' : Y → M} {U : Set M}
    (hf : CoreEditSupported f f' U) (hg : CoreEditSupported g g' U)
    (C : Set (X × Y)) (s t : (X × Y) → ℤ)
    (hdel : IsAlgebraicallyBalanced {p | p ∈ C ∧ f p.1 = g p.2 ∧ f p.1 ∈ U} s)
    (hadd : IsAlgebraicallyBalanced {p | p ∈ C ∧ f' p.1 = g' p.2 ∧ f' p.1 ∈ U} t)
    (hsgn : ∀ p ∈ C, f p.1 = g p.2 → f p.1 ∉ U → t p = s p) :
    SignedLocalReplacement {p | p ∈ C ∧ f p.1 = g p.2}
      {p | p ∈ C ∧ f' p.1 = g' p.2} s t := by
  let S : Set (X × Y) := {p | p ∈ C ∧ f p.1 = g p.2}
  let D : Set (X × Y) := {p | p ∈ C ∧ f p.1 = g p.2 ∧ f p.1 ∈ U}
  let A : Set (X × Y) := {p | p ∈ C ∧ f' p.1 = g' p.2 ∧ f' p.1 ∈ U}
  have hStay : S \ D = {p | p ∈ C ∧ f p.1 = g p.2 ∧ f p.1 ∉ U} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1.1,hp.1.2,fun h => hp.2 ⟨hp.1.1,hp.1.2,h⟩⟩
    · intro hp
      exact ⟨⟨hp.1,hp.2.1⟩,fun h => hp.2.2 h.2.2⟩
  refine ⟨D,A,fun p hp => ⟨hp.1,hp.2.1⟩,hdel,hadd,?_,?_,?_⟩
  · rw [hStay]
    exact Set.disjoint_left.mpr fun p hp hq => hp.2.2
      ((hf.eq_of_old_outside hp.2.2) ▸ hq.2.2)
  · rw [hStay]
    ext p
    constructor
    · intro hp
      by_cases hU : f' p.1 ∈ U
      · exact Or.inr ⟨hp.1,hp.2,hU⟩
      · have hgU : g' p.2 ∉ U := hp.2 ▸ hU
        exact Or.inl ⟨hp.1,(hf.eq_of_new_outside hU).symm.trans
          (hp.2.trans (hg.eq_of_new_outside hgU)),(hf.outside_iff _).mp hU⟩
    · rintro (hp | hp)
      · have hgU : g p.2 ∉ U := hp.2.1 ▸ hp.2.2
        exact ⟨hp.1,(hf.eq_of_old_outside hp.2.2).trans
          (hp.2.1.trans (hg.eq_of_old_outside hgU).symm)⟩
      · exact ⟨hp.1,hp.2.1⟩
  · intro p hp
    rw [hStay] at hp
    exact hsgn p hp.1 hp.2.1 hp.2.2

/-- Outside the compact support, the entire old triple-free tagged
core family is unchanged. -/
theorem no_triple_of_supported_edit {X M : Type*} {f g : X → M} {U : Set M}
    (he : CoreEditSupported f g U)
    (hold : ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → f a = f b → f a ≠ f c)
    (hinside : ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → g a ∈ U →
      g a = g b → g a ≠ g c) :
    ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → g a = g b → g a ≠ g c := by
  intro a b c hab hac hbc habEq hacEq
  by_cases ha : g a ∈ U
  · exact hinside a b c hab hac hbc ha habEq hacEq
  · have hb : g b ∉ U := habEq ▸ ha
    have hc : g c ∉ U := hacEq ▸ ha
    rw [he.eq_of_new_outside ha,he.eq_of_new_outside hb] at habEq
    rw [he.eq_of_new_outside ha,he.eq_of_new_outside hc] at hacEq
    exact hold a b c hab hac hbc habEq hacEq

section Framed
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Interior derivatives agree at every unmodified point whose old
ambient value avoids the closed support. -/
theorem CInfFramedDisc.core_germ_eq_of_supported
    {b : FramedDiskBoundary M K} {F F' : CInfFramedDisc b} {U : Set M}
    (hU : IsClosed U) (he : CoreEditSupported F.core F'.core U)
    {x : ClosedD2} (hx : x.1 ∈ OpenD2) (hOutside : F.core x ∉ U) :
    discCoreMap4D F' =ᶠ[𝓝 x.1] discCoreMap4D F := by
  have hcont : Continuous (discCoreMap4D F) :=
    F.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      (continuous_id.prodMk continuous_const))
  have hxU : discCoreMap4D F x.1 ∈ Uᶜ := by
    rw [discCoreMap4D_eq_core]; exact hOutside
  filter_upwards [Metric.isOpen_ball.mem_nhds hx,
    (hU.isOpen_compl.preimage hcont).mem_nhds hxU] with z hz hzU
  let y : ClosedD2 := ⟨z,Metric.ball_subset_closedBall hz⟩
  have h : F.core y ∉ U := by
    rw [← discCoreMap4D_eq_core]; exact hzU
  exact (discCoreMap4D_eq_core F' y).trans
    ((he.eq_of_old_outside h).trans (discCoreMap4D_eq_core F y).symm)

/-- A stationary F edit supported away from every G core changes NONE of
the mixed coincidence labels, including the distinguished diagonal point. -/
theorem Stage2BalancedDETData.mixed_unchanged_of_disc_edit
    (S : Stage2BalancedDETData P δ) (F : FFamily (P := P)) {U : Set M}
    (hU : IsClosed U)
    (hEdit : ∀ i, CoreEditSupported (S.F₁ i).core (F i).core U)
    (hG : ∀ j, Disjoint U (Set.range (S.G₁ j).core)) :
    (∀ i j (x : ClosedD2) (y : SphereS2),
      (F i).core x = (S.G₁ j).core y ↔ (S.F₁ i).core x = (S.G₁ j).core y) ∧
    (∀ i j, ∀ p : ClosedD2 × SphereS2, (S.F₁ i).core p.1 = (S.G₁ j).core p.2 →
      fgLocalSign F S.G₁ i j p = fgLocalSign S.F₁ S.G₁ i j p) := by
  have hOut (j : ι) (y : SphereS2) : (S.G₁ j).core y ∉ U :=
    fun h => Set.disjoint_left.mp (hG j) h ⟨y,rfl⟩
  refine ⟨?_,?_⟩
  · intro i j x y
    constructor
    · intro h
      rw [← (hEdit i).eq_of_new_outside (h ▸ hOut j y)]
      exact h
    · intro h
      rw [(hEdit i).eq_of_old_outside (h ▸ hOut j y)]
      exact h
  · intro i j p heq
    have hx : p.1.1 ∈ OpenD2 := by
      by_contra hn
      have hnorm : ‖p.1.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h)))
      let z : BoundaryS1 := ⟨p.1.1,mem_sphere_zero_iff_norm.mpr hnorm⟩
      have hz : boundaryS1ToD2 z = p.1 := Subtype.ext rfl
      have hb : (S.F₁ i).core p.1 ∈ Set.range (P.boundary i).map := by
        rw [← hz,(S.F₁ i).core_agrees_boundary z]
        exact ⟨_,rfl⟩
      exact Set.disjoint_left.mp (S.G₁_disj_bdy j i)
        ((S.G₁ j).range_core_subset ⟨p.2,rfl⟩) (heq ▸ hb)
    exact p1a_transverseSign_congr_nhds P.orient
      (CInfFramedDisc.core_germ_eq_of_supported hU (hEdit i) hx (heq ▸ hOut j p.2))
      EventuallyEq.rfl

/-- In the stationary push phase all FG excess sets are exactly preserved,
with their signs and distinguished labels. -/
theorem Stage2BalancedDETData.mixed_signed_edits_of_disc_edit
    (S : Stage2BalancedDETData P δ) (F : FFamily (P := P)) {U : Set M}
    (hU : IsClosed U)
    (hEdit : ∀ i, CoreEditSupported (S.F₁ i).core (F i).core U)
    (hG : ∀ j, Disjoint U (Set.range (S.G₁ j).core)) :
    (∀ i, (F i).core (S.diag_dual_pt i).1.1 = (S.G₁ i).core (S.diag_dual_pt i).1.2) ∧
    (∀ i, fgLocalSign F S.G₁ i i (S.diag_dual_pt i).1 = 1) ∧
    ∀ i j, SignedLocalReplacement
      (fgLocalExcess S.F₁ S.G₁ (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalExcess F S.G₁ (fun i => (S.diag_dual_pt i).1) i j)
      (fgLocalSign S.F₁ S.G₁ i j) (fgLocalSign F S.G₁ i j) := by
  obtain ⟨hEq,hSign⟩ := S.mixed_unchanged_of_disc_edit F hU hEdit hG
  refine ⟨fun i => (hEq i i _ _).2 (S.diag_dual_pt i).2,
    fun i => (hSign i i _ (S.diag_dual_pt i).2).trans (S.diag_dual_pt_pos i),?_⟩
  intro i j
  apply SignedLocalReplacement.of_eq
  · ext p
    unfold fgLocalExcess
    simp only [Set.mem_setOf_eq,hEq i j p.1 p.2]
  · intro p hp
    exact hSign i j p hp.1

end Framed

#print axioms SignedLocalReplacement.of_supported_coincidences
#print axioms Stage2BalancedDETData.mixed_signed_edits_of_disc_edit
end Poincare4DModern.Core
