import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyExtraProbes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact source-tagged local exterior patches for a locally finite
family of foreign Whitney cores. A closed exclusion set consists of
all foreign source points outside the selected open patch balls. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Extend a locally defined smooth surface to all of Euc2 preserving
its exact coordinate germ on a specified closed ball. -/
theorem stage3_exists_global_smooth_patch
    {f : Euc 2 → M} {U : Set (Euc 2)} {c : Euc 2} {R : ℝ}
    (hR : 0 < R) (hsub : Metric.ball c (4*R) ⊆ U)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ f U) :
    ∃ g : Euc 2 → M, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ g ∧
      Set.EqOn g f (Metric.ball c (2*R)) := by
  let a := 2*R
  have ha : 0 < a := by dsimp [a]; positivity
  let qmap (q : Euc 2) := c + a • smoothClamp2DUnit (a⁻¹ • (q-c))
  have hcd : ContDiff ℝ ∞ qmap :=
    contDiff_const.add ((smoothClamp2DUnit_contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul a⁻¹)).const_smul a)
  have hqsub (q : Euc 2) : qmap q ∈ U := by
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp [qmap]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    have hc := smoothClamp2DUnit_norm_lt_two (a⁻¹ • (q-c))
    dsimp [a] at *
    nlinarith
  refine ⟨f ∘ qmap,hsm.comp_contMDiff hcd.contMDiff hqsub,?_⟩
  intro q hq
  change f (qmap q) = f q
  have hnorm : ‖a⁻¹ • (q-c)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← div_eq_inv_mul,
      div_le_iff₀ ha,one_mul]
    exact le_of_lt (by simpa [a,Metric.mem_ball,dist_eq_norm] using hq)
  congr 1
  dsimp [qmap]
  rw [smoothClamp2DUnit_eq_self hnorm,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  abel

set_option maxHeartbeats 1200000 in
/-- The foreign core family is arbitrary but actual: each source is a
compact Whitney lens, with a smooth neighborhood of its entire lens.
Only transverse strict-interior hits are allowed; simple foreign source
branches ensure exact patch isolation. The obstacle `B` can contain all
original sheets and all the guide arcs. Every foreign source point
outside the closed exclusion obstacle lies in its own tagged patch. -/
theorem stage3_exists_foreign_whitney_exact_patches
    {α : Euc 2 → M} {Uα : Set (Euc 2)} (hUα : IsOpen Uα)
    (hLUα : parabLens2D ⊆ Uα)
    (hα : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α Uα)
    {τ : Type} (β : τ → Euc 2 → M) (U : τ → Set (Euc 2))
    (hU : ∀ i, IsOpen (U i)) (hLU : ∀ i, parabLens2D ⊆ U i)
    (hβ : ∀ i, ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (β i) (U i))
    (hLF : LocallyFinite (fun i => β i '' parabLens2D))
    (htr : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D →
      IsManifoldTransverseAt 4 α (β i) p q)
    (hint : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D → α p = β i q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
    (hunique : ∀ p ∈ parabLens2D, ∀ i q j v, q ∈ parabLens2D → v ∈ parabLens2D →
      α p = β i q → α p = β j v → i=j ∧ q=v)
    {B : Set M} (hB : IsClosed B)
    (hclear : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D → α p = β i q → α p ∉ B) :
    ∃ (n : ℕ) (source : Fin n → τ × Euc 2) (surf : Fin n → Euc 2 → M)
      (c : Fin n → Euc 2) (rad : Fin n → ℝ) (Q : Set M),
      Function.Injective source ∧ (∀ j, c j = (source j).2) ∧ (∀ j, 0 < rad j) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, Metric.closedBall (c j) (rad j) ⊆ parabLensInt2D) ∧
      (∀ j, Set.EqOn (surf j) (β (source j).1) (Metric.ball (c j) (2*rad j))) ∧
      (∀ j, Disjoint (surf j '' Metric.closedBall (c j) (rad j)) B) ∧
      (∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D → α p = β i q →
        ∃ j, source j = (i,q) ∧ α p = surf j (c j)) ∧
      (∀ j p, p ∈ parabLens2D → ∀ y ∈ Metric.closedBall (c j) (rad j),
        α p = surf j y → p ∈ parabLensInt2D ∧ y = c j) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        IsManifoldTransverseAt 4 α (surf j) p y) ∧
      (∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧
        py.2 ∈ Metric.closedBall (c j) (rad j) ∧ α py.1 = surf j py.2}.Finite) ∧
      (∀ j₁ j₂, ∀ y₁ ∈ Metric.closedBall (c j₁) (rad j₁),
        ∀ y₂ ∈ Metric.closedBall (c j₂) (rad j₂),
        (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → surf j₁ y₁ = surf j₂ y₂ →
        ∀ p ∈ parabLens2D, α p ≠ surf j₁ y₁) ∧
      IsClosed Q ∧ Disjoint (α '' parabLens2D) Q ∧
      (∀ i q, q ∈ parabLens2D → β i q ∉ Q →
        ∃ j, (source j).1 = i ∧ q ∈ Metric.ball (c j) (rad j)) := by
  classical
  let J : Set τ := {i | ((β i '' parabLens2D) ∩ (α '' parabLens2D)).Nonempty}
  have hJ : J.Finite := hLF.finite_nonempty_inter_compact
    (isCompact_parabLens2D.image_of_continuousOn (hα.continuousOn.mono hLUα))
  let H (i : τ) : Set (Euc 2 × Euc 2) := {pq | pq.1 ∈ parabLens2D ∧
    pq.2 ∈ parabLens2D ∧ α pq.1 = β i pq.2}
  have hH (i : τ) : (H i).Finite := finite_manifold_transverse_intersections
    (by norm_num : 2+2=4) isCompact_parabLens2D hUα hLUα hα
    isCompact_parabLens2D (hU i) (hLU i) (hβ i) (fun p hp q hq => htr p hp i q hq)
  let T : Set (τ × Euc 2) := {a | ∃ p ∈ parabLens2D, a.2 ∈ parabLens2D ∧ α p = β a.1 a.2}
  have hT : T.Finite := by
    refine (hJ.biUnion (fun i _ => (hH i).image (fun pq : Euc 2 × Euc 2 => (i,pq.2)))).subset ?_
    rintro ⟨i,q⟩ ⟨p,hp,hq,he⟩
    have hi : i ∈ J := ⟨α p,⟨q,hq,he.symm⟩,⟨p,hp,rfl⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,⟨(p,q),⟨hp,hq,he⟩,rfl⟩⟩
  let Z (a : τ × Euc 2) := Prod.snd '' {b ∈ T | b.2 ≠ a.2}
  have hZ (a : τ × Euc 2) : (Z a).Finite := (hT.subset (fun _ h => (by exact h.1))).image _
  let V (a : τ × Euc 2) := U a.1 ∩ parabLensInt2D ∩ (Z a)ᶜ ∩ (β a.1) ⁻¹' Bᶜ
  have hV (a : τ × Euc 2) : IsOpen (V a) := by
    have hO : IsOpen (U a.1 ∩ parabLensInt2D ∩ (Z a)ᶜ) :=
      ((hU a.1).inter isOpen_parabLensInt2D).inter (hZ a).isClosed.isOpen_compl
    exact ((hβ a.1).continuousOn.mono (by exact fun _ h => (by exact h.1.1))).isOpen_inter_preimage hO hB.isOpen_compl
  have hcen (a : T) : a.1.2 ∈ V a.1 := by
    obtain ⟨p,hp,hq,he⟩ := a.2
    refine ⟨⟨⟨hLU a.1.1 hq,(hint p hp a.1.1 a.1.2 hq he).2⟩,?_⟩,?_⟩
    · rintro ⟨b,hb,heq⟩; exact hb.2 heq
    · have hnot := hclear p hp a.1.1 a.1.2 hq he
      simpa [← he] using hnot
  have hballs (a : T) : ∃ R > 0, Metric.ball a.1.2 (4*R) ⊆ V a.1 := by
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (hV a.1) _ (hcen a)
    exact ⟨d/4,by positivity,by rw [show 4*(d/4)=d by ring]; exact hsub⟩
  choose R hR hRsub using hballs
  have hsm (a : T) : ∃ g : Euc 2 → M,
      ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ g ∧
      Set.EqOn g (β a.1.1) (Metric.ball a.1.2 (2*R a)) :=
    stage3_exists_global_smooth_patch (hR a) ((hRsub a).trans (fun _ h => h.1.1.1)) (hβ a.1.1)
  choose g hg hgeq using hsm
  letI : Fintype T := hT.fintype
  let n := Fintype.card T
  let e : Fin n ≃ T := (Fintype.equivFin T).symm
  let a (j : Fin n) : τ × Euc 2 := (e j).1
  let c (j : Fin n) := (a j).2
  let rad (j : Fin n) := R (e j)
  let surf (j : Fin n) := g (e j)
  have ha_inj : Function.Injective a := fun j l he => e.injective (Subtype.ext he)
  have hrad (j : Fin n) : 0 < rad j := hR (e j)
  have hsub (j : Fin n) : Metric.closedBall (c j) (rad j) ⊆ V (a j) :=
    (Metric.closedBall_subset_ball (by linarith [hrad j])).trans (hRsub (e j))
  have heq (j : Fin n) : Set.EqOn (surf j) (β (a j).1) (Metric.ball (c j) (2*rad j)) := hgeq (e j)
  have hEq (j : Fin n) (q : Euc 2) (hq : q ∈ Metric.closedBall (c j) (rad j)) :
      surf j q = β (a j).1 q :=
    heq j (Metric.closedBall_subset_ball (by linarith [hrad j]) hq)
  have hqL (j : Fin n) (q : Euc 2) (hq : q ∈ Metric.closedBall (c j) (rad j)) : q ∈ parabLens2D :=
    parabLensInt2D_subset_parabLens2D (hsub j hq).1.1.2
  have hcov (p : Euc 2) (hp : p ∈ parabLens2D) (i : τ) (q : Euc 2) (hq : q ∈ parabLens2D)
      (h : α p = β i q) : ∃ j, a j = (i,q) ∧ α p = surf j (c j) := by
    have ht : (i,q) ∈ T := ⟨p,hp,hq,h⟩
    let j := e.symm ⟨(i,q),ht⟩
    have hj : a j = (i,q) := congrArg Subtype.val (e.apply_symm_apply ⟨(i,q),ht⟩)
    refine ⟨j,hj,?_⟩
    rw [hEq j _ (Metric.mem_closedBall_self (hrad j).le)]
    simpa [c,hj] using h
  have hexact (j : Fin n) (p : Euc 2) (hp : p ∈ parabLens2D) (y : Euc 2)
      (hy : y ∈ Metric.closedBall (c j) (rad j)) (h : α p = surf j y) :
      p ∈ parabLensInt2D ∧ y = c j := by
    have h' := h.trans (hEq j y hy)
    have hpint := (hint p hp (a j).1 y (hqL j y hy) h').1
    refine ⟨hpint,?_⟩
    by_contra hne
    exact (hsub j hy).1.2 ⟨((a j).1,y),⟨⟨p,hp,hqL j y hy,h'⟩,hne⟩,rfl⟩
  let Q := ⋃ i, β i '' (parabLens2D \ ⋃ j : {j : Fin n // (a j).1=i}, Metric.ball (c j.1) (rad j.1))
  have hQ : IsClosed Q := by
    refine (hLF.subset (fun i => Set.image_mono Set.diff_subset)).isClosed_iUnion ?_
    intro i
    have hO : IsOpen (⋃ j : {j : Fin n // (a j).1=i}, Metric.ball (c j.1) (rad j.1)) :=
      isOpen_iUnion (fun _ => Metric.isOpen_ball)
    have hc := isCompact_parabLens2D.diff hO
    exact (hc.image_of_continuousOn ((hβ i).continuousOn.mono (Set.diff_subset.trans (hLU i)))).isClosed
  refine ⟨n,a,surf,c,rad,Q,ha_inj,fun _ => rfl,hrad,fun j => hg (e j),
    fun j q hq => (hsub j hq).1.1.2,heq,?_,hcov,hexact,?_,?_,?_,hQ,?_,?_⟩
  · intro j
    apply Set.disjoint_left.mpr
    rintro x ⟨q,hq,rfl⟩ hx
    exact (hsub j hq).2 (by rw [← hEq j q hq]; exact hx)
  · intro j p hp y hy h
    have hh := htr p hp (a j).1 y (hqL j y hy) (h.trans (hEq j y hy))
    have hEv : surf j =ᶠ[𝓝 y] β (a j).1 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith [hrad j]) hy)) (heq j)
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ α) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ surf j) y).toLinearMap = ⊤
    rw [(hEv.fun_comp (chartAt Euc4 (α p))).fderiv_eq]
    exact hh
  · intro j
    refine (hH (a j).1).subset ?_
    rintro ⟨p,q⟩ ⟨hp,hq,h⟩
    exact ⟨hp,hqL j q hq,h.trans (hEq j q hq)⟩
  · intro j₁ j₂ y₁ hy₁ y₂ hy₂ hn he p hp hh
    have h₁ := hexact j₁ p hp y₁ hy₁ hh
    have h₂ := hexact j₂ p hp y₂ hy₂ (hh.trans he)
    have hsame := hunique p hp (a j₁).1 y₁ (a j₂).1 y₂ (hqL j₁ y₁ hy₁) (hqL j₂ y₂ hy₂)
      (hh.trans (hEq j₁ y₁ hy₁)) ((hh.trans he).trans (hEq j₂ y₂ hy₂))
    have hj : j₁ = j₂ := ha_inj (Prod.ext hsame.1 (h₁.2.symm.trans (hsame.2.trans h₂.2)))
    exact hn.elim (fun h => h hj) (fun h => h hsame.2)
  · apply Set.disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ hx
    obtain ⟨i,⟨q,hq,he⟩⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj,_⟩ := hcov p hp i q hq.1 he.symm
    have hi : (a j).1=i := congrArg Prod.fst hj
    apply hq.2
    exact Set.mem_iUnion.mpr ⟨⟨j,hi⟩,by rw [show c j = q from congrArg Prod.snd hj]; exact Metric.mem_ball_self (hrad j)⟩
  · intro i q hq hn
    by_contra he
    push Not at he
    apply hn
    exact Set.mem_iUnion.mpr ⟨i,⟨q,⟨hq,fun h => by
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact he j.1 j.2 hj⟩,rfl⟩⟩

#print axioms stage3_exists_global_smooth_patch
#print axioms stage3_exists_foreign_whitney_exact_patches

end Poincare4DModern.Core
