import I5XLevelCrossStep
import I3CSupportedArcAvoidance

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric MeasureTheory Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology.IndexOnePartner

variable {n : ℕ}
/-- The free coordinates in a scalar level chart. -/
def levelCoords (i : Fin (n+1)) : (Fin (n+1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))

/-- A translation supported in the hyperplane on which the scalar is fixed. -/
def levelTranslation (i : Fin (n+1)) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.insertNth i 0 (fun j => (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)))

@[simp] theorem levelTranslation_scalar (i : Fin (n+1)) (p : Fin n → ℝ) :
    levelTranslation i p i = 0 := by
  change (Fin.insertNth (α := fun _ : Fin (n+1) => (Fin n → ℝ) →L[ℝ] ℝ) i 0
    (fun j => ContinuousLinearMap.proj j) i) p = 0
  rw [Fin.insertNth_apply_same]
  rfl

@[simp] theorem levelCoords_levelTranslation (i : Fin (n+1)) (p : Fin n → ℝ) :
    levelCoords i (levelTranslation i p) = p := by
  funext j
  change (Fin.insertNth (α := fun _ : Fin (n+1) => (Fin n → ℝ) →L[ℝ] ℝ) i 0
    (fun j => ContinuousLinearMap.proj j) (i.succAbove j)) p = p j
  rw [Fin.insertNth_apply_succAbove]
  rfl

/-- The bad translations against finitely many smooth arc reads have
Hausdorff dimension at most two. The parameter may lie in any neighborhood
of zero, which allows compact protection conditions to be imposed first. -/
theorem choose_level_translation_avoiding (hn : 2 < n) {k : ℕ} {S : Set ℝ} {T : Fin k → Set ℝ}
    {f : ℝ → (Fin n → ℝ)} {g : Fin k → ℝ → (Fin n → ℝ)}
    (hf : DifferentiableOn ℝ f S) (hg : ∀ j, DifferentiableOn ℝ (g j) (T j))
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ a ∈ V, ∀ (j : Fin k), ∀ x ∈ S, ∀ y ∈ T j, f x + a ≠ g j y := by
  let Δ (j : Fin k) (z : ℝ × ℝ) := g j z.2 - f z.1
  let E (j : Fin k) := Δ j '' (S ×ˢ T j)
  have hDiff (j : Fin k) : DifferentiableOn ℝ (Δ j) (S ×ˢ T j) :=
    ((hg j).comp differentiableOn_snd (fun _ hz => hz.2)).sub
      (hf.comp differentiableOn_fst (fun _ hz => hz.1))
  have hBound (j : Fin k) : dimH (E j) ≤ 2 := by
    refine (hDiff j).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Module.finrank_prod]
  have hdim : dimH (⋃ j, E j) ≤ 2 := by
    rw [dimH_iUnion]
    exact iSup_le hBound
  have hDense : Dense (⋃ j, E j)ᶜ := dense_compl_of_dimH_lt_finrank
    (hdim.trans_lt (by simpa using hn))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a,ha,hU⟩ := hDense.inter_open_nonempty (ball 0 δ) isOpen_ball ⟨0,mem_ball_self hδ⟩
  refine ⟨a,hsub ha,?_⟩
  intro j x hx y hy he
  apply hU
  apply mem_iUnion.mpr
  refine ⟨j,(x,y),⟨hx,hy⟩,?_⟩
  change g j y - f x = a
  rw [← he]
  abel

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin (n+1) → ℝ) H} [IsManifold I ∞ M]
  [I.Boundaryless] {f : M → ℝ} {c : ℝ}

/-- A supported level-chart update adds avoidance on its new core and
keeps all already secured pairs disjoint, by the shared compact comparison. -/
theorem relative_level_cross_cell_step (hn : 2 < n) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry h))
    (hper : ∀ t s, h (t+1) s = h t s) (hlev : ∀ t s, f (h t s) = c)
    (ψ : OpenPartialHomeomorph (Fin (n+1) → ℝ) M) (i : Fin (n+1))
    (hψ : ContMDiffOn 𝓘(ℝ,Fin (n+1) → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ,Fin (n+1) → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i)
    {C N : Set (ℝ × ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N))
    (hNθ : ∀ z ∈ closure N, ∀ z' ∈ closure N, |z.1-z'.1| < 1/2)
    (hNψ : ∀ z ∈ closure N, h z.1 z.2 ∈ ψ.target)
    {Q : Set ((ℝ × ℝ) × M)} (hQ : IsOpen Q)
    (hQper : ∀ z y, (z,y) ∈ Q ↔ (z + ((1:ℝ),(0:ℝ)),y) ∈ Q)
    (hgraph : ∀ z, (z,h z.1 z.2) ∈ Q)
    {k : ℕ} (other : Fin k → ℝ → M) (T : Fin k → Set ℝ) (hT : ∀ j, IsCompact (T j))
    (hOther : ∀ j, ContMDiffOn 𝓘(ℝ) I ∞ (other j) (T j))
    {S : Set ℝ} (hS : IsCompact S)
    (hPrior : ∀ t ∈ S, ∀ j, ∀ u ∈ T j, h t 0 ≠ other j u) :
    ∃ g : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry g) ∧
      (∀ t s, g (t+1) s = g t s) ∧ (∀ t s, f (g t s) = c) ∧
      (∀ z, (z,g z.1 z.2) ∈ Q) ∧
      (∀ z, (∀ l : ℤ, z + ((l : ℝ), (0 : ℝ)) ∉ N) → g z.1 z.2 = h z.1 z.2) ∧
      ∀ t, t ∈ S ∨ (t,0) ∈ C → ∀ j, ∀ u ∈ T j, g t 0 ≠ other j u := by
  obtain ⟨F,β,τ,A,r,hr,hFs,hFper,hF₀,hFl,hFfix,hFQ,hFψ,_,_,_,hCA,_,hβ,_,_⟩ :=
    exists_level_perturbation_family hf hsm hper hlev ψ i hψ hψs hψf
      hC hN hCN hNc hNθ hNψ hQ hQper hgraph
  let p (a : Fin n → ℝ) : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) := (levelTranslation i a,0)
  have hp : Continuous p := (levelTranslation i).continuous.prodMk continuous_const
  have hp₀ : p 0 = 0 := by simp [p]
  let F₀ (z : (Fin n → ℝ) × ℝ) := F (z.2,0) (p z.1)
  have hF₀c : Continuous F₀ := hFs.continuous.comp
    ((continuous_snd.prodMk continuous_const).prodMk (hp.comp continuous_fst))
  have hnear (j : Fin k) : ∀ᶠ a : Fin n → ℝ in 𝓝 0,
      ∀ t ∈ S, ∀ u ∈ T j, F₀ (a,t) ≠ other j u := by
    let G (z : (Fin n → ℝ) × ℝ) := other j z.2
    have hG : ContinuousOn G ((univ : Set (Fin n → ℝ)) ×ˢ T j) :=
      (hOther j).continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    have hh := DGP.compact_pairs_stay_disjoint
      (V := (univ : Set (Fin n → ℝ))) isOpen_univ (mem_univ (0 : Fin n → ℝ))
      (K := S ×ˢ T j) (D := S) (D' := T j)
      (hS.prod (hT j)) subset_rfl (F := F₀) (G := G)
      hF₀c.continuousOn hG (by
        rintro ⟨t,u⟩ ⟨ht,hu⟩
        change F (t,0) (p 0) ≠ other j u
        rw [hp₀,hF₀]
        exact hPrior t ht j u hu)
    exact hh.mono fun a ha t ht u hu => ha.2 (t,u) ⟨ht,hu⟩
  let V : Set (Fin n → ℝ) := {a | ‖p a‖ < r ∧ ∀ j, ∀ t ∈ S,
    ∀ u ∈ T j, F₀ (a,t) ≠ other j u}
  have hBall : ∀ᶠ a in 𝓝 (0 : Fin n → ℝ), ‖p a‖ < r :=
    hp.continuousAt.eventually (Metric.ball_mem_nhds (p 0) hr) |>.mono
      (fun a ha => by simpa only [hp₀,Metric.mem_ball,dist_zero_right] using ha)
  have hV : V ∈ 𝓝 0 := by
    have hall := Filter.eventually_all.2 hnear
    exact hBall.and hall
  let L := levelCoords i
  let d (t : ℝ) := L (ψ.symm (h t 0))
  let e (j : Fin k) (u : ℝ) := L (ψ.symm (other j u))
  let D : Set ℝ := {t | (t,0) ∈ C}
  let E (j : Fin k) : Set ℝ := T j ∩ {u | other j u ∈ ψ.target}
  have hh0 : ContMDiff 𝓘(ℝ) I ∞ (fun t => h t 0) :=
    hsm.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hd : DifferentiableOn ℝ d D := by
    have hm := hψs.comp hh0.contMDiffOn
      (fun t ht => hNψ (t,0) (subset_closure (hCN ht)))
    apply ContDiffOn.differentiableOn (n := (⊤ : ℕ∞)) _ (by simp)
    exact contMDiffOn_iff_contDiffOn.mp (L.contDiff.contMDiff.comp_contMDiffOn hm)
  have he (j : Fin k) : DifferentiableOn ℝ (e j) (E j) := by
    have hm := hψs.comp ((hOther j).mono inter_subset_left) (fun _ hu => hu.2)
    apply ContDiffOn.differentiableOn (n := (⊤ : ℕ∞)) _ (by simp)
    exact contMDiffOn_iff_contDiffOn.mp (L.contDiff.contMDiff.comp_contMDiffOn hm)
  obtain ⟨a,ha,hBad⟩ := choose_level_translation_avoiding hn hd he hV
  have har : ‖p a‖ < r := ha.1
  let g (t s : ℝ) := F (t,s) (p a)
  refine ⟨g,hFs.comp (contDiff_id.prodMk contDiff_const).contMDiff,
    fun t s => hFper t s _,fun t s => hFl (t,s) _,fun z => hFQ _ har z,fun z hz => hFfix z _ hz,?_⟩
  intro t ht j u hu
  rcases ht with ht | ht
  · exact ha.2 j t ht u hu
  · intro hEq
    have hSrc : h t 0 ∈ ψ.target := hNψ _ (subset_closure (hCN ht))
    obtain ⟨hgT,hRead⟩ := hFψ (p a) har (t,0) hSrc
    have hjT : u ∈ E j := by
      refine ⟨hu,?_⟩
      change other j u ∈ ψ.target
      rw [← hEq]
      exact hgT
    apply hBad j t ht u hjT
    have hβ₁ : β (t,0) = 1 := hβ (hCA ht)
    have hRead' : ψ.symm (g t 0) = ψ.symm (h t 0) + levelTranslation i a := by
      simpa [g,p,hβ₁,levelTranslation_scalar] using hRead
    rw [hEq] at hRead'
    have hcoord := congrArg L hRead'
    change e j u = L (ψ.symm (h t 0) + levelTranslation i a) at hcoord
    rw [map_add] at hcoord
    simpa [d,L] using hcoord.symm

end Poincare4D.H1.Handle.I3C
