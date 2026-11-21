import I5XLevelTranslation
import I5XCollarInteriorAtlas
import DGPCompactCompare

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology.IndexOnePartner

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin 5 → ℝ) H} [IsManifold I ∞ M]
  [I.Boundaryless]
  {f : M → ℝ} {c : ℝ}

/-- A supported level-chart update adds avoidance on its new core and
keeps all already secured pairs disjoint, by the shared compact comparison. -/
theorem level_cross_cell_step (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry h))
    (hper : ∀ t s, h (t+1) s = h t s) (hlev : ∀ t s, f (h t s) = c)
    (ψ : OpenPartialHomeomorph (Fin 5 → ℝ) M) (i : Fin 5)
    (hψ : ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ,Fin 5 → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i)
    {C N : Set (ℝ × ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N))
    (hNθ : ∀ z ∈ closure N, ∀ z' ∈ closure N, |z.1-z'.1| < 1/2)
    (hNψ : ∀ z ∈ closure N, h z.1 z.2 ∈ ψ.target)
    {Q : Set ((ℝ × ℝ) × M)} (hQ : IsOpen Q)
    (hQper : ∀ z y, (z,y) ∈ Q ↔ (z + ((1:ℝ),(0:ℝ)),y) ∈ Q)
    (hgraph : ∀ z, (z,h z.1 z.2) ∈ Q)
    {k : ℕ} (other : Fin k → ℝ → M) (hOther : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (other j))
    {S : Set ℝ} (hS : IsCompact S)
    (hPrior : ∀ t ∈ S, ∀ j, ∀ u ∈ Icc (0:ℝ) 1, h t 0 ≠ other j u) :
    ∃ g : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry g) ∧
      (∀ t s, g (t+1) s = g t s) ∧ (∀ t s, f (g t s) = c) ∧
      (∀ z, (z,g z.1 z.2) ∈ Q) ∧
      ∀ t, t ∈ S ∨ (t,0) ∈ C → ∀ j, ∀ u ∈ Icc (0:ℝ) 1, g t 0 ≠ other j u := by
  obtain ⟨F,β,τ,A,r,hr,hFs,hFper,hF₀,hFl,_,hFQ,hFψ,_,_,_,hCA,_,hβ,_,_⟩ :=
    exists_level_perturbation_family hf hsm hper hlev ψ i hψ hψs hψf
      hC hN hCN hNc hNθ hNψ hQ hQper hgraph
  let p (a : Fin 4 → ℝ) : (Fin 5 → ℝ) × (Fin 5 → ℝ) := (levelTranslation i a,0)
  have hp : Continuous p := (levelTranslation i).continuous.prodMk continuous_const
  have hp₀ : p 0 = 0 := by simp [p]
  let F₀ (z : (Fin 4 → ℝ) × ℝ) := F (z.2,0) (p z.1)
  have hF₀c : Continuous F₀ := hFs.continuous.comp
    ((continuous_snd.prodMk continuous_const).prodMk (hp.comp continuous_fst))
  have hnear (j : Fin k) : ∀ᶠ a : Fin 4 → ℝ in 𝓝 0,
      ∀ t ∈ S, ∀ u ∈ Icc (0:ℝ) 1, F₀ (a,t) ≠ other j u := by
    let G (z : (Fin 4 → ℝ) × ℝ) := other j z.2
    have hG : Continuous G := (hOther j).continuous.comp continuous_snd
    have hh := DGP.compact_pairs_stay_disjoint
      (V := (univ : Set (Fin 4 → ℝ))) isOpen_univ (mem_univ (0 : Fin 4 → ℝ))
      (K := S ×ˢ Icc (0:ℝ) 1) (D := S) (D' := Icc (0:ℝ) 1)
      (hS.prod isCompact_Icc) subset_rfl (F := F₀) (G := G)
      hF₀c.continuousOn hG.continuousOn (by
        rintro ⟨t,u⟩ ⟨ht,hu⟩
        change F (t,0) (p 0) ≠ other j u
        rw [hp₀,hF₀]
        exact hPrior t ht j u hu)
    exact hh.mono fun a ha t ht u hu => ha.2 (t,u) ⟨ht,hu⟩
  let V : Set (Fin 4 → ℝ) := {a | ‖p a‖ < r ∧ ∀ j, ∀ t ∈ S,
    ∀ u ∈ Icc (0:ℝ) 1, F₀ (a,t) ≠ other j u}
  have hBall : ∀ᶠ a in 𝓝 (0 : Fin 4 → ℝ), ‖p a‖ < r :=
    hp.continuousAt.eventually (Metric.ball_mem_nhds (p 0) hr) |>.mono
      (fun a ha => by simpa only [hp₀,Metric.mem_ball,dist_zero_right] using ha)
  have hV : V ∈ 𝓝 0 := by
    have hall := Filter.eventually_all.2 hnear
    exact hBall.and hall
  let L := levelCoords i
  let d (t : ℝ) := L (ψ.symm (h t 0))
  let e (j : Fin k) (u : ℝ) := L (ψ.symm (other j u))
  let D : Set ℝ := {t | (t,0) ∈ C}
  let E (j : Fin k) : Set ℝ := {u | other j u ∈ ψ.target}
  have hh0 : ContMDiff 𝓘(ℝ) I ∞ (fun t => h t 0) :=
    hsm.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hd : DifferentiableOn ℝ d D := by
    have hm := hψs.comp hh0.contMDiffOn
      (fun t ht => hNψ (t,0) (subset_closure (hCN ht)))
    apply ContDiffOn.differentiableOn (n := (⊤ : ℕ∞)) _ (by simp)
    exact contMDiffOn_iff_contDiffOn.mp (L.contDiff.contMDiff.comp_contMDiffOn hm)
  have he (j : Fin k) : DifferentiableOn ℝ (e j) (E j) := by
    have hm := hψs.comp (hOther j).contMDiffOn (fun _ hu => hu)
    apply ContDiffOn.differentiableOn (n := (⊤ : ℕ∞)) _ (by simp)
    exact contMDiffOn_iff_contDiffOn.mp (L.contDiff.contMDiff.comp_contMDiffOn hm)
  obtain ⟨a,ha,hBad⟩ := choose_level_translation_avoiding hd he hV
  have har : ‖p a‖ < r := ha.1
  let g (t s : ℝ) := F (t,s) (p a)
  refine ⟨g,hFs.comp (contDiff_id.prodMk contDiff_const).contMDiff,
    fun t s => hFper t s _,fun t s => hFl (t,s) _,fun z => hFQ _ har z,?_⟩
  intro t ht j u hu
  rcases ht with ht | ht
  · exact ha.2 j t ht u hu
  · intro hEq
    have hSrc : h t 0 ∈ ψ.target := hNψ _ (subset_closure (hCN ht))
    obtain ⟨hgT,hRead⟩ := hFψ (p a) har (t,0) hSrc
    have hjT : u ∈ E j := by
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

end Poincare4D.H1.Handle.I5X
