import SameGMixedHitTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMixedHitContinuation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical

/-- Whole-source compact exhaustion for a genuine parameterized family. No
new-hit enumeration or perturbed-family exclusion is a premise. O may be
empty, so the no-old-intersection case is retained. -/
theorem uniform_mixed_hit_exhaustion {X : Type} [TopologicalSpace X] [T2Space X]
    (family : ℂ → ℂ → X) (g : ℂ → X) (rho : ℝ) (hrho : 0 < rho)
    (hfamily : Continuous (fun p : ball (0 : ℂ) rho × ℂ => family p.1.val p.2))
    (hg : Continuous g) (S C : Set ℂ) (hS : IsCompact S) (hC : IsCompact C)
    (O : Set (ℂ × ℂ)) (hO : IsOpen O)
    (hzero : ∀ z ∈ S, ∀ y ∈ C, family 0 z = g y → (z,y) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε < rho ∧
      ∀ v ∈ ball (0 : ℂ) ε, ∀ z ∈ S, ∀ y ∈ C,
        family v z = g y → (z,y) ∈ O := by
  let B := ball (0 : ℂ) rho
  let v0 : B := ⟨0,mem_ball_self hrho⟩
  let K : Set (ℂ × ℂ) := (S ×ˢ C) ∩ Oᶜ
  have hK : IsCompact K := (hS.prod hC).inter_right hO.isClosed_compl
  let W : Set (B × (ℂ × ℂ)) := {p | family p.1.val p.2.1 ≠ g p.2.2}
  have hW : IsOpen W := by
    have hl : Continuous (fun p : B × (ℂ × ℂ) => family p.1.val p.2.1) :=
      hfamily.comp (continuous_fst.prodMk continuous_snd.fst)
    have hr : Continuous (fun p : B × (ℂ × ℂ) => g p.2.2) := hg.comp continuous_snd.snd
    exact (isClosed_eq hl hr).isOpen_compl
  have hbase : ({v0} : Set B) ×ˢ K ⊆ W := by
    rintro ⟨v,p⟩ ⟨hv,hp⟩ he
    have he0 : v=v0 := mem_singleton_iff.mp hv
    subst v
    exact hp.2 (hzero p.1 hp.1.1 p.2 hp.1.2 he)
  obtain ⟨u,w,hu,_hw,h0,hKw,huw⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({v0} : Set B)) hK hW hbase
  obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton v0)))
  let ε := min d rho / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε < d := by dsimp [ε]; have := min_le_left d rho; linarith
  have hερ : ε < rho := by dsimp [ε]; have := min_le_right d rho; linarith
  refine ⟨ε,hε,hερ,?_⟩
  intro v hv z hz y hy he
  have hvρ : v ∈ B := ball_subset_ball (le_of_lt hερ) hv
  let v' : B := ⟨v,hvρ⟩
  have hvu : v' ∈ u := by
    apply hdsub
    change dist v (0 : ℂ) < d
    exact (mem_ball.mp hv).trans hεd
  by_contra hn
  exact (huw (show (v', (z,y)) ∈ u ×ˢ w from ⟨hvu,hKw ⟨⟨hz,hy⟩,hn⟩⟩)) he

/-- The SAME requested ambient open set contains every small-parameter whole
compact source image. Only its actual zero image is used, never desired
perturbed image containment. -/
theorem uniform_compact_family_image {X : Type} [TopologicalSpace X]
    (family : ℂ → ℂ → X) (rho : ℝ) (hrho : 0 < rho)
    (hfamily : Continuous (fun p : ball (0 : ℂ) rho × ℂ => family p.1.val p.2))
    (S : Set ℂ) (hS : IsCompact S) (U : Set X) (hU : IsOpen U)
    (hzero : family 0 '' S ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < rho ∧
      ∀ v ∈ ball (0 : ℂ) ε, family v '' S ⊆ U := by
  let B := ball (0 : ℂ) rho
  let v0 : B := ⟨0,mem_ball_self hrho⟩
  let W : Set (B × ℂ) := (fun p => family p.1.val p.2) ⁻¹' U
  have hW : IsOpen W := hU.preimage hfamily
  have hbase : ({v0} : Set B) ×ˢ S ⊆ W := by
    rintro ⟨v,z⟩ ⟨hv,hz⟩
    have he0 : v=v0 := mem_singleton_iff.mp hv
    subst v
    exact hzero ⟨z,hz,rfl⟩
  obtain ⟨u,w,hu,_hw,h0,hSw,huw⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({v0} : Set B)) hS hW hbase
  obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton v0)))
  let ε := min d rho / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε < d := by dsimp [ε]; have := min_le_left d rho; linarith
  have hερ : ε < rho := by dsimp [ε]; have := min_le_right d rho; linarith
  refine ⟨ε,hε,hερ,?_⟩
  intro v hv q hq
  obtain ⟨z,hz,rfl⟩ := hq
  have hvρ : v ∈ B := ball_subset_ball (le_of_lt hερ) hv
  let v' : B := ⟨v,hvρ⟩
  have hvu : v' ∈ u := by
    apply hdsub
    change dist v (0 : ℂ) < d
    exact (mem_ball.mp hv).trans hεd
  exact huw (show (v',z) ∈ u ×ˢ w from ⟨hvu,hSw hz⟩)

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.uniform_mixed_hit_exhaustion
#print axioms Poincare4D.ActualSameGMixedHitContinuation.uniform_compact_family_image
