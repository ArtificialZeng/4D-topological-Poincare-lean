import ActualArcWholeMove
import CassonNormalPreservation

/-! A full actual Euclidean clean-arc Casson move preserves the proper smooth
normal-immersion class. The ambient chart, radius, source reparametrization,
remote-sheet exclusion, full trace and new normal atlas are all constructed.
Selection of clean exit arcs and control of the entire auxiliary disk are
separate remaining geometric steps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualNormalCassonMove
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport ActualArcWholeMove CassonNormalPreservation
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N]

/-- Output package only: a proper regular homotopy and the actual final
finite normal-crossing data. It is constructed below, never assumed by the
actual clean-arc theorem. -/
def NormalMoveResult (f : N → Ambient) (β : ℂ → Ambient) : Prop :=
  ∃ G : ℝ → C(N,Ambient),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,Ambient) ∞ (fun p : ℝ × N => G p.1 p.2) ∧
    (∀ t x, IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) (G t) x) ∧
    (∀ t, IsProperMap (G t)) ∧ (∀ x, G 0 x = f x) ∧
    (∃ K : Set N, IsCompact K ∧ ∀ t x, x ∉ K → G t x = f x) ∧
    ∃ a b : OpenPartialHomeomorph N ℂ,
    ∃ C : OpenPartialHomeomorph Ambient Ambient, ∃ r : ℝ, ∃ hr : 0 < r,
      (∀ z : ℂ, C (z,0) = β z) ∧
      Disjoint a.source b.source ∧
      (∀ s : ℝ, s = r ∨ s = -r → (s : ℂ) ∈ a.target) ∧
      (∀ s : ℝ, s = r ∨ s = -r → (s : ℂ)*Complex.I ∈ b.target) ∧
      (∀ x ∈ a.source, (0,a x) ∈ C.source ∧ f x = C (0,a x)) ∧
      (∀ x ∈ b.source, StraightArcCassonMove.exitSheet (b x) ∈ C.source ∧
        f x = C (StraightArcCassonMove.exitSheet (b x))) ∧
      (∀ t x, x ∈ a.source → StraightArcCassonMove.move r hr t (a x) ∈ C.source ∧
        G t x = C (StraightArcCassonMove.move r hr t (a x))) ∧
      (∀ t x, x ∉ a.source → G t x = f x) ∧
      (∀ x y, G 1 x = G 1 y ↔ f x = f y ∨
        StraightArcWholeMove.crossingPair a b r x y ∨ StraightArcWholeMove.crossingPair a b r y x) ∧
    ∃ E : Set N, E.Finite ∧
      (∀ x ∉ E, ∀ y, G 1 y = G 1 x → y = x) ∧
      (∀ x ∈ E, DoubleDifferentialData (G 1) (G 1 x)) ∧
      ∀ y ∈ range (G 1), ∃ (c : OpenPartialHomeomorph Ambient Ambient) (crossing : Bool),
        (0 : Ambient) ∈ c.source ∧ c 0 = y ∧
        ∀ p ∈ c.source, c p ∈ range (G 1) ↔
          p ∈ Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing

theorem normal_result_of_whole_move
    (f : C(N,Ambient)) {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x ∉ E₀, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E₀, DoubleDifferentialData f (f x))
    (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (D : PartialDiffeomorph 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) Ambient Ambient ∞)
    (β : ℂ → Ambient) (hDβ : ∀ z : ℂ, D (z,0) = β z)
    (hmove : WholeArcMoveResult f a₀ b₀ D) : NormalMoveResult f β := by
  obtain ⟨a,b,C,_,_,hCD,_,_,hab,_,hclean,hstart,hexit,R,_,r,hr,h4r,hR,_,K,hK,hKa,
    G,hG,hGi,hG0,hGfix,hGp,hGlocal,hGF⟩ := hmove
  have hs (t : ℝ) : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ (G t) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let g : ℝ → C(N,Ambient) := fun t => ⟨G t,(hs t).continuous⟩
  have haK : K ⊆ a.source := fun x hx => (hKa hx).1
  have haPts (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) ∈ a.target := by
    apply (hR ?_).1
    have hn : ‖(s : ℂ)‖ = r := by
      rcases hs with h|h <;> simp [h,abs_of_pos hr]
    simpa only [mem_closedBall_zero_iff,hn] using (by linarith : r ≤ R)
  have hbPts (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ)*Complex.I ∈ b.target := by
    apply (hR ?_).2
    have hn : ‖(s : ℂ)*Complex.I‖ = r := by
      rcases hs with h|h <;> simp [h,abs_of_pos hr]
    simpa only [mem_closedBall_zero_iff,hn] using (by linarith : r ≤ R)
  obtain ⟨E,hE,hu,hd,hatlas⟩ := final_normal_data a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
    C.toOpenPartialHomeomorph f (g 1) r hr hK.isClosed haK hE₀
    (hGfix 1) (hs 1) (hGi 1) (hGp 1).isClosedMap hunique hdouble hab hclean
    (fun x hx => (hstart x hx).2) (fun x hx => (hexit x hx).2)
    (fun x hx => (hstart x hx).1) (fun x hx => (hexit x hx).1)
    (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2) haPts hbPts
  exact ⟨g,hG,hGi,hGp,hG0,⟨K,hK,hGfix⟩,
    a.toOpenPartialHomeomorph,b.toOpenPartialHomeomorph,C.toOpenPartialHomeomorph,r,hr,
    (fun z => (congrFun hCD (z,0)).trans (hDβ z)),
    hab,haPts,hbPts,hstart,hexit,hGlocal,
    (fun t x hx => hGfix t x (fun hk => hx (haK hk))),hGF,E,hE,hu,hd,hatlas⟩

/-- Actual clean-arc Casson operation on an arbitrary proper smooth immersed
source in Euclidean four-space, preserving the finite normal-crossing class.
No desired ambient chart, clean neighborhood, admissible trace, or final
normal atlas appears among the hypotheses. -/
theorem exists_actual_normal_casson_move
    {β f₀ f₁ : ℂ → Ambient}
    (hβ : ContDiff ℝ ∞ β) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hβinj : InjOn (fun t : ℝ => β (t : ℂ)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ β (t : ℂ)))
    (hstart : f₀ 0 = β 0) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I ∉ LinearMap.range (fderiv ℝ β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = β (1+(u : ℂ)*Complex.I))
    (a₀ b₀ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (ha₀ : (0 : ℂ) ∈ a₀.target) (hb₀ : (0 : ℂ) ∈ b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,Ambient)) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x) (hproper : IsProperMap f)
    (hca : ∀ x ∈ a₀.source,f x = f₀ (a₀ x))
    (hcb : ∀ x ∈ b₀.source,f x = f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x = β 0 → x = a₀.symm 0)
    (hcenter₁ : ∀ x,f x = β 1 → x = b₀.symm 0)
    (hinterior : ∀ t ∈ Ioo (0 : ℝ) 1,β (t : ℂ) ∉ range f)
    {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x ∉ E₀, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E₀, DoubleDifferentialData f (f x)) :
    NormalMoveResult f β := by
  obtain ⟨L,D,hDb,hmove⟩ := exists_actual_clean_whole_arc_move hβ hf₀ hf₁ hβinj hβreg
    hstart hf₀reg htrans hexit hshared a₀ b₀ ha₀ hb₀ hab₀ f hf himm hproper hca hcb
      hcenter₀ hcenter₁ hinterior
  exact normal_result_of_whole_move f hE₀ hunique hdouble (reparamSource a₀ L) b₀ D β hDb hmove

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
/-- The constructed operation is nontrivial: it creates two distinct image
double points whose two respective original images were different. This
also checks that the retained source-chart witnesses cannot make the two
new pairs vacuous. -/
theorem two_genuinely_new_double_points (f : N → Ambient) (β : ℂ → Ambient) (h : NormalMoveResult f β) :
    ∃ g : C(N,Ambient), ∃ pPlus pMinus qPlus qMinus : N,
      g pPlus = g qPlus ∧ g pMinus = g qMinus ∧ g pPlus ≠ g pMinus ∧
      f pPlus ≠ f qPlus ∧ f pMinus ≠ f qMinus := by
  obtain ⟨G,_,_,_,_,_,a,b,C,r,hr,_,_,ha,hb,hstart,hexit,hlocal,_,hfibers,_⟩ := h
  have hpair (s : ℝ) (hs : s = r ∨ s = -r) :
      StraightArcWholeMove.crossingPair a b r (a.symm (s : ℂ)) (b.symm ((s : ℂ)*Complex.I)) := by
    refine ⟨a.map_target (ha s hs),b.map_target (hb s hs),?_⟩
    rw [a.right_inv (ha s hs),b.right_inv (hb s hs)]
    rcases hs with h|h
    · left; simp [h]
    · right; simp [h]
  have hnew (s : ℝ) (hs : s = r ∨ s = -r) :
      f (a.symm (s : ℂ)) ≠ f (b.symm ((s : ℂ)*Complex.I)) := by
    intro he
    have hsa := hstart _ (a.map_target (ha s hs))
    have hsb := hexit _ (b.map_target (hb s hs))
    have hh := C.injOn hsa.1 hsb.1 (hsa.2.symm.trans (he.trans hsb.2))
    have hz := congrArg (fun p : Ambient => p.1.re) hh
    norm_num [StraightArcCassonMove.exitSheet] at hz
  refine ⟨G 1,a.symm (r : ℂ),a.symm ((-r : ℝ) : ℂ),
    b.symm ((r : ℂ)*Complex.I),b.symm (((-r : ℝ) : ℂ)*Complex.I),
    (hfibers _ _).mpr (Or.inr (Or.inl (hpair r (Or.inl rfl)))),
    (hfibers _ _).mpr (Or.inr (Or.inl (hpair (-r) (Or.inr rfl)))),?_,
    hnew r (Or.inl rfl),hnew (-r) (Or.inr rfl)⟩
  intro he
  have hp := hlocal 1 _ (a.map_target (ha r (Or.inl rfl)))
  have hn := hlocal 1 _ (a.map_target (ha (-r) (Or.inr rfl)))
  have hh := StraightArcCassonMove.move_injective r hr 1
    (C.injOn hp.1 hn.1 (hp.2.symm.trans (he.trans hn.2)))
  rw [a.right_inv (ha r (Or.inl rfl)),a.right_inv (ha (-r) (Or.inr rfl))] at hh
  have hz := congrArg Complex.re hh
  norm_num at hz
  linarith

end Poincare4D.CoreReembedding.ActualNormalCassonMove
