import ManifoldArcRelativeDiskMove
import CassonNormalPreservation

/-! The same actual manifold-valued relative disk move preserves the finite
normal-crossing immersion class. The four new exceptional source points use
actual crossing derivatives and complete source fibers; old double data are
transported by uniform fixed germs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ManifoldArcRealization
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport ActualArcWholeMove ActualArcDiskClearing CassonNormalPreservation
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ ℂ H}
variable [T2Space M] [CompactlyCoherentSpace M]

def ManifoldNormalClearingResult {P : Type*} (f : N → M) (δ : P → M)
    (β : ℂ → M) (O : Set M) (U : Set N := univ) (V : Set N := univ) : Prop :=
  ∃ G : ℝ → C(N,M),
    ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => G p.1 p.2) ∧
    (∀ t x, IsDiffImmersionAt I J (G t) x) ∧
    (∀ t, IsProperMap (G t)) ∧ (∀ x, G 0 x = f x) ∧
    (∃ K : Set N, IsCompact K ∧ K ⊆ U ∧ ∀ t x, x ∉ K → G t x = f x) ∧
    ∃ a b : OpenPartialHomeomorph N ℂ,
    ∃ C : OpenPartialHomeomorph Ambient M, ∃ r : ℝ, ∃ hr : 0 < r,
      C.target⊆O ∧
      ((fun z:ℂ => C (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β) ∧
      a.source ⊆ U ∧ b.source ⊆ V ∧
      Disjoint a.source b.source ∧
      closedBall (0 : ℂ) r ⊆ a.target ∩ b.target ∧
      (∀ x ∈ a.source, (0,a x) ∈ C.source ∧ f x = C (0,a x)) ∧
      (∀ x ∈ b.source, StraightArcCassonMove.exitSheet (b x) ∈ C.source ∧
        f x = C (StraightArcCassonMove.exitSheet (b x))) ∧
      (∀ t x, x ∈ a.source → StraightArcCassonMove.move r hr t (a x) ∈ C.source ∧
        G t x = C (StraightArcCassonMove.move r hr t (a x))) ∧
      (∀ t x,x∈a.source → G t x∈O) ∧
      (∀ t x, x ∉ a.source → G t x = f x) ∧
      (∀ x ∉ a.source, ∀ᶠ y in 𝓝 x, ∀ t, G t y = f y) ∧
      (∀ x y, G 1 x = G 1 y ↔ f x = f y ∨
        StraightArcWholeMove.crossingPair a b r x y ∨ StraightArcWholeMove.crossingPair a b r y x) ∧
      (∀ x p, G 1 x = δ p ↔ x ∉ a.source ∧ f x = δ p) ∧
      (∀ p, δ p = β 0 → β 0 ∉ range (G 1)) ∧
      (∀ T : Set P, {z : N × P | z.2 ∈ T ∧ f z.1 = δ z.2}.Finite →
        (∃ p ∈ T, δ p = β 0) →
        {z : N × P | z.2 ∈ T ∧ G 1 z.1 = δ z.2}.ncard <
          {z : N × P | z.2 ∈ T ∧ f z.1 = δ z.2}.ncard) ∧
    ∃ E : Set N, E.Finite ∧
      (∀ x ∉ E, ∀ y, G 1 y = G 1 x → y = x) ∧
      (∀ x ∈ E, DoubleDifferentialData (G 1) (G 1 x))

omit [T2Space M] [CompactlyCoherentSpace M] in
theorem normal_result_of_relative_manifold_move {P : Type*}
    (f : C(N,M)) (δ : P → M) {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x ∉ E₀, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E₀, DoubleDifferentialData f (f x))
    (a b : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (C : PartialDiffeomorph 𝓘(ℝ,Ambient) J Ambient M ∞)
    (β : ℂ → M)
    (hCβ : (fun z:ℂ => C (z,0))=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] β)
    (O : Set M) (hmove : RelativeManifoldWholeDiskMoveResult f δ O a b C) {U V : Set N}
    (haU : a.source ⊆ U) (hbV : b.source ⊆ V) : ManifoldNormalClearingResult (I:=I) (J:=J) f δ β O U V := by
  obtain ⟨hCO,hab,hclean,hstart,hexit,R,_,r,hr,h4r,hR,_,K,hK,hKa,
    G,hG,hGi,hG0,hGfix,hGp,hGlocal,hGinside,hGoutside,hGF,hclear⟩ := hmove
  have hs (t : ℝ) : ContMDiff I J ∞ (G t) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let g : ℝ → C(N,M) := fun t => ⟨G t,(hs t).continuous⟩
  have haK : K ⊆ a.source := fun x hx => (hKa hx).1
  have hsmall : closedBall (0 : ℂ) r ⊆ a.target ∩ b.target :=
    fun _ hz => hR (closedBall_subset_closedBall (by linarith) hz)
  have haPts (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) ∈ a.target := by
    apply (hsmall ?_).1
    rcases hs with h|h <;> simp [h,abs_of_pos hr]
  have hbPts (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ)*Complex.I ∈ b.target := by
    apply (hsmall ?_).2
    rcases hs with h|h <;> simp [h,abs_of_pos hr]
  have ha0 : (0 : ℂ) ∈ a.target := (hsmall (by simp [hr.le])).1
  have hxa : a.symm 0 ∈ a.source := a.map_target ha0
  have hfa : f (a.symm 0) = β 0 := by
    rw [(hstart _ hxa).2]
    change C (0,a (a.symm 0)) = β 0
    have he : a (a.symm 0) = 0 := a.right_inv ha0
    exact (congrArg (fun z : ℂ => C (0,z)) he).trans (hCβ.self_of_nhdsSet ⟨0,by norm_num,by simp⟩)
  have hremoved (p : P) (hp : δ p = β 0) : β 0 ∉ range (G 1) := by
    rintro ⟨x,hx⟩
    have hxδ : G 1 x = δ p := hx.trans hp.symm
    have hfx : f x = δ p := ((hclear x p).mp hxδ).2
    have hGxa : G 1 (a.symm 0) = G 1 x :=
      (hGF _ _).mpr (Or.inl (hfa.trans (hfx.trans hp).symm))
    exact ((hclear _ p).mp (hGxa.trans hxδ)).1 hxa
  have hdecrease (T : Set P) (hT : {z : N × P | z.2 ∈ T ∧ f z.1 = δ z.2}.Finite)
      (hpoint : ∃ p ∈ T, δ p = β 0) :
      {z : N × P | z.2 ∈ T ∧ G 1 z.1 = δ z.2}.ncard <
        {z : N × P | z.2 ∈ T ∧ f z.1 = δ z.2}.ncard := by
    apply Set.ncard_lt_ncard _ hT
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro z hz
      exact ⟨hz.1,((hclear z.1 z.2).mp hz.2).2⟩
    · intro heq
      obtain ⟨p,hpT,hp⟩ := hpoint
      have hold : (a.symm 0,p) ∈ {z : N × P | z.2 ∈ T ∧ f z.1 = δ z.2} :=
        ⟨hpT,hfa.trans hp.symm⟩
      have hnew := heq.symm ▸ hold
      exact hremoved p hp ⟨a.symm 0,hnew.2.trans hp⟩
  let E := (E₀ \ (a.source∪b.source)) ∪ newPoints a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r
  have hE : E.Finite := hE₀.sdiff.union (finite_newPoints _ _ r)
  have hu : ∀ x∉E,∀ y,g 1 y=g 1 x → y=x := by
    intro x hx y he
    exact unique_off_final_exception a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
      C.toOpenPartialHomeomorph f (g 1) r hr hab hclean
      (fun x hx => (hstart x hx).2) (fun x hx => (hexit x hx).2)
      (fun x hx => (hstart x hx).1) (fun x hx => (hexit x hx).1)
      (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2)
      (hGoutside 1) hunique hx y he
  have hd : ∀ x∈E,DoubleDifferentialData (g 1) (g 1 x) := by
    intro x hx
    rcases hx with hx|hx
    · exact old_double_data_preserved a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
        C.toOpenPartialHomeomorph f (g 1) r hr hK.isClosed haK (hGfix 1) hclean
        (fun x hx => (hstart x hx).2) (fun x hx => (hstart x hx).1)
        (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2) x hx.2 (hdouble x hx.1)
    · exact new_double_data_on_newPoints a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
        C.toOpenPartialHomeomorph f (g 1) r hr hab hclean
        (fun x hx => (hexit x hx).2) (fun x hx => (hexit x hx).1)
        (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2)
        (hGoutside 1) haPts hbPts hx
  have hgerm (x : N) (hx : x∉a.source) : ∀ᶠ y in 𝓝 x,∀ t,G t y=f y := by
    have hxK : x∉K := fun hk => hx (haK hk)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact fun t => hGfix t y hy
  exact ⟨g,hG,hGi,hGp,hG0,⟨K,hK,haK.trans haU,hGfix⟩,
    a.toOpenPartialHomeomorph,b.toOpenPartialHomeomorph,C.toOpenPartialHomeomorph,r,hr,
    hCO,hCβ,haU,hbV,hab,hsmall,hstart,hexit,hGlocal,hGinside,
    hGoutside,hgerm,hGF,hclear,hremoved,hdecrease,E,hE,hu,hd⟩

/-- Actual local-germ geometric data construct the same whole-source relative
move and its final finite normal-crossing data; no final normal data are input. -/
theorem exists_actual_manifold_normal_disk_clearing_within
    {P : Type*} [TopologicalSpace P]
    [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] [CompactSpace M]
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    {β f₀ f₁ : Plane → M}
    {Uβ U₀ U₁ : Set Plane} (hUβ : IsOpen Uβ) (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hβ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ β Uβ)
    (hf₀ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₀ U₀) (hf₁ : ContMDiffOn 𝓘(ℝ,Plane) J ∞ f₁ U₁)
    (hTβ : Complex.ofReal '' Icc (0:ℝ) 1⊆Uβ) (hU₀0 : (0:Plane)∈U₀) (hU₁0 : (0:Plane)∈U₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t∈Icc (0 : ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,Plane) J β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (mfderiv 𝓘(ℝ,Plane) J f₀ 0))
    (htrans : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 0).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,Plane) J f₀ 0).toLinearMap))
    (hexit : mfderiv 𝓘(ℝ,Plane) J f₁ 0 Complex.I∉LinearMap.range (mfderiv 𝓘(ℝ,Plane) J β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I))
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha₀ : (0 : Plane)∈a₀.target) (hb₀ : (0 : Plane)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (f : C(N,M)) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I J f x) (hproper : IsProperMap f)
    (hca : ∀ x∈a₀.source,f x=f₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=f₁ (b₀ x))
    (hcenter₀ : ∀ x,f x=β 0 → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=β 1 → x=b₀.symm 0)
    (hinterior : ∀ t∈Ioo (0 : ℝ) 1,β (t : Plane)∉range f)
    (δ : P → M) (hδclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P ActualArcDiskClearing.AuxiliaryHalfPlane)
    (hδcoord : ∀ p∈d.source,δ p=β (d p).val)
    (hδfibers : ∀ p t,t∈Icc (0 : ℝ) 1 → δ p=β (t : Plane) →
      p∈d.source ∧ (d p).val=(t : Plane))
    {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x∉E₀,∀ y,f y=f x → y=x)
    (hdouble : ∀ x∈E₀,DoubleDifferentialData f (f x))
    (O : Set M) (hO : IsOpen O)
    (hOarc : ∀ t∈Icc (0:ℝ) 1,β (t:Plane)∈O)
    (U : Set N) (hU : IsOpen U) (hcenterU : a₀.symm 0∈U) :
    ManifoldNormalClearingResult (I:=I) (J:=J) f δ β O U b₀.source := by
  obtain ⟨L,a,b,C,_,_,_,haU,hbV,hCβ,hmove⟩ :=
    exists_actual_manifold_clean_disk_move_within hdim metric
      hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0 hβinj hβreg
      hstart hf₀reg htrans hexit hshared a₀ b₀ ha₀ hb₀ hab₀
      f hf himm hproper hca hcb hcenter₀ hcenter₁ hinterior
      δ hδclosed d hδcoord hδfibers O hO hOarc U hU hcenterU
  exact normal_result_of_relative_manifold_move f δ hE₀ hunique hdouble
    a b C β hCβ O hmove haU hbV

end Poincare4D.ManifoldArcRealization
