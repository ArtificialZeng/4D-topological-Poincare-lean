import ActualNormalCassonMove
import ActualArcDiskClearing

/-! The same actual Casson family both deletes whole auxiliary-disk
intersections and preserves the finite normal-crossing immersion class.
The genuine half-plane source chart remains a geometric input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualNormalDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open ActualArcCassonTransport ActualArcWholeMove ActualArcDiskClearing CassonNormalPreservation
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N]

/-- Output only: one family simultaneously carries all clearing and normal
immersion conclusions. In particular the disk conclusion and normal atlas
cannot be witnessed by different final maps. -/
def ClearingResult {P : Type*} (f : N → Ambient) (δ : P → Ambient)
    (β : ℂ → Ambient) (U : Set N := univ) (V : Set N := univ) : Prop :=
  ∃ G : ℝ → C(N,Ambient),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,Ambient) ∞ (fun p : ℝ × N => G p.1 p.2) ∧
    (∀ t x, IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) (G t) x) ∧
    (∀ t, IsProperMap (G t)) ∧ (∀ x, G 0 x = f x) ∧
    (∃ K : Set N, IsCompact K ∧ K ⊆ U ∧ ∀ t x, x ∉ K → G t x = f x) ∧
    ∃ a b : OpenPartialHomeomorph N ℂ,
    ∃ C : OpenPartialHomeomorph Ambient Ambient, ∃ r : ℝ, ∃ hr : 0 < r,
      (∀ z : ℂ, C (z,0) = β z) ∧
      a.source ⊆ U ∧ b.source ⊆ V ∧
      Disjoint a.source b.source ∧
      closedBall (0 : ℂ) r ⊆ a.target ∩ b.target ∧
      (∀ x ∈ a.source, (0,a x) ∈ C.source ∧ f x = C (0,a x)) ∧
      (∀ x ∈ b.source, StraightArcCassonMove.exitSheet (b x) ∈ C.source ∧
        f x = C (StraightArcCassonMove.exitSheet (b x))) ∧
      (∀ t x, x ∈ a.source → StraightArcCassonMove.move r hr t (a x) ∈ C.source ∧
        G t x = C (StraightArcCassonMove.move r hr t (a x))) ∧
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
      (∀ x ∈ E, DoubleDifferentialData (G 1) (G 1 x)) ∧
      ∀ y ∈ range (G 1), ∃ (c : OpenPartialHomeomorph Ambient Ambient) (crossing : Bool),
        (0 : Ambient) ∈ c.source ∧ c 0 = y ∧
        ∀ p ∈ c.source, c p ∈ range (G 1) ↔
          p ∈ Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing

omit [T2Space N] [IsManifold 𝓘(ℝ,ℂ) ∞ N] in
/-- Enlarge the permitted source regions without changing the witnessing
family, its disk deletion, its normal data, or its strict count decrease. -/
theorem clearing_result_mono {P : Type*} {f : N → Ambient} {δ : P → Ambient}
    {β : ℂ → Ambient} {U V U' V' : Set N}
    (h : ClearingResult f δ β U V) (hU : U ⊆ U') (hV : V ⊆ V') :
    ClearingResult f δ β U' V' := by
  obtain ⟨G,hG,hGi,hGp,hG0,hK,a,b,C,r,hr,hCβ,haU,hbV,hrest⟩ := h
  obtain ⟨K,hK,hKU,hfix⟩ := hK
  exact ⟨G,hG,hGi,hGp,hG0,⟨K,hK,hKU.trans hU,hfix⟩,a,b,C,r,hr,hCβ,haU.trans hU,hbV.trans hV,hrest⟩

theorem clearing_result_of_whole_disk_move {P : Type*}
    (f : C(N,Ambient)) (δ : P → Ambient) {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x ∉ E₀, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E₀, DoubleDifferentialData f (f x))
    (a b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (C : PartialDiffeomorph 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) Ambient Ambient ∞)
    (β : ℂ → Ambient) (hCβ : ∀ z : ℂ, C (z,0) = β z)
    (hmove : WholeDiskMoveResult f δ a b C) {U V : Set N}
    (haU : a.source ⊆ U) (hbV : b.source ⊆ V) : ClearingResult f δ β U V := by
  obtain ⟨hab,hclean,hstart,hexit,R,_,r,hr,h4r,hR,_,K,hK,hKa,
    G,hG,hGi,hG0,hGfix,hGp,hGlocal,hGF,hclear⟩ := hmove
  have hs (t : ℝ) : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ (G t) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let g : ℝ → C(N,Ambient) := fun t => ⟨G t,(hs t).continuous⟩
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
    exact (congrArg (fun z : ℂ => C (0,z)) he).trans (hCβ 0)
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
  obtain ⟨E,hE,hu,hd,hatlas⟩ := final_normal_data a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
    C.toOpenPartialHomeomorph f (g 1) r hr hK.isClosed haK hE₀
    (hGfix 1) (hs 1) (hGi 1) (hGp 1).isClosedMap hunique hdouble hab hclean
    (fun x hx => (hstart x hx).2) (fun x hx => (hexit x hx).2)
    (fun x hx => (hstart x hx).1) (fun x hx => (hexit x hx).1)
    (fun x hx => (hGlocal 1 x hx).1) (fun x hx => (hGlocal 1 x hx).2) haPts hbPts
  have hgerm (x : N) (hx : x∉a.source) : ∀ᶠ y in 𝓝 x,∀ t,G t y=f y := by
    have hxK : x∉K := fun hk => hx (haK hk)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact fun t => hGfix t y hy
  exact ⟨g,hG,hGi,hGp,hG0,⟨K,hK,haK.trans haU,hGfix⟩,
    a.toOpenPartialHomeomorph,b.toOpenPartialHomeomorph,C.toOpenPartialHomeomorph,r,hr,
    hCβ,haU,hbV,hab,hsmall,hstart,hexit,hGlocal,
    (fun t x hx => hGfix t x (fun hk => hx (haK hk))),hgerm,hGF,hclear,hremoved,hdecrease,E,hE,hu,hd,hatlas⟩

/-- Construct the entire move from actual clean-arc geometry and genuine
auxiliary-source coordinates, and retain normal data for this same final map. -/
theorem exists_actual_normal_disk_clearing
    {P : Type*} [TopologicalSpace P]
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
    (δ : P → Ambient) (hδclosed : IsClosedMap δ)
    (d : OpenPartialHomeomorph P AuxiliaryHalfPlane)
    (hδcoord : ∀ p ∈ d.source,δ p = β (d p).val)
    (hδfibers : ∀ p t,t ∈ Icc (0 : ℝ) 1 → δ p = β (t : ℂ) →
      p ∈ d.source ∧ (d p).val = (t : ℂ))
    {E₀ : Set N} (hE₀ : E₀.Finite)
    (hunique : ∀ x ∉ E₀, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ E₀, DoubleDifferentialData f (f x)) :
    ClearingResult f δ β := by
  obtain ⟨L,a,b,C,_,_,_,_,hCβ,hmove⟩ := exists_actual_clean_disk_move
    hβ hf₀ hf₁ hβinj hβreg hstart hf₀reg htrans hexit hshared
    a₀ b₀ ha₀ hb₀ hab₀ f hf himm hproper hca hcb hcenter₀ hcenter₁ hinterior
    δ hδclosed d hδcoord hδfibers
  exact clearing_result_of_whole_disk_move f δ hE₀ hunique hdouble a b C β hCβ hmove (subset_univ _) (subset_univ _)

end Poincare4D.CoreReembedding.ActualNormalDiskClearing
