import PCTSSmoothLocal

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

/-- The actual coordinate criterion also proves relative openness in the block interior. -/
theorem openEmbedding_of_chart {n : ℕ} (sign : Fin n → Bool)
    (S : Set Ambient) (hS : IsOpen S) (f : S → FiniteKinkPlumbing.Space sign)
    (hf : Function.Injective f) (a : Option (FiniteKinkPorts.Label n))
    (F : Ambient → Ambient) (hF : ContDiffOn ℝ ∞ F S)
    (hder : ∀ q ∈ S, (fderiv ℝ F q).IsInvertible)
    (hd : ∀ q ∈ S, F q ∈ blockSrc a)
    (hform : ∀ q : S, f q = (blockMap sign a ⟨F q,hd q q.2⟩ : FiniteKinkPlumbing.Space sign)) :
    IsOpenEmbedding f := by
  have hinj : InjOn F S := by
    intro q hq q' hq' he
    have hp : (⟨F q,hd q hq⟩ : blockSrc a) = ⟨F q',hd q' hq'⟩ := Subtype.ext he
    have he' : f ⟨q,hq⟩ = f ⟨q',hq'⟩ := by rw [hform,hform,hp]
    exact congrArg Subtype.val (hf he')
  have hop := (pcs_ift_on hS hF hder).1
  have hEmb : IsOpenEmbedding (fun q : S => F q) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuousOn_iff_continuous_domRestrict.mp hF.continuousOn
    · intro q q' he
      exact Subtype.ext (hinj q.2 q'.2 he)
    · intro V hV
      have hsub : Subtype.val '' V ⊆ S := by rintro _ ⟨q,_,rfl⟩; exact q.2
      simpa only [image_image,Function.comp_def] using
        hop (Subtype.val '' V) hsub (hS.isOpenMap_subtype_val V hV)
  let jF : S → blockSrc a := fun q => ⟨F q,hd q q.2⟩
  have hj : IsOpenEmbedding jF := IsOpenEmbedding.of_comp jF
    ((blockFamily sign).isOpen_src a).isOpenEmbedding_subtypeVal hEmb
  have hg : IsOpenEmbedding (fun p : blockSrc a => (blockMap sign a p : FiniteKinkPlumbing.Space sign)) :=
    (isOpen_blockInterior sign).isOpenEmbedding_subtypeVal.comp ((blockFamily sign).emb a)
  have he : f = (fun p : blockSrc a => (blockMap sign a p : FiniteKinkPlumbing.Space sign)) ∘ jF :=
    funext hform
  rw [he]
  exact hg.comp hj

/-- The actual overlap of open coordinate sources is open. -/
theorem isOpen_overlap {X : Type*} [TopologicalSpace X] {S R : Set Ambient}
    {f : S → X} {g : R → X} (hS : IsOpen S) (hf : Continuous f) (hg : IsOpen (range g)) :
    IsOpen {p | ∃ hp : p ∈ S, f ⟨p,hp⟩ ∈ range g} := by
  have he : {p | ∃ hp : p ∈ S, f ⟨p,hp⟩ ∈ range g} =
      Subtype.val '' {p : S | f p ∈ range g} := by
    ext p
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨⟨p,hp⟩,h,rfl⟩
    · rintro ⟨p',h,rfl⟩
      exact ⟨p'.2,h⟩
  rw [he]
  exact hS.isOpenMap_subtype_val _ (hg.preimage hf)

/-- Genuine open source pieces with genuine open images glue both compatibility
directions. Global injectivity controls all reverse overlap partners. -/
theorem compatOn_open_cover {X : Type*} [TopologicalSpace X] {S R : Set Ambient}
    (f : S → X) (hf : Function.Injective f) (g : R → X) (hR : IsOpen R) (hg : IsOpenEmbedding g)
    {ι : Type*} (U : ι → Set Ambient) (hU : ∀ j, IsOpen (U j))
    (hsub : ∀ j, U j ⊆ S) (hcover : ∀ q ∈ S, ∃ j, q ∈ U j)
    (hEmb : ∀ j, IsOpenEmbedding (fun q : U j => f ⟨q,hsub j q.2⟩))
    (hcomp : ∀ j, compatOn (fun q : U j => f ⟨q,hsub j q.2⟩) g ∧
      compatOn g (fun q : U j => f ⟨q,hsub j q.2⟩)) : compatOn f g ∧ compatOn g f := by
  constructor
  · apply compatOn_of_local
    intro p q he
    obtain ⟨j,hp⟩ := hcover p p.2
    obtain ⟨τ,hτ,hτeq⟩ := (hcomp j).1
    have hO := isOpen_overlap (hU j) (hEmb j).continuous hg.isOpen_range
    have hτa : ContDiffAt ℝ ∞ τ p := hτ.contDiffAt (hO.mem_nhds ⟨hp,q,he.symm⟩)
    refine ⟨τ,hτa,?_⟩
    filter_upwards [(hU j).mem_nhds hp] with p' hp' hpS q' he'
    exact hτeq ⟨p',hp'⟩ q' he'
  · apply compatOn_of_local
    intro p q he
    obtain ⟨j,hq⟩ := hcover q q.2
    obtain ⟨τ,hτ,hτeq⟩ := (hcomp j).2
    have hO := isOpen_overlap hR hg.continuous (hEmb j).isOpen_range
    have hpO : (p : Ambient) ∈ {p | ∃ hp : p ∈ R,
        g ⟨p,hp⟩ ∈ range (fun q : U j => f ⟨q,hsub j q.2⟩)} :=
      ⟨p.2,⟨q,hq⟩,he.symm⟩
    refine ⟨τ,hτ.contDiffAt (hO.mem_nhds hpO),?_⟩
    filter_upwards [hO.mem_nhds hpO] with p' hp' hpR q' he'
    obtain ⟨_,qj,hqj⟩ := hp'
    have hsame : (⟨qj,hsub j qj.2⟩ : S) = q' := hf (hqj.trans he')
    have hval : (qj : Ambient) = (q' : Ambient) := congrArg Subtype.val hsame
    exact hval.symm.trans (hτeq ⟨p',hpR⟩ qj hqj.symm)

/-- Both canonical transitions on the WHOLE central local phase piece, after gluing
its two canonical port patches. Exactly hJ and hI are the geometric hypotheses. -/
theorem local_phase_canonical_compat (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ)
    (i : Option (FiniteKinkPorts.Label n)) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
    compatOn (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
  let U := fun j : Bool => localNeg sign k j T.coordinates τ₀
  have hU : ∀ j, IsOpen (U j) := fun j => (localDiskF_smooth T j τ₀).continuousOn.isOpen_inter_preimage
    (isOpen_localPhaseNeg _ _ _ _) (isOpen_diskSource _)
  have hsub : ∀ j, U j ⊆ S := fun _ => inter_subset_left
  have hinj : Function.Injective (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
    intro q q' he
    have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀
      (a₁ := ⟨q,q.2.1⟩) (a₂ := ⟨q',q'.2.1⟩) he
    exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      T.coordinates.ε τ₀ => (x : Ambient)) hh)
  apply compatOn_open_cover _ hinj _ ((blockFamily sign).isOpen_src i)
    ((isOpen_blockInterior sign).isOpenEmbedding_subtypeVal.comp ((blockFamily sign).emb i)) U hU hsub ?_ ?_ ?_
  · intro q hq
    rcases local_patches_cover T N τ₀ q hq with hf|ht
    · exact ⟨false,hf⟩
    · exact ⟨true,ht⟩
  · intro j
    apply openEmbedding_of_chart sign (U j) (hU j) _ ?_ (some (k,j))
      (localDiskF sign k j T.coordinates.lam) ((localDiskF_smooth T j τ₀).mono inter_subset_left) ?_
      (fun q hq => hq.2) ?_
    · intro q q' he
      have hh := hinj (a₁ := ⟨q,hsub j q.2⟩) (a₂ := ⟨q',hsub j q'.2⟩) he
      exact Subtype.ext (congrArg (fun x : S => (x : Ambient)) hh)
    · intro q hq
      exact localDiskF_invertible T j q hq.1.1.1.1 hq.1.1.2
    · intro q
      exact local_disk_formula T N j q τ₀ q.2
  · intro j
    exact local_canonical_compat hJ hI sign k N ε₀ hε₀ τ₀ j i

end PCTS
end Poincare4D.ParentCollarLead
