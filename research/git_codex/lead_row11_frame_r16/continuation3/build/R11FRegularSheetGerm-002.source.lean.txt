import R11FXAscender
import ComplementaryPlaneExtension

noncomputable section

namespace Poincare4D.R11F

open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap ContDiff Manifold Topology
open Section10SkeletonR2 (PlaneR2)

private theorem localTube
    (f : ℂ → ℂ × ℂ) (a : ℂ) (h : ContDiffAt ℝ ∞ f a)
    (inj : Injective (fderiv ℝ f a)) :
    ∃ E : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), 0 ∈ E.source ∧
      ∀ u : ℂ, E (u,0) = f (a+u) := by
  let A := fderiv ℝ f a
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp [Module.finrank_prod]
  let L := ActualComplementaryPlane.productExtension hdim A inj
  let g : ℂ × ℂ → ℂ × ℂ := fun z => f (a+z.1) + L (0,z.2)
  have hcoord : HasFDerivAt (fun z : ℂ × ℂ => f (a+z.1))
      (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) 0 := by
    have h' : HasFDerivAt f A (a+(0 : ℂ × ℂ).1) := by
      simpa using (h.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (f ∘ (fun z : ℂ × ℂ => a+z.1)) _ _
    exact h'.comp (0 : ℂ × ℂ) ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℂ × ℂ))).const_add a)
  have hnormal : HasFDerivAt (fun z : ℂ × ℂ => L (0,z.2))
      (L.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) 0 :=
    L.hasFDerivAt.comp 0 ((ContinuousLinearMap.inr ℝ ℂ ℂ).hasFDerivAt.comp 0 hasFDerivAt_snd)
  have hcol : A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) = L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    change A z.1 + L (0,z.2) = L z
    have hl : L (z.1,0) = A z.1 := ActualComplementaryPlane.productExtension_left hdim A inj _
    rw [← hl,← map_add]
    simp
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have h' : ContDiffAt ℝ ∞ f ((fun z : ℂ × ℂ => a+z.1) 0) := by simpa using h
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => f (a+z.1)) 0 := by
      change ContDiffAt ℝ ∞ (f ∘ (fun z : ℂ × ℂ => a+z.1)) 0
      exact h'.comp (0 : ℂ × ℂ) (contDiff_const.add contDiff_fst).contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => L ((0 : ℂ),z.2)) 0 :=
      (L.contDiff.comp (contDiff_const.prodMk contDiff_snd)).contDiffAt
    exact hc.add hn
  have hd : fderiv ℝ g 0 = L.toContinuousLinearMap :=
    (hcoord.add hnormal).fderiv.trans hcol
  have hstrict : HasStrictFDerivAt g L.toContinuousLinearMap 0 := by
    have hs := hg.hasStrictFDerivAt (by simp)
    rwa [hd] at hs
  let E := hstrict.toOpenPartialHomeomorph g
  refine ⟨E,hstrict.mem_toOpenPartialHomeomorph_source,?_⟩
  intro u
  change g (u,0) = f (a+u)
  simp [g]

private def complexPlane : ℂ ≃ₜ PlaneR2 :=
  (LinearEquiv.ofFinrankEq ℂ PlaneR2 (by simp) : ℂ ≃ₗ[ℝ] PlaneR2).toContinuousLinearEquiv.toHomeomorph

/-- The exact carrier of a regular embedded sheet flattens in an actual
Euclidean level chart. The open image is shrunk using the full embedding,
so other parts of the same carrier cannot enter the patch. -/
theorem singleSheetGerm_of_regularEmbedding {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    (f : C(V,S)) (hf : IsEmbedding f) (a : V)
    (B : OpenPartialHomeomorph V ℂ) (E : OpenPartialHomeomorph S (ℂ × ℂ))
    (ha : a ∈ B.source) (he : f a ∈ E.source)
    (hs : ContDiffAt ℝ ∞ (E ∘ f ∘ B.symm) (B a))
    (hr : Injective (fderiv ℝ (E ∘ f ∘ B.symm) (B a))) :
    Nonempty (SingleSheetGerm S (range f) (f a)) := by
  obtain ⟨T,hT,haxis⟩ := localTube _ (B a) hs hr
  have hTzero : T (0 : ℂ × ℂ) = E (f a) := by
    change T (0,0) = E (f a)
    simpa [B.left_inv ha] using haxis 0
  let F := T.trans E.symm
  let W := (fun z : ℂ × ℂ => B a + z.1) ⁻¹' B.target ∩
    (fun z : ℂ × ℂ => f (B.symm (B a + z.1))) ⁻¹' E.source
  have hW : IsOpen W := by
    have hb : Continuous (fun z : ℂ × ℂ => B a + z.1) := continuous_const.add continuous_fst
    have hfB : ContinuousOn (fun z : ℂ × ℂ => f (B.symm (B a + z.1)))
        ((fun z : ℂ × ℂ => B a + z.1) ⁻¹' B.target) :=
      f.continuous.comp_continuousOn (B.symm.continuousOn.comp hb.continuousOn fun _ h => h)
    exact hfB.isOpen_inter_preimage (B.open_target.preimage hb) E.open_source
  let G := F.restrOpen W hW
  have hGsource : G.source = F.source ∩ W := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hG0 : (0 : ℂ × ℂ) ∈ G.source := by
    rw [hGsource,OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hT,?_⟩,?_⟩
    · change T (0 : ℂ × ℂ) ∈ E.target
      rw [hTzero]
      exact E.map_source he
    · change B a + 0 ∈ B.target ∧ f (B.symm (B a+0)) ∈ E.source
      simpa [B.left_inv ha] using And.intro (B.map_source ha) he
  have hGcenter : G (0 : ℂ × ℂ) = f a := by
    change E.symm (T (0 : ℂ × ℂ)) = f a
    rw [hTzero,E.left_inv he]
  have hGaxis (z : ℂ × ℂ) (hz : z ∈ G.source) (h₂ : z.2 = 0) :
      G z = f (B.symm (B a + z.1)) := by
    have hw : z ∈ W := (hGsource ▸ hz).2
    have h0 : (z.1,0) = z := Prod.ext rfl h₂.symm
    have heq : T z = E (f (B.symm (B a + z.1))) := by
      rw [← h0]
      exact haxis z.1
    change E.symm (T z) = _
    rw [heq,E.left_inv hw.2]
  let U : Set V := B.source ∩ (fun v => (B v - B a,(0 : ℂ))) ⁻¹' G.source
  have hU : IsOpen U :=
    ((B.continuousOn.sub continuousOn_const).prodMk continuousOn_const).isOpen_inter_preimage
      B.open_source G.open_source
  have haU : a ∈ U := by
    refine ⟨ha,?_⟩
    change (B a - B a,(0 : ℂ)) ∈ G.source
    simpa only [sub_self] using (show (0,0) ∈ G.source from hG0)
  obtain ⟨O,hO,hpre⟩ := hf.isInducing.isOpen_iff.mp hU
  have haO : f a ∈ O := by
    change a ∈ f ⁻¹' O
    rwa [hpre]
  let H := (G.symm.restr O).symm
  have hHsource : H.source = G.source ∩ G ⁻¹' O := by
    change (G.symm.restr O).target = _
    rw [OpenPartialHomeomorph.restr_target,OpenPartialHomeomorph.symm_symm,hO.interior_eq]
    rfl
  have hH0 : (0 : ℂ × ℂ) ∈ H.source := by
    rw [hHsource]
    exact ⟨hG0,by change G (0 : ℂ × ℂ) ∈ O; rwa [hGcenter]⟩
  have hHread (z : ℂ × ℂ) (hz : z ∈ H.source) : H z ∈ range f ↔ z.2 = 0 := by
    rw [hHsource] at hz
    change G z ∈ range f ↔ z.2 = 0
    constructor
    · rintro ⟨v,hv⟩
      have hvU : v ∈ U := by
        rw [← hpre]
        change f v ∈ O
        exact hv.symm ▸ hz.2
      let y := (B v - B a,(0 : ℂ))
      have hy : y ∈ G.source := hvU.2
      have hyaxis := hGaxis y hy rfl
      have heq : B a + y.1 = B v := by dsimp [y]; abel
      rw [heq,B.left_inv hvU.1] at hyaxis
      exact (congrArg Prod.snd (G.injOn hy hz.1 (hyaxis.trans hv))).symm
    · intro h
      exact ⟨B.symm (B a+z.1),(hGaxis z hz.1 h).symm⟩
  let Q := (complexPlane.symm.prodCongr complexPlane.symm).toOpenPartialHomeomorph
  let J := Q.trans H
  have h0 : complexPlane.symm 0 = 0 :=
    (LinearEquiv.ofFinrankEq ℂ PlaneR2 (by simp)).toContinuousLinearEquiv.symm.map_zero
  have hzQ : Q (0,0) = 0 := by
    change (complexPlane.symm 0,complexPlane.symm 0) = _
    rw [h0]
    rfl
  have himp (z : PlaneR2 × PlaneR2) : (Q z).2 = 0 ↔ z.2 = 0 := by
    change complexPlane.symm z.2 = 0 ↔ z.2 = 0
    exact ⟨fun h => complexPlane.symm.injective (h.trans h0.symm),fun h => h ▸ h0⟩
  refine ⟨⟨J,?_,?_,?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _,by change Q (0,0) ∈ H.source; rwa [hzQ]⟩
  · change H (Q (0,0)) = f a
    rw [hzQ]
    exact hGcenter
  · intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact (hHread (Q z) hz.2).trans (himp z)

/-- A full-rank, embedded reference plane exercises the same local producer. -/
theorem reference_regular_plane_germ :
    Nonempty (SingleSheetGerm (ℂ × ℂ) (range (fun z : ℂ => (z,(0 : ℂ)))) (0,0)) := by
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  let f : C(ℂ,ℂ × ℂ) := ⟨L,L.continuous⟩
  have hE : IsEmbedding f := by
    apply IsEmbedding.of_comp (g := Prod.fst) f.continuous continuous_fst
    exact IsEmbedding.id
  have hC : ContDiffAt ℝ ∞ (fun z : ℂ => (z,(0 : ℂ))) 0 := L.contDiff.contDiffAt
  have hD : Injective (fderiv ℝ (fun z : ℂ => (z,(0 : ℂ))) 0) := by
    rw [show fderiv ℝ (fun z : ℂ => (z,(0 : ℂ))) 0 = L from L.hasFDerivAt.fderiv]
    intro u v h
    exact congrArg Prod.fst h
  exact singleSheetGerm_of_regularEmbedding f hE 0
    (Homeomorph.refl ℂ).toOpenPartialHomeomorph (Homeomorph.refl (ℂ × ℂ)).toOpenPartialHomeomorph
    (mem_univ _) (mem_univ _) hC hD

end Poincare4D.R11F
