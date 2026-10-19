import Poincare4D.Freedman.Smoothing.OpenImmersion.NearbyRegularImmersion
import Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.LocalAmbientExtensionInOpen
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.ParameterFibers
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract

/-!
Uniform short-time source factorization over an entire compact parameter.
The compact diagonal is in P×A; no globally injective original immersion or
ambient extension of its base slice is assumed. This is only a local result.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract
open scoped ContinuousMap
open EdwardsKirbyUniformHandle

namespace LashofUniformParameterTimeFactorization

/-- The actual product permutation, preserving all original coordinates. -/
private def swapParameterTime (P T X : Type*) [TopologicalSpace P]
    [TopologicalSpace T] [TopologicalSpace X] : ((P × T) × X) ≃ₜ T × (P × X) where
  toFun z := (z.1.2, z.1.1, z.2)
  invFun z := ((z.2.1, z.1), z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  continuous_invFun := (continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd

/- The following two private proofs reuse the argument of accepted
RegularFamilyFibers. Their types are generic and require no manifold on P. -/
private theorem fiber_open {P M N : Type*} [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace N] {f : P × M → N}
    (hf : IsOpenMap (fun z : P × M => (z.1, f z))) (p : P) :
    IsOpenMap (fun x => f (p,x)) := by
  intro S hS
  have he : (fun x => f (p,x)) '' S =
      (fun y => (p,y)) ⁻¹' ((fun z : P × M => (z.1,f z)) '' (univ ×ˢ S)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(p,x),⟨mem_univ _,hx⟩,rfl⟩
    · rintro ⟨⟨q,x⟩,hx,hy⟩
      have hqp : q = p := congrArg Prod.fst hy
      subst q
      exact ⟨x,hx.2,congrArg Prod.snd hy⟩
  rw [he]
  exact (hf _ (isOpen_univ.prod hS)).preimage (continuous_const.prodMk continuous_id)

private theorem fiber_regular {P M N : Type*} [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace N] {f : P × M → N}
    (hf : IsLocalHomeomorph (fun z : P × M => (z.1,f z))) (p : P) :
    IsLocalHomeomorph (fun x => f (p,x)) := by
  have hc : Continuous (fun x => f (p,x)) :=
    hf.continuous.snd.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpenMap (fun x => f (p,x)) := fiber_open hf.isOpenMap p
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨S,hS,hx,hSi⟩ := hf.isLocallyInjective (p,x)
  let T : Set M := (fun y => (p,y)) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_const.prodMk continuous_id)
  refine ⟨T,hT.mem_nhds hx,.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hT.isOpenMap_subtype_val)⟩
  intro a b hab
  exact Subtype.ext (congrArg Prod.snd (hSi a.property b.property (Prod.ext rfl hab)))

/-- One genuine compactly supported source factorization near s, uniform over
ALL compact P. The original regular family need not be globally injective. -/
theorem exists_uniform_slice_source_factorization
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (A : TopologicalSpace.Opens Euclidean4)
    (g : RegularFamily (P × unitInterval) A Euclidean4)
    (s : unitInterval) (C : Set Euclidean4) (hC : IsCompact C) (hCA : C ⊆ A) :
    ∃ V : TopologicalSpace.Opens unitInterval, ∃ hs : s ∈ V,
      ∃ T : Set Euclidean4, IsCompact T ∧ T ⊆ A ∧
      ∃ R : P × V → A ≃ₜ A,
        Continuous (fun z : (P × V) × A => R z.1 z.2) ∧
        Continuous (fun z : (P × V) × A => (R z.1).symm z.2) ∧
        (∀ p, R (p,⟨s,hs⟩) = Homeomorph.refl A) ∧
        (∀ q (x : A), x.val ∉ T → R q x = x ∧ (R q).symm x = x) ∧
        ∃ N : TopologicalSpace.Opens Euclidean4,
          C ⊆ N ∧ ∃ hNA : N ≤ A,
          ∀ p (t : V) (x : N),
            g.eval ((p,s),R (p,t) ⟨x.val,hNA x.property⟩) =
              g.eval ((p,t.val),⟨x.val,hNA x.property⟩) := by
  let F : C(unitInterval × (P × A), P × Euclidean4) :=
    ⟨fun z => (z.2.1, g.eval ((z.2.1,z.1),z.2.2)),
      continuous_snd.fst.prodMk (g.eval.continuous.comp
        ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd))⟩
  have hFreg : IsLocalHomeomorph (fun z : unitInterval × (P × A) => (z.1,F z)) :=
    (swapParameterTime P unitInterval Euclidean4).isLocalHomeomorph.comp
      (g.regular.comp (swapParameterTime P unitInterval A).symm.isLocalHomeomorph)
  let f : P × A → P × Euclidean4 := fun x => F (s,x)
  have hf : IsLocalHomeomorph f := fiber_regular hFreg s
  let Cs : Set A := Subtype.val ⁻¹' C
  have hCs : IsCompact Cs :=
    A.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hC
      (fun x hx => ⟨⟨x,hCA hx⟩,rfl⟩)
  have hK : IsCompact ((univ : Set P) ×ˢ Cs) := isCompact_univ.prod hCs
  obtain ⟨V₀,hs₀,L,hKL,H,hH₀,hfactor,hopen⟩ :=
    NearbyImmersionFactorization.exists_nearby_regular_factorization hf s hK
      F F.continuous (fun _ => rfl) hFreg
  obtain ⟨B₁,B₂,_hB₁,hB₂,hPB₁,hCB₂,hprod⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set P)) hCs L.isOpen hKL
  let B : TopologicalSpace.Opens A := ⟨B₂,hB₂⟩
  let W : TopologicalSpace.Opens Euclidean4 :=
    ⟨Subtype.val '' (B : Set A), A.isOpenEmbedding'.isOpenMap _ B.isOpen⟩
  let e : B ≃ₜ W := A.isOpenEmbedding'.isEmbedding.homeomorphImage (B : Set A)
  let y : C(W,A) :=
    ⟨fun x => (e.symm x).val, continuous_subtype_val.comp e.symm.continuous⟩
  have hy (x : W) : (y x).val = x.val :=
    congrArg (fun z : W => z.val) (e.apply_symm_apply x)
  have hWA : W ≤ A := by
    rintro x ⟨z,_,rfl⟩
    exact z.property
  have hCW : C ⊆ W := by
    intro x hx
    exact ⟨⟨x,hCA hx⟩,hCB₂ hx,rfl⟩
  let j : C(P × W,L) :=
    ⟨fun q => ⟨(q.1,y q.2),hprod ⟨hPB₁ (mem_univ q.1),(e.symm q.2).property⟩⟩,
      (continuous_fst.prodMk (y.continuous.comp continuous_snd)).subtype_mk _⟩
  have hHp (t : V₀) (p : P) (x : W) : (H (t,j (p,x))).1 = p :=
    congrArg Prod.fst (hfactor (t,j (p,x)))
  let bfun : C((P × V₀) × W,Euclidean4) :=
    ⟨fun z => (H (z.1.2,j (z.1.1,z.2))).2.val,
      continuous_subtype_val.comp
        (H.continuous.comp (continuous_fst.snd.prodMk
          (j.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))).snd⟩
  have hbi (q : P × V₀) : Injective (fun x : W => bfun (q,x)) := by
    intro x z he
    have hHs : (H (q.2,j (q.1,x))).2 = (H (q.2,j (q.1,z))).2 := Subtype.ext he
    have hHe : H (q.2,j (q.1,x)) = H (q.2,j (q.1,z)) :=
      Prod.ext ((hHp q.2 q.1 x).trans (hHp q.2 q.1 z).symm) hHs
    have hpair : (q.2,j (q.1,x)) = (q.2,j (q.1,z)) :=
      hopen.injective (Prod.ext rfl hHe)
    have hv : (y x).val = (y z).val :=
      congrArg (fun u : V₀ × L => u.2.val.2.val) hpair
    exact Subtype.ext ((hy x).symm.trans (hv.trans (hy z)))
  have hbs (p : P) (x : W) : bfun ((p,⟨s,hs₀⟩),x) = x.val := by
    change (H (⟨s,hs₀⟩,j (p,x))).2.val = x.val
    rw [hH₀]
    exact hy x
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let a : C(P × V₀,OriginalEmbeddings W (⊥ : TopologicalSpace.Opens Euclidean4)) :=
    ⟨fun q => ⟨bfun.curry q,hbi q,fun _ hx => False.elim hx⟩,
      bfun.curry.continuous.subtype_mk _⟩
  have has (p : P) : a (p,⟨s,hs₀⟩) =
      originalInclusion W (⊥ : TopologicalSpace.Opens Euclidean4) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact hbs p
  have h4 : Module.finrank ℝ Euclidean4 = 4 := by simp
  obtain ⟨T,hT,hTW,_hTA,Q,hi,G,hGfst,hGbase,hGfix,N,hCN,hNW,hagree⟩ :=
    EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension_in_open
      h4 A W ⊥ hWA C ∅ hC hCW isClosed_empty (empty_subset _)
  have hstart : (univ : Set P) ×ˢ ({⟨s,hs₀⟩} : Set V₀) ⊆ a ⁻¹' (Q : Set _) := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    have he : t = ⟨s,hs₀⟩ := ht
    subst t
    change a (p,⟨s,hs₀⟩) ∈ Q
    rw [has p]
    exact hi
  obtain ⟨Z₁,Z₂,_hZ₁,hZ₂,hPZ₁,hsZ₂,hZprod⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set P)) isCompact_singleton
      (Q.isOpen.preimage a.continuous) hstart
  let V : TopologicalSpace.Opens unitInterval :=
    ⟨Subtype.val '' Z₂,V₀.isOpen.isOpenMap_subtype_val _ hZ₂⟩
  have hs : s ∈ V := ⟨⟨s,hs₀⟩,hsZ₂ (mem_singleton _),rfl⟩
  have hVV₀ : V ≤ V₀ := by
    rintro t ⟨u,_,rfl⟩
    exact u.property
  let c : C(V,V₀) :=
    ⟨fun t => ⟨t.val,hVV₀ t.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hcZ (t : V) : c t ∈ Z₂ := by
    obtain ⟨u,hu,he⟩ := t.property
    have hec : c t = u := Subtype.ext he.symm
    exact hec ▸ hu
  let b : C(P × V,Q) :=
    ⟨fun q => ⟨a (q.1,c q.2),hZprod ⟨hPZ₁ (mem_univ q.1),hcZ q.2⟩⟩,
      (a.continuous.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))).subtype_mk _⟩
  let R : P × V → A ≃ₜ A := fun q => ParameterHomeomorph.fiber G hGfst (b q)
  have hR : Continuous (fun z : (P × V) × A => R z.1 z.2) :=
    (ParameterHomeomorph.continuous_fiber G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hRi : Continuous (fun z : (P × V) × A => (R z.1).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hNA : N ≤ A := hNW.trans hWA
  refine ⟨V,hs,T,hT,hTW.trans hWA,R,hR,hRi,?_,?_,N,hCN,hNA,?_⟩
  · intro p
    apply ParameterHomeomorph.fiber_eq_refl
    intro x
    have hb : b (p,⟨s,hs⟩) =
        ⟨originalInclusion W (⊥ : TopologicalSpace.Opens Euclidean4),hi⟩ := Subtype.ext (has p)
    change (G (b (p,⟨s,hs⟩),x)).2 = x
    rw [hb]
    exact hGbase x
  · intro q x hx
    exact hGfix (b q) x (Or.inr hx)
  · intro p t x
    let z : A := ⟨x.val,hNA x.property⟩
    let w : W := ⟨x.val,hNW x.property⟩
    have hRx : R (p,t) z = (H (c t,j (p,w))).2 := Subtype.ext (hagree (b (p,t)) x)
    have hfac : g.eval ((p,s),(H (c t,j (p,w))).2) = g.eval ((p,t.val),y w) := by
      have he := congrArg Prod.snd (hfactor (c t,j (p,w)))
      change g.eval (((H (c t,j (p,w))).1,s),(H (c t,j (p,w))).2) =
        g.eval ((p,t.val),y w) at he
      rwa [hHp (c t) p w] at he
    calc
      g.eval ((p,s),R (p,t) z) = g.eval ((p,s),(H (c t,j (p,w))).2) :=
        congrArg (fun u : A => g.eval ((p,s),u)) hRx
      _ = g.eval ((p,t.val),y w) := hfac
      _ = g.eval ((p,t.val),z) :=
        congrArg (fun u : A => g.eval ((p,t.val),u)) (Subtype.ext (hy w))

end LashofUniformParameterTimeFactorization
