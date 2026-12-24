import Submission.P4D.Port436
import Submission.P4D.ThreeHandleCollarRegions
import Submission.P4D.InitialCollarExtension
import Submission.P4D.RegularFamilyOperations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofThreeHandleGeometry
open LashofHandleContract (RegularFamily Cube)
open scoped ContinuousMap

namespace LashofThreeHandleInitialPatch

private def totalFamily {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : P → X ≃ₜ X)
    (hc : Continuous (fun z : P × X => A z.1 z.2))
    (hi : Continuous (fun z : P × X => (A z.1).symm z.2)) :
    (P × X) ≃ₜ (P × X) where
  toFun z := (z.1,A z.1 z.2)
  invFun z := (z.1,(A z.1).symm z.2)
  left_inv z := Prod.ext rfl ((A z.1).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((A z.1).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk hc
  continuous_invFun := continuous_fst.prodMk hi

/-- The short open-cover argument is repeated from the accepted private
GoodPositionGluing proof; neither continuity nor regularity of F is an input. -/
private theorem regular_of_open_cover {A M Q : Type*}
    [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]
    (V O : TopologicalSpace.Opens M) (hcover : (V : Set M) ∪ O = univ)
    (F : A × M → Q) (fv : RegularFamily A V Q) (fo : RegularFamily A O Q)
    (hv : ∀ p (x : V), F (p,x.val) = fv.eval (p,x))
    (ho : ∀ p (x : O), F (p,x.val) = fo.eval (p,x)) :
    IsLocalHomeomorph (fun z : A × M => (z.1,F z)) := by
  let iV : A × V → A × M := fun z => (z.1,z.2.val)
  let iO : A × O → A × M := fun z => (z.1,z.2.val)
  have hiV : IsLocalHomeomorph iV :=
    ((Homeomorph.refl A).isOpenEmbedding.prodMap
      V.isOpen.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hiO : IsLocalHomeomorph iO :=
    ((Homeomorph.refl A).isOpenEmbedding.prodMap
      O.isOpen.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hfv : IsLocalHomeomorph ((fun z : A × M => (z.1,F z)) ∘ iV) := by
    have he : ((fun z : A × M => (z.1,F z)) ∘ iV) = fv.total := by
      funext z
      exact Prod.ext rfl (hv z.1 z.2)
    rw [he]
    exact fv.regular
  have hfo : IsLocalHomeomorph ((fun z : A × M => (z.1,F z)) ∘ iO) := by
    have he : ((fun z : A × M => (z.1,F z)) ∘ iO) = fo.total := by
      funext z
      exact Prod.ext rfl (ho z.1 z.2)
    rw [he]
    exact fo.regular
  have hvon := (hfv.isLocalHomeomorphOn (s := univ)).of_comp_right
    (hiV.isLocalHomeomorphOn (s := univ))
  have hoon := (hfo.isLocalHomeomorphOn (s := univ)).of_comp_right
    (hiO.isLocalHomeomorphOn (s := univ))
  intro z
  have hz : z.2 ∈ (V : Set M) ∪ O := by rw [hcover]; exact mem_univ _
  rcases hz with hx | hx
  · exact hvon z ⟨(z.1,⟨z.2,hx⟩),mem_univ _,rfl⟩
  · exact hoon z ⟨(z.1,⟨z.2,hx⟩),mem_univ _,rfl⟩

/-- The actual p=3 first-time patch in the physical Side3 × Free1 collar. The physical
source W and the whole M₁∩W factorization are explicit special-case inputs.
The cover, overlap equality, regular F and endpoint disk avoidance are proved. -/
theorem exists_initial_collar_patch {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Space) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Space) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q) (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Space))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩)
    (K : Set collar) (hK : IsCompact K) :
    ∃ ε : unitInterval, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧
      ∃ N : TopologicalSpace.Opens Space, attaching ⊆ N ∧
        ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
          (∀ x : N, 13 / 16 < ‖x.val.1‖) ∧
          ∃ F : RegularFamily (Cube k × unitInterval) M₁ Q,
            ∃ H : (Cube k × collar) ≃ₜ (Cube k × collar),
              (∀ z, (H z).1 = z.1) ∧
              ∃ hnew : RegularFamily (Cube k) innerAnnulus collar,
                (∀ p (x : innerAnnulus), hnew.eval (p,x) =
                  (H (p,⟨x.val,innerAnnulus_subset_collar x.property⟩)).2) ∧
                (∀ p (x : M₁), F.eval ((p,0),x) = f.eval (p,x)) ∧
                (∀ p (x : innerAnnulus),
                  F.eval ((p,1),⟨x.val,x.property.2⟩) = τ (hnew.eval (p,x))) ∧
                (∀ p t (x : N), F.eval ((p,t),⟨x.val,hNM x.property⟩) =
                  τ ⟨h ((p,ε*t),⟨x.val,hNW x.property⟩),
                    hland (p,ε*t) ⟨x.val,hNW x.property⟩⟩) ∧
                (∀ p (x : N), (H (p,⟨x.val,hW (hNW x.property)⟩)).2 =
                  ⟨h ((p,ε),⟨x.val,hNW x.property⟩),
                    hland (p,ε) ⟨x.val,hNW x.property⟩⟩) ∧
                (∀ p (x : collar), ‖x.val.1‖ = 3 / 4 →
                  ‖x.val.2‖ ≤ 5 / 4 → (H (p,x)).2 ∉ K) := by
  classical
  have hD₂W : D₂ ≤ W := fun _ hx => hclW (subset_closure hx)
  have h4 : Module.finrank ℝ Space = 4 := finrank_space
  obtain ⟨T,hT,hTD₂,Nb,hclNb,hNbW,Vtime,hv,ε,hε,hεone,r,hrzero,hr,
      S,hS,NJ,hCNJ,hNJD₂,J,hJ,hJi,_hJzero,hJfix,hJagr,hJrelative,hJfront⟩ :=
    LashofInitialCollar.exists_initial_collar_extension h4 k collar W D₂ hW hD₂W
      isCompact_closure_D₂ hclW h hinj hland hzero attaching isCompact_attaching
      attaching_subset_D₂
  obtain ⟨q,hqt,_hqrad,hqzero,hqfixed,hqescape⟩ :=
    LashofThreeHandleGeometry.exists_collar_displacement (K ∪ S) (hK.union hS)
  have hqp : ∀ z, (q z).1 = z.1 := fun z => hqt z.1 z.2
  let qf := ParameterHomeomorph.fiber q hqp
  have hqfzero (x : collar) : qf 0 x = x := congrArg Prod.snd (hqzero x)
  have hqffixed (t : unitInterval) (x : collar)
      (hx : ‖x.val.1‖ ≤ 11 / 16 ∨ 13 / 16 ≤ ‖x.val.1‖) : qf t x = x :=
    congrArg Prod.snd (hqfixed t x hx)
  let A : (Cube k × unitInterval) → collar ≃ₜ collar :=
    fun u => (qf u.2).trans (J u)
  have hA : Continuous (fun z : (Cube k × unitInterval) × collar => A z.1 z.2) :=
    hJ.comp (continuous_fst.prodMk
      ((ParameterHomeomorph.continuous_fiber q hqp).comp
        (continuous_fst.snd.prodMk continuous_snd)))
  have hAi : Continuous (fun z : (Cube k × unitInterval) × collar =>
      (A z.1).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm q hqp).comp
      (continuous_fst.snd.prodMk hJi)
  let moved : RegularFamily (Cube k × unitInterval) collar Q :=
    LashofGoodPosition.postcompose
      ⟨⟨fun z => A z.1 z.2,hA⟩,(totalFamily A hA hAi).isLocalHomeomorph⟩ τ hτ
  let V : TopologicalSpace.Opens M₁ :=
    ⟨{x | x.val ∈ Nb},Nb.isOpen.preimage continuous_subtype_val⟩
  let O : TopologicalSpace.Opens M₁ :=
    ⟨{x | x.val ∉ T ∧ x.val ∉ Qband},
      (hT.isClosed.isOpen_compl.preimage continuous_subtype_val).inter
        (isCompact_Qband.isClosed.isOpen_compl.preimage continuous_subtype_val)⟩
  have hcover : (V : Set M₁) ∪ O = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ Nb
    · exact Or.inl hx
    · exact Or.inr ⟨fun ht => hx (hclNb (subset_closure (hTD₂ ht))),
        fun hb => hx (hclNb (subset_closure (Qband_subset_D₂ hb)))⟩
  let jV : V → collar := fun x => ⟨x.val.val,hW (hNbW x.property)⟩
  have hjVc : Continuous jV :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hjV : IsOpenEmbedding jV :=
    collar.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp
      (M₁.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal) hjVc
  let fv : RegularFamily (Cube k × unitInterval) V Q :=
    ⟨⟨fun z => moved.eval (z.1,jV z.2),
      moved.eval.continuous.comp (continuous_fst.prodMk (hjVc.comp continuous_snd))⟩,
      moved.regular.comp
        ((Homeomorph.refl (Cube k × unitInterval)).isOpenEmbedding.prodMap hjV).isLocalHomeomorph⟩
  have hoverlap (u : Cube k × unitInterval) (x : V) (hx : x.val ∈ O) :
      fv.eval (u,x) = f.eval (u.1,x.val) := by
    have hfix := hqffixed u.2 (jV x) (radial_fixed_of_not_mem_Qband x.val hx.2)
    change τ (J u (qf u.2 (jV x))) = _
    rw [hfix,hJrelative u.1 u.2 (jV x) hx.1]
    have he : J (u.1,0) (jV x) =
        ⟨h ((u.1,0),⟨x.val.val,hNbW x.property⟩),
          hland (u.1,0) ⟨x.val.val,hNbW x.property⟩⟩ :=
      Subtype.ext (hJfront u.1 ⟨x.val.val,hNbW x.property⟩ x.property)
    rw [he]
    exact (hfactor u.1 ⟨x.val.val,hNbW x.property⟩ x.val.property).symm
  let value : (Cube k × unitInterval) × M₁ → Q := fun z =>
    if hx : z.2 ∈ V then fv.eval (z.1,⟨z.2,hx⟩) else f.eval (z.1.1,z.2)
  have hV (u) (x : V) : value (u,x.val) = fv.eval (u,x) := by
    simp only [value,dite_eq_left x.property]
  have hO (u) (x : O) : value (u,x.val) = f.eval (u.1,x.val) := by
    by_cases hx : x.val ∈ V
    · simp only [value,dite_eq_left hx]
      exact hoverlap u ⟨x.val,hx⟩ x.property
    · simp only [value,dite_eq_right hx]
  have hregular := regular_of_open_cover V O hcover value fv
    ((LashofGoodPosition.addParameter (T := unitInterval) f).restrict O) hV hO
  let F : RegularFamily (Cube k × unitInterval) M₁ Q :=
    ⟨⟨value,hregular.continuous.snd⟩,hregular⟩
  have hFV (u) (x : V) : F.eval (u,x.val) = τ (A u (jV x)) := hV u x
  let H : (Cube k × collar) ≃ₜ (Cube k × collar) :=
    totalFamily (fun p => A (p,1))
      (hA.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      (hAi.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  let jInner : innerAnnulus → collar :=
    fun x => ⟨x.val,innerAnnulus_subset_collar x.property⟩
  have hjIc : Continuous jInner := continuous_subtype_val.subtype_mk _
  have hjI : IsOpenEmbedding jInner :=
    collar.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp
      innerAnnulus.isOpen.isOpenEmbedding_subtypeVal hjIc
  let hnew : RegularFamily (Cube k) innerAnnulus collar :=
    ⟨⟨fun z => (H (z.1,jInner z.2)).2,
      (H.continuous.comp (continuous_fst.prodMk (hjIc.comp continuous_snd))).snd⟩,
      H.isLocalHomeomorph.comp
        ((Homeomorph.refl (Cube k)).isOpenEmbedding.prodMap hjI).isLocalHomeomorph⟩
  let high : TopologicalSpace.Opens Space :=
    ⟨{x | 13 / 16 < ‖x.1‖},isOpen_lt continuous_const continuous_fst.norm⟩
  let N := NJ ⊓ (M₁ ⊓ high)
  have hCN : attaching ⊆ N := fun x hx =>
    ⟨hCNJ hx,attaching_subset_M₁ hx,by change 13 / 16 < ‖x.1‖; linarith [hx.1]⟩
  have hNM : N ≤ M₁ := fun _ hx => hx.2.1
  have hNW : N ≤ W := fun _ hx => hD₂W (hNJD₂ hx.1)
  have hNNb : N ≤ Nb := fun _ hx => hclNb (subset_closure (hNJD₂ hx.1))
  have hqN (t : unitInterval) (x : N) :
      qf t ⟨x.val,hW (hNW x.property)⟩ = ⟨x.val,hW (hNW x.property)⟩ :=
    hqffixed t _ (Or.inr x.property.2.2.le)
  refine ⟨ε,hε,hεone,N,hCN,hNM,hNW,fun x => x.property.2.2,F,H,
    fun _ => rfl,hnew,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro p x
    by_cases hx : x ∈ V
    · rw [hFV (p,0) ⟨x,hx⟩]
      change τ (J (p,0) (qf 0 ⟨x.val,hW (hNbW hx)⟩)) = _
      rw [hqfzero]
      have he : J (p,0) ⟨x.val,hW (hNbW hx)⟩ =
          ⟨h ((p,0),⟨x.val,hNbW hx⟩),hland (p,0) ⟨x.val,hNbW hx⟩⟩ :=
        Subtype.ext (hJfront p ⟨x.val,hNbW hx⟩ hx)
      rw [he]
      exact (hfactor p ⟨x.val,hNbW hx⟩ x.property).symm
    · change value ((p,0),x) = _
      simp only [value,dite_eq_right hx]
  · intro p x
    have hxNb := hclNb (subset_closure (innerAnnulus_subset_D₂ x.property))
    exact hFV (p,1) ⟨⟨x.val,x.property.2⟩,hxNb⟩
  · intro p t x
    rw [hFV (p,t) ⟨⟨x.val,hNM x.property⟩,hNNb x.property⟩]
    change τ (J (p,t) (qf t ⟨x.val,hW (hNW x.property)⟩)) = _
    rw [hqN t x]
    exact congrArg τ (Subtype.ext
      (hJagr (p,t) ⟨x.val,hNW x.property⟩ x.property.1))
  · intro p x
    change J (p,1) (qf 1 ⟨x.val,hW (hNW x.property)⟩) = _
    rw [hqN 1 x]
    apply Subtype.ext
    simpa only [mul_one] using hJagr (p,1) ⟨x.val,hNW x.property⟩ x.property.1
  · intro p x hx hy
    have he : qf 1 x ∉ K ∪ S := hqescape x hx hy
    have hnotS : qf 1 x ∉ S := fun hs => he (Or.inr hs)
    change J (p,1) (qf 1 x) ∉ K
    rw [(hJfix (p,1) (qf 1 x) hnotS).1]
    exact fun hk => he (Or.inl hk)

end LashofThreeHandleInitialPatch
