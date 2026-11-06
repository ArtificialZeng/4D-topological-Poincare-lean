import NativeWhitneyCollarPasteLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCollarPaste
open WholeWhitneyCollar PrescribedLocalCornerPatch
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLensSeamCoordinates
open ActualMatchedWhitneyCollar (glue_open_immersions)
open ActualEmbeddedCollarGenericDisk (compact_injective_buffer exists_open_injOn_plane)
open CollarFillingInsertion (frontier_lens_edges isClosed_lens)
open ActualCollarImmersionBridge (isCompact_lens)

private def edgeHomeo (side : Bool) : Plane ≃ₜ Plane :=
  let h := nativeWhitneyLensSeamCoordinatesTarget_holds.1 side
  { toFun := seamEdgeChart side
    invFun := seamEdgeChart side
    left_inv := h.2.1
    right_inv := h.2.1
    continuous_toFun := h.1.continuous
    continuous_invFun := h.1.continuous }

private theorem corner_patch_disjoint {η : ℝ} (hη : η ≤ 1/8) :
    Disjoint (nativeCornerPatch false η) (nativeCornerPatch true η) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  change sourceCornerHomeoOne q = sourceCornerHomeoZero p at he
  have hsmall : η/2 ≤ (1:ℝ)/8 := by linarith
  rw [sourceCornerHomeoOne_eq hsmall hq,sourceCornerHomeoZero_eq hsmall hp] at he
  have h := congrArg Prod.fst he
  change 1-q.1-q.2 = p.1+p.2 at h
  linarith [hp.1.2,hp.2.2,hq.1.2,hq.2.2]

private theorem edge_patch_disjoint {η δ : ℝ} (hη : 0 < η) (hηs : η ≤ 1/8) (hδ : δ ≤ η/8) :
    Disjoint (nativeEdgePatch false η δ) (nativeEdgePatch true η δ) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hfirst := congrArg Prod.fst he
  change q.1 = p.1 at hfirst
  have hsecond := congrArg Prod.snd he
  change q.1*(1-q.1)-q.2 = p.2 at hsecond
  rw [hfirst] at hsecond
  have hmul : 0 ≤ (p.1-η/2)*(1-η/2-p.1) :=
    mul_nonneg (sub_nonneg.mpr hp.1.1.le) (sub_nonneg.mpr hp.1.2.le)
  have hηmul : 0 ≤ η*(1-η) := mul_nonneg hη.le (by linarith)
  have hgap : η/4 ≤ p.1*(1-p.1) := by nlinarith
  linarith [hp.2.2,hq.2.2]

private theorem whole_frontier_inj {X : Type} (H : Plane → X) (L R : ℝ → X)
    (hL : InjOn L (Icc 0 1)) (hR : InjOn R (Icc 0 1))
    (hLR : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      L s = R t ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, H (diam t) = L t ∧ H (upper t) = R t) :
    InjOn H (frontier lens) := by
  intro x hx y hy he
  obtain ⟨s,hs|hs⟩ := frontier_lens_edges hx
  all_goals obtain ⟨t,ht|ht⟩ := frontier_lens_edges hy
  · rw [hs,ht] at he ⊢
    change H (diam (s:ℝ)) = H (diam (t:ℝ)) at he
    change diam (s:ℝ) = diam (t:ℝ)
    rw [(h s s.property).1,(h t t.property).1] at he
    exact congrArg diam (hL s.property t.property he)
  · rw [hs,ht] at he ⊢
    change H (diam (s:ℝ)) = H (upper (t:ℝ)) at he
    change diam (s:ℝ) = upper (t:ℝ)
    rw [(h s s.property).1,(h t t.property).2] at he
    rcases (hLR s s.property t t.property).mp he with he0 | he1
    · rw [he0.1,he0.2]
      norm_num [WholeWhitneyCollar.diam,upper]
    · rw [he1.1,he1.2]
      norm_num [WholeWhitneyCollar.diam,upper]
  · rw [hs,ht] at he ⊢
    change H (upper (s:ℝ)) = H (diam (t:ℝ)) at he
    change upper (s:ℝ) = diam (t:ℝ)
    rw [(h s s.property).2,(h t t.property).1] at he
    rcases (hLR t t.property s s.property).mp he.symm with he0 | he1
    · rw [he0.1,he0.2]
      norm_num [WholeWhitneyCollar.diam,upper]
    · rw [he1.1,he1.2]
      norm_num [WholeWhitneyCollar.diam,upper]
  · rw [hs,ht] at he ⊢
    change H (upper (s:ℝ)) = H (upper (t:ℝ)) at he
    change upper (s:ℝ) = upper (t:ℝ)
    rw [(h s s.property).2,(h t t.property).2] at he
    exact congrArg upper (hR s.property t.property he)

theorem nativeWhitneyCollarPasteTarget_holds : nativeWhitneyCollarPasteTarget := by
  intro X _ _ _ _ η δ L R H₀ H₁ P Q hη hηs hδ hδs hL hR hLR
    W B hs₀ hs₁ hsP hsQ hr₀ hr₁ hrP hrQ hEdgeH hEdgeM U₀ U₁ Uₗ Uᵣ
    f₀ f₁ fₗ fᵣ ha hb hc hd U
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hηh : η/2 ≤ (1:ℝ)/8 := by linarith
  let eₗ := edgeHomeo false
  let eᵣ := edgeHomeo true
  have ho₀ : IsOpen U₀ := sourceCornerHomeoZero.isOpenMap _ hW
  have ho₁ : IsOpen U₁ := sourceCornerHomeoOne.isOpenMap _ hW
  have hoₗ : IsOpen Uₗ := eₗ.isOpenMap _ hB
  have hoᵣ : IsOpen Uᵣ := eᵣ.isOpenMap _ hB
  have hU : IsOpen U := (ho₀.union ho₁).union (hoₗ.union hoᵣ)
  have h0 := immersion_pullback_homeo sourceCornerHomeoZero W hW
    (zero_source_smooth hηh).1 (zero_source_smooth hηh).2 H₀ hs₀ (fun z hz => (hr₀ z hz).1)
  have h1 := immersion_pullback_homeo sourceCornerHomeoOne W hW
    (one_source_smooth hηh).1 (one_source_smooth hηh).2 H₁ hs₁ (fun z hz => (hr₁ z hz).1)
  have hSl := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).1
  have hSr := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).1
  have hPL := immersion_pullback_homeo eₗ B hB hSl.contDiffOn hSl.contDiffOn P hsP
    (fun z hz => (hrP z hz).1)
  have hPR := immersion_pullback_homeo eᵣ B hB hSr.contDiffOn hSr.contDiffOn Q hsQ
    (fun z hz => (hrQ z hz).1)
  obtain ⟨G,hG0,hG1,hGs,hGr⟩ := glue_open_immersions U₀ U₁ ho₀ ho₁ f₀ f₁
    h0.1 h1.1 h0.2 h1.2
    (fun _ hz => False.elim (Set.disjoint_left.mp (corner_patch_disjoint hηs) hz.1 hz.2))
  obtain ⟨E,hEl,hEr,hEs,hEreg⟩ := glue_open_immersions Uₗ Uᵣ hoₗ hoᵣ fₗ fᵣ
    hPL.1 hPR.1 hPL.2 hPR.2
    (fun _ hz => False.elim (Set.disjoint_left.mp (edge_patch_disjoint hη hηs hδs) hz.1 hz.2))
  have hGE : EqOn G E ((U₀∪U₁)∩(Uₗ∪Uᵣ)) := by
    rintro z ⟨hc0,hc1⟩
    rcases hc0 with h00 | h01 <;> rcases hc1 with h10 | h11
    · exact (hG0 h00).trans ((ha ⟨h00,h10⟩).trans (hEl h10).symm)
    · exact (hG0 h00).trans ((hb ⟨h00,h11⟩).trans (hEr h11).symm)
    · exact (hG1 h01).trans ((hc ⟨h01,h10⟩).trans (hEl h10).symm)
    · exact (hG1 h01).trans ((hd ⟨h01,h11⟩).trans (hEr h11).symm)
  obtain ⟨H,hHG,hHE,hHs,hHr⟩ := glue_open_immersions (U₀∪U₁) (Uₗ∪Uᵣ)
    (ho₀.union ho₁) (hoₗ.union hoᵣ) G E hGs hEs hGr hEreg hGE
  have hh0 : EqOn H f₀ U₀ := fun _ hz => (hHG (Or.inl hz)).trans (hG0 hz)
  have hh1 : EqOn H f₁ U₁ := fun _ hz => (hHG (Or.inr hz)).trans (hG1 hz)
  have hhl : EqOn H fₗ Uₗ := fun _ hz => (hHE (Or.inl hz)).trans (hEl hz)
  have hhr : EqOn H fᵣ Uᵣ := fun _ hz => (hHE (Or.inr hz)).trans (hEr hz)
  have hEdges : ∀ t ∈ Icc (0:ℝ) 1,
      (diam t∈U ∧ upper t∈U) ∧ (H (diam t)=L t ∧ H (upper t)=R t) := by
    intro t ht
    by_cases hLeft : t < η
    · have htη : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],hLeft⟩
      have hsqL : (t,0) ∈ W := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.1]
      have hsqR : (0,t) ∈ W := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.1]
      have eL : sourceCornerHomeoZero (t,0) = diam t :=
        (sourceCornerHomeoZero_eq hηh hsqL).trans (source_corner_edges t).1
      have eR : sourceCornerHomeoZero (0,t) = upper t :=
        (sourceCornerHomeoZero_eq hηh hsqR).trans (source_corner_edges t).2.1
      have hL0 : diam t ∈ U₀ := ⟨(t,0),hsqL,eL⟩
      have hR0 : upper t ∈ U₀ := ⟨(0,t),hsqR,eR⟩
      refine ⟨⟨Or.inl (Or.inl hL0),Or.inl (Or.inl hR0)⟩,?_⟩
      constructor
      · refine (hh0 hL0).trans ?_
        change H₀ (sourceCornerHomeoZero.symm (diam t)) = L t
        rw [←eL,sourceCornerHomeoZero.symm_apply_apply]
        exact (hEdgeH t htη).1
      · refine (hh0 hR0).trans ?_
        change H₀ (sourceCornerHomeoZero.symm (upper t)) = R t
        rw [←eR,sourceCornerHomeoZero.symm_apply_apply]
        exact (hEdgeH t htη).2.1
    by_cases hRight : 1-t < η
    · have htη : 1-t ∈ Ioo (-η) η := ⟨by linarith [ht.2],hRight⟩
      have hsqL : (1-t,0) ∈ W := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.2]
      have hsqR : (0,1-t) ∈ W := by
        constructor <;> constructor <;> dsimp <;> linarith [ht.2]
      have hrev : 1-(1-t)=t := by ring
      have eL : sourceCornerHomeoOne (1-t,0) = diam t := by
        rw [sourceCornerHomeoOne_eq hηh hsqL,(source_corner_edges (1-t)).2.2.1,hrev]
      have eR : sourceCornerHomeoOne (0,1-t) = upper t := by
        rw [sourceCornerHomeoOne_eq hηh hsqR,(source_corner_edges (1-t)).2.2.2,hrev]
      have hL1 : diam t ∈ U₁ := ⟨(1-t,0),hsqL,eL⟩
      have hR1 : upper t ∈ U₁ := ⟨(0,1-t),hsqR,eR⟩
      refine ⟨⟨Or.inl (Or.inr hL1),Or.inl (Or.inr hR1)⟩,?_⟩
      constructor
      · refine (hh1 hL1).trans ?_
        change H₁ (sourceCornerHomeoOne.symm (diam t)) = L t
        rw [←eL,sourceCornerHomeoOne.symm_apply_apply]
        simpa only [hrev] using (hEdgeH (1-t) htη).2.2.1
      · refine (hh1 hR1).trans ?_
        change H₁ (sourceCornerHomeoOne.symm (upper t)) = R t
        rw [←eR,sourceCornerHomeoOne.symm_apply_apply]
        simpa only [hrev] using (hEdgeH (1-t) htη).2.2.2
    have htM : t ∈ Ioo (η/2) (1-η/2) :=
      ⟨by linarith [le_of_not_gt hLeft],by linarith [le_of_not_gt hRight]⟩
    have hB0 : (t,0)∈B := ⟨htM,neg_lt_zero.mpr hδ,hδ⟩
    have eL : eₗ (t,0) = diam t := rfl
    have eR : eᵣ (t,0) = upper t := by change (t,t*(1-t)-0)=_; rw [sub_zero]; rfl
    have hL2 : diam t ∈ Uₗ := ⟨(t,0),hB0,eL⟩
    have hR2 : upper t ∈ Uᵣ := ⟨(t,0),hB0,eR⟩
    refine ⟨⟨Or.inr (Or.inl hL2),Or.inr (Or.inr hR2)⟩,?_⟩
    constructor
    · refine (hhl hL2).trans ?_
      change P (eₗ.symm (diam t)) = L t
      rw [←eL,eₗ.symm_apply_apply]
      exact (hEdgeM t htM).1
    · refine (hhr hR2).trans ?_
      change Q (eᵣ.symm (upper t)) = R t
      rw [←eR,eᵣ.symm_apply_apply]
      exact (hEdgeM t htM).2
  have hFront : frontier lens ⊆ U := by
    intro z hz
    obtain ⟨t,ht|ht⟩ := frontier_lens_edges hz
    · rw [ht]; exact (hEdges t t.property).1.1
    · rw [ht]; exact (hEdges t t.property).1.2
  have hRead := fun t ht => (hEdges t ht).2
  have hInterior : ∀ z ∈ U, JFour.IsInteriorPoint (H z) := by
    intro z hz
    rcases hz with ((hz|hz)|(hz|hz))
    · rcases hz with ⟨w,hw,rfl⟩
      change JFour.IsInteriorPoint (H (sourceCornerHomeoZero w))
      rw [hh0 (show sourceCornerHomeoZero w∈U₀ from ⟨w,hw,rfl⟩)]
      change JFour.IsInteriorPoint (H₀ (sourceCornerHomeoZero.symm (sourceCornerHomeoZero w)))
      rw [sourceCornerHomeoZero.symm_apply_apply]
      exact (hr₀ w hw).2
    · rcases hz with ⟨w,hw,rfl⟩
      change JFour.IsInteriorPoint (H (sourceCornerHomeoOne w))
      rw [hh1 (show sourceCornerHomeoOne w∈U₁ from ⟨w,hw,rfl⟩)]
      change JFour.IsInteriorPoint (H₁ (sourceCornerHomeoOne.symm (sourceCornerHomeoOne w)))
      rw [sourceCornerHomeoOne.symm_apply_apply]
      exact (hr₁ w hw).2
    · rcases hz with ⟨w,hw,rfl⟩
      change JFour.IsInteriorPoint (H (eₗ w))
      rw [hhl (show eₗ w∈Uₗ from ⟨w,hw,rfl⟩)]
      change JFour.IsInteriorPoint (P (eₗ.symm (eₗ w)))
      rw [eₗ.symm_apply_apply]
      exact (hrP w hw).2
    · rcases hz with ⟨w,hw,rfl⟩
      change JFour.IsInteriorPoint (H (eᵣ w))
      rw [hhr (show eᵣ w∈Uᵣ from ⟨w,hw,rfl⟩)]
      change JFour.IsInteriorPoint (Q (eᵣ.symm (eᵣ w)))
      rw [eᵣ.symm_apply_apply]
      exact (hrQ w hw).2
  have hK : IsCompact (frontier lens) :=
    isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1)
  obtain ⟨V,hV,hFV,hVc,hVU,hVi⟩ := compact_injective_buffer H (frontier lens) U hK hU
    hFront hHs.continuousOn (whole_frontier_inj H L R hL hR hLR hRead)
    (fun z hz => exists_open_injOn_plane H z (hHs.contMDiffAt (hU.mem_nhds hz))
      (hHr z hz) (hInterior z hz))
  let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hVc
  have hCE : IsClosedEmbedding (fun z : closure V => H z.val) :=
    (hHs.continuousOn.mono hVU).domRestrict.isClosedEmbedding (injOn_iff_injective.mp hVi)
  exact ⟨H,hU,hFront,hHs,fun z hz => ⟨hHr z hz,hInterior z hz⟩,
    hh0,hh1,hhl,hhr,hRead,V,hV,hFV,hVc,hVU,hCE,
    hCE.isEmbedding.comp (IsEmbedding.inclusion subset_closure)⟩

end Poincare4D.ActualNativeWhitneyCollarPaste
#print axioms Poincare4D.ActualNativeWhitneyCollarPaste.nativeWhitneyCollarPasteTarget_holds
