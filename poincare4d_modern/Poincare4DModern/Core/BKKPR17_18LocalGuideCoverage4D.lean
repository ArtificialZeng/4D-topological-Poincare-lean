import Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

/-! Finite actual guide disks for a moving compact surface meeting a
fixed sheet in finitely many points. Each guide is obtained inside a
local smooth product chart with arbitrarily small normal width, so its
whole attaching region is disjoint from the moving core. An open
neighborhood of each crossing is covered on the fixed sheet. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M}

/-- A local smooth product chart at a fixed-sheet point produces an
actual embedded framed guide disk. The attaching torus misses the
closed moving surface, and the full guide misses the protected set.
There is an ambient *open* neighborhood of the crossing on which
the fixed sheet is contained in the guide core. -/
theorem exists_local_framedGuide_of_isolated_sheet_crossing
    {A S B : Set M} (hAc : IsClosed A) (hBc : IsClosed B)
    {x : M} (hxA : x ∈ A) (hxS : x ∈ S) (hxB : x ∉ B)
    (hAS : (A ∩ S).Finite)
    (H : Euc4 → M) (W₀ : Set Euc4) (p : Euc2)
    (hWo : IsOpen W₀) (hWp : euc2ProdToEuc4 (p,0) ∈ W₀)
    (hHx : H (euc2ProdToEuc4 (p,0)) = x)
    (hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W₀)
    (hHbij : ∀ z ∈ W₀, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z))
    (hHinj : InjOn H W₀)
    (hHK : Disjoint (H '' W₀) K)
    (hHS : ∀ z ∈ W₀, H z ∈ S ↔ (euc4ToEuc2Prod z).2 = 0) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF) (O : Set M),
      IsOpen O ∧ x ∈ O ∧ S ∩ O ⊆ range F.core ∧ range F.core ⊆ S ∧
      Disjoint (range bF.map) A ∧ Disjoint (range F.framing) B ∧
      Injective F.framing ∧
      (∀ z : StandardHandle, Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 z)) ∘ F.extMap) (handleToEuc4 z))) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ u : ClosedD2,
        euc2ProdToEuc4 (p+r • u.1,0) ∈ W₀ ∧ F.core u = H (euc2ProdToEuc4 (p+r • u.1,0)) := by
  classical
  let X : Set M := (A ∩ S) \ {x}
  have hXc : IsClosed X := (hAS.subset sdiff_subset).isClosed
  let W := W₀ ∩ H ⁻¹' (B ∪ X)ᶜ
  have hWo' : IsOpen W := hHcd.continuousOn.isOpen_inter_preimage hWo
    (hBc.union hXc).isOpen_compl
  have hpW : euc2ProdToEuc4 (p,0) ∈ W := ⟨hWp,by
    change H (euc2ProdToEuc4 (p,0)) ∉ B ∪ X
    rw [hHx]
    intro h
    exact h.elim hxB (fun hX => hX.2 rfl)⟩
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hWo' _ hpW
  let r : ℝ := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  let C : Set Euc4 := euc2ProdToEuc4 '' (sphere p r ×ˢ {(0:Euc2)})
  have hCc : IsCompact C := ((isCompact_sphere _ _).prod isCompact_singleton).image
    euc2ProdToEuc4CLM.continuous
  have hCW : C ⊆ W := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hv0 : v=0 := hv
    subst v
    apply hδW
    rw [Metric.mem_ball,dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le u 0 p 0
    rw [sub_self,norm_zero,add_zero] at h
    have hu' : ‖u-p‖=r := by simpa [Metric.mem_sphere,dist_eq_norm] using hu
    rw [hu'] at h
    dsimp [r] at h
    linarith
  have hCA : C ⊆ W ∩ H ⁻¹' Aᶜ := by
    intro z hz
    have hzW := hCW hz
    refine ⟨hzW,?_⟩
    intro hzA
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hz
    have hv0 : v=0 := hv
    subst v
    have hzS := (hHS _ hzW.1).mpr (by rw [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hzNotX : H (euc2ProdToEuc4 (u,0)) ∉ X := fun h => hzW.2 (Or.inr h)
    have heq : H (euc2ProdToEuc4 (u,0)) = x := by
      by_contra hne
      exact hzNotX ⟨⟨hzA,hzS⟩,hne⟩
    have heq' := hHinj hzW.1 hWp (heq.trans hHx.symm)
    have hup : u=p := by
      have h := congrArg euc4ToEuc2Prod heq'
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact congrArg Prod.fst h
    subst u
    have hh : (0:ℝ)=r := by simpa [Metric.mem_sphere] using hu
    exact hr.ne hh
  have hWAc : IsOpen (W ∩ H ⁻¹' Aᶜ) :=
    (hHcd.continuousOn.mono inter_subset_left).isOpen_inter_preimage hWo' hAc.isOpen_compl
  obtain ⟨η₀,hη₀,hηC⟩ := hCc.exists_thickening_subset_open hWAc hCA
  let η : ℝ := min (δ/4) (η₀/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ/4 := min_le_left _ _
  have hηη₀ : η ≤ η₀/2 := min_le_right _ _
  let L : Euc4 → Euc4 := affDisc4D p r ∘ scaleV4D η
  let L' : Euc4 → Euc4 := scaleV4D η⁻¹ ∘ affDisc4DInv p r
  have hLinv : LeftInverse L' L := by
    intro z
    change scaleV4D η⁻¹ (affDisc4DInv p r (affDisc4D p r (scaleV4D η z))) = z
    rw [affDisc4D_leftInv p hr.ne',scaleV4D_leftInv hη.ne']
  have hLcd : ContDiff ℝ ∞ L :=
    (contDiff_affDisc4D p r).comp (contDiff_scaleV4D η)
  have hLbij (z : Euc4) : Bijective (fderiv ℝ L z) := by
    rw [show L=affDisc4D p r ∘ scaleV4D η from rfl,
      fderiv_comp z ((contDiff_affDisc4D p r).differentiable (by simp) _)
        ((contDiff_scaleV4D η).differentiable (by simp) _)]
    exact (affDisc4D_bijective_fderiv p hr.ne' _).comp (scaleV4D_bijective_fderiv hη.ne' _)
  have hLcoords (u v : Euc2) : L (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (p+r • u,η • v) := by
    simp [L,affDisc4D,scaleV4D,Function.comp_def,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hLhandle (q : StandardHandle) : L (handleToEuc4 q) ∈ W := by
    apply hδW
    rw [show handleToEuc4 q=euc2ProdToEuc4 (q.1.1,q.2.1) from rfl,hLcoords,
      Metric.mem_ball,dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le (p+r • q.1.1) (η • q.2.1) p 0
    rw [add_sub_cancel_left,sub_zero,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hη] at h
    dsimp only [r] at h
    nlinarith only [h,hηδ,hr,hη,mem_closedBall_zero_iff.mp q.1.2,
      mem_closedBall_zero_iff.mp q.2.2,hδ]
  have hLbdy (q : attachingRegion) : H (L (handleToEuc4 q.1)) ∉ A := by
    have hnear : L (handleToEuc4 q.1) ∈ Metric.thickening η₀ C := by
      rw [show handleToEuc4 q.1=euc2ProdToEuc4 (q.1.1.1,q.1.2.1) from rfl,hLcoords]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p+r • q.1.1.1,0),
        ⟨(p+r • q.1.1.1,0),⟨?_,rfl⟩,rfl⟩,?_⟩
      · rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_pos hr,mem_sphere_zero_iff_norm.mp q.2,mul_one]
      · rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le (p+r • q.1.1.1) (η • q.1.2.1)
          (p+r • q.1.1.1) 0
        rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hη] at h
        nlinarith only [h,hηη₀,hη,mem_closedBall_zero_iff.mp q.1.2.2,hη₀]
    exact (hηC hnear).2
  let P := L ⁻¹' W
  have hPo : IsOpen P := hWo'.preimage hLcd.continuous
  have hPsub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ P := by
    rintro _ ⟨q,_,rfl⟩
    exact hLhandle q
  let F₀ : Euc4 → M := H ∘ L
  have hF₀cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F₀ P :=
    (hHcd.mono inter_subset_left).comp hLcd.contMDiff.contMDiffOn (fun _ h => h)
  have hF₀bij (z : Euc4) (hz : z ∈ P) : Bijective
      (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z) := by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (H (L z)) ∘ H) (L z) := by
      have hcd := hHcd.contMDiffAt (hWo.mem_nhds hz.1)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe,Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ L z := (hLcd.differentiable (by simp)) z
    change Bijective (fderiv ℝ ((chartAt Euc4 (H (L z)) ∘ H) ∘ L) z)
    rw [fderiv_comp z h1 h2]
    exact (hHbij _ hz.1).comp (hLbij z)
  obtain ⟨E,hEd,hEv,hEq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hPo hPsub hF₀cd
  have hEbij (q : StandardHandle) : Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 q)) ∘ E) (handleToEuc4 q)) := by
    have hev : (chartAt Euc4 (E (handleToEuc4 q)) ∘ E) =ᶠ[𝓝 (handleToEuc4 q)]
        (chartAt Euc4 (F₀ (handleToEuc4 q)) ∘ F₀) := by
      rw [hEq q]
      exact (hEv _ ⟨q,trivial,rfl⟩).mono fun _ hu => congrArg _ hu
    rw [hev.fderiv_eq]
    exact hF₀bij _ (hPsub ⟨q,trivial,rfl⟩)
  let Φ : C(StandardHandle,M) := ⟨E ∘ handleToEuc4,hEd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hΦeq (q : StandardHandle) : Φ q = F₀ (handleToEuc4 q) := hEq q
  have hΦinj : Injective Φ := by
    intro a c h
    rw [hΦeq a,hΦeq c] at h
    exact isEmbedding_handleToEuc4.injective (hLinv.injective
      (hHinj (hLhandle a).1 (hLhandle c).1 h))
  have hΦK : Disjoint (range Φ) K := hHK.mono_left (by
    rintro _ ⟨q,rfl⟩
    exact ⟨L (handleToEuc4 q),(hLhandle q).1,(hΦeq q).symm⟩)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let bF : FramedDiskBoundary M K := ⟨Φ ∘ Subtype.val,
    (Φ.continuous.isClosedEmbedding hΦinj).isEmbedding.comp IsEmbedding.subtypeVal,
    hΦK.mono_left (by rintro _ ⟨q,rfl⟩; exact ⟨q.1,rfl⟩)⟩
  let F : CInfFramedDisc bF :=
    { framing := Φ
      agrees_boundary := fun _ => rfl
      disjoint_K := hΦK
      locally_injective := fun _ => ⟨univ,univ_mem,hΦinj.injOn⟩
      extMap := E
      contMDiff_extMap := hEd
      extMap_eq := fun _ => rfl }
  let J : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hJo : IsOpen J := (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hJsub : J ⊆ P := by
    intro z hz
    let q : StandardHandle := (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.le⟩)
    have hq : handleToEuc4 q=z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [←hq]
    exact hLhandle q
  let O := F₀ '' J
  have hOo : IsOpen O := isOpen_image_of_contMDiffOn_bijective_fderiv hPo hF₀cd hF₀bij hJo hJsub
  have hxO : x ∈ O := by
    refine ⟨euc2ProdToEuc4 (0,0),?_,?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (0,0))).1‖ < 1 ∧ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp
    · change H (L (euc2ProdToEuc4 (0,0))) = x
      rw [hLcoords,smul_zero,smul_zero,add_zero,hHx]
  refine ⟨bF,F,O,hOo,hxO,?_,?_,?_,?_,hΦinj,hEbij,r,hr,?_⟩
  · rintro y ⟨hyS,⟨z,hz,rfl⟩⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hz.1.le⟩
    have hzw := hJsub hz
    have hzero : (euc4ToEuc2Prod (L z)).2=0 := (hHS _ hzw.1).mp hyS
    have hzcoords : L z=euc2ProdToEuc4 (p+r • (euc4ToEuc2Prod z).1,
      η • (euc4ToEuc2Prod z).2) := by
      conv_lhs => rw [←euc2ProdToEuc4_euc4ToEuc2Prod z,hLcoords]
    rw [hzcoords,euc4ToEuc2Prod_euc2ProdToEuc4] at hzero
    have hv : (euc4ToEuc2Prod z).2=0 := (smul_eq_zero.mp hzero).resolve_left hη.ne'
    let q : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    have hq : handleToEuc4 q=z := by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,0)=z
      rw [←hv,euc2ProdToEuc4_euc4ToEuc2Prod]
    exact ⟨u,by change Φ q=F₀ z; rw [hΦeq q,hq]⟩
  · rintro _ ⟨u,rfl⟩
    let q : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    change Φ q ∈ S
    rw [hΦeq q]
    apply (hHS _ (hLhandle q).1).mpr
    change (euc4ToEuc2Prod (L (euc2ProdToEuc4 (u.1,0)))).2=0
    rw [hLcoords,euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero]
  · rw [Set.disjoint_left]
    rintro _ ⟨q,rfl⟩
    change Φ q.1 ∉ A
    rw [hΦeq q.1]
    exact hLbdy q
  · rw [Set.disjoint_left]
    rintro _ ⟨q,rfl⟩ hB
    change Φ q ∈ B at hB
    rw [hΦeq q] at hB
    exact (hLhandle q).2 (Or.inl hB)
  · intro u
    let q : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    have hq : L (handleToEuc4 q)=euc2ProdToEuc4 (p+r • u.1,0) := by
      change L (euc2ProdToEuc4 (u.1,0))=_
      rw [hLcoords,smul_zero]
    refine ⟨hq ▸ (hLhandle q).1,?_⟩
    change Φ q=_
    rw [hΦeq q]
    change H (L (handleToEuc4 q))=_
    rw [hq]

/-- Select a finite family of local framed guides covering every actual
intersection between a closed moving core and the fixed sheet.
This does not demand that the whole ambient root neighborhood be
Euclidean. Each crossing has its own strictly local sheet chart. -/
theorem exists_finite_framedGuides_of_sheet_crossings
    {A S B : Set M} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : Disjoint (A ∩ S) B) (hAS : (A ∩ S).Finite)
    (hcharts : ∀ x ∈ A ∩ S, ∃ (H : Euc4 → M) (W : Set Euc4) (p : Euc2),
      IsOpen W ∧ euc2ProdToEuc4 (p,0) ∈ W ∧ H (euc2ProdToEuc4 (p,0)) = x ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z)) ∧
      InjOn H W ∧ Disjoint (H '' W) K ∧
      (∀ z ∈ W, H z ∈ S ↔ (euc4ToEuc2Prod z).2 = 0)) :
    ∃ (n : ℕ) (bF : Fin n → FramedDiskBoundary M K) (F : ∀ j, CInfFramedDisc (bF j))
      (O : Fin n → Set M),
      (∀ j, IsOpen (O j)) ∧ A ∩ S ⊆ ⋃ j, O j ∧
      (∀ j, S ∩ O j ⊆ range (F j).core) ∧
      (∀ j, range (F j).core ⊆ S) ∧
      (∀ j, Disjoint (range (bF j).map) A) ∧
      (∀ j, Disjoint (range (F j).framing) B) ∧
      (∀ j, Injective (F j).framing) ∧
      (∀ j (z : StandardHandle), Bijective
        (fderiv ℝ (chartAt Euc4 ((F j).extMap (handleToEuc4 z)) ∘ (F j).extMap) (handleToEuc4 z))) := by
  classical
  let : Fintype (A ∩ S : Set M) := hAS.fintype
  let n := Fintype.card (A ∩ S : Set M)
  let e := Fintype.equivFin (A ∩ S : Set M)
  have hlocal (j : Fin n) := hcharts (e.symm j).1 (e.symm j).2
  choose H W p hWo hWp hHx hHcd hHbij hHinj hHK hHS using hlocal
  have hguide (j : Fin n) := exists_local_framedGuide_of_isolated_sheet_crossing hAc hBc
    (e.symm j).2.1 (e.symm j).2.2
    (fun h => Set.disjoint_left.mp hAB (e.symm j).2 h) hAS
    (H j) (W j) (p j) (hWo j) (hWp j) (hHx j) (hHcd j) (hHbij j)
    (hHinj j) (hHK j) (hHS j)
  choose bF F O hOo hOmem hSO hFsub hbFA hFB hFi hFbij _hData using hguide
  refine ⟨n,bF,F,O,hOo,?_,hSO,hFsub,hbFA,hFB,hFi,hFbij⟩
  intro x hx
  refine mem_iUnion.mpr ⟨e ⟨x,hx⟩,?_⟩
  simpa using hOmem (e ⟨x,hx⟩)

end
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_local_framedGuide_of_isolated_sheet_crossing
#print axioms Poincare4DModern.Core.exists_finite_framedGuides_of_sheet_crossings
