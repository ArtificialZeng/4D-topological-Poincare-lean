import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRootMeridianCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Remove spurious interior contacts with the root's attaching
meridian from an exterior disk while fixing the prescribed boundary. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

/-- A closed compact sub-band of the meridian chart. -/
def normalMeridianClosedBand (p : Euc2) (a : ℝ) : Set (Euc2 × Euc2) :=
  {z | ‖z.1 - p‖ ≤ a ∧ |‖z.2‖ - 1| ≤ a}

lemma normalMeridianClosedBand_compact (p : Euc2) (a : ℝ) :
    IsCompact (normalMeridianClosedBand p a) := by
  have hcl : IsClosed (normalMeridianClosedBand p a) :=
    (isClosed_le ((continuous_fst.sub continuous_const).norm) continuous_const).inter
      (isClosed_le (continuous_snd.norm.sub continuous_const).abs continuous_const)
  have hsub : normalMeridianClosedBand p a ⊆
      closedBall p a ×ˢ closedBall (0 : Euc2) (1+a) := by
    intro z hz
    exact ⟨mem_closedBall_iff_norm.mpr hz.1,mem_closedBall_zero_iff.mpr (by
      have h := (abs_le.mp hz.2).2
      linarith)⟩
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hcl hsub

/-- If a disk intersects a root thickening only in its boundary
meridian (as a statement about images), use the actual relative product
collar to push every interior-domain contact strictly off the closed
thickening. The boundary is fixed; all motion lies in the prescribed
open room V. No differentiability of the resulting disk is claimed. -/
theorem SmoothModelSurfaceStage4D.exists_rootMeridianProperFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (p : Euc2)
    (hp : ‖p‖ < 1)
    (hpj : ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus < ‖p - punctureCenter S.toThickened.genus j‖)
    {V : Set M} (hV : IsOpen V)
    (F : C(ClosedD2,M))
    (hF : range F ⊆ V)
    (hbdy : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
      S.baseMap (euc2ProdToEuc4 (p,z.1)))
    (hmeet : range F ∩ S.toThickened.thickening ⊆ range (F ∘ boundaryS1ToD2)) :
    ∃ D : C(ClosedD2,M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = F (boundaryS1ToD2 z)) ∧
      range D ⊆ V ∧
      Disjoint (D '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2}) S.toThickened.thickening := by
  classical
  have hmer (z : BoundaryS1) : S.baseMap (euc2ProdToEuc4 (p,z.1)) ∈ V := by
    rw [← hbdy z]
    exact hF ⟨boundaryS1ToD2 z,rfl⟩
  obtain ⟨a,W,inv,ha,ha1,hWo,hWdom,hWinj,hWim,hInvcd,hInvL,hInvR,hbandW,hbandV,hbandT⟩ :=
    S.exists_normalMeridianBand p hp hpj hV hmer
  let P : Euc2 × Euc2 → M := S.baseMap ∘ euc2ProdToEuc4
  let Z := normalMeridianClosedBand p (a/2)
  let U := normalMeridianBand p (a/2)
  have hZU : Z ⊆ normalMeridianBand p a := fun _ hz =>
    ⟨lt_of_le_of_lt hz.1 (half_lt_self ha),lt_of_le_of_lt hz.2 (half_lt_self ha)⟩
  have hUZ : U ⊆ Z := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hPcont : ContinuousOn P (normalMeridianBand p a) :=
    S.contMDiffOn_baseMap.continuousOn.comp contDiff_euc2ProdToEuc4.continuous.continuousOn
      (fun z hz => hWdom (hbandW z hz))
  have hPZclosed : IsClosed (P '' Z) :=
    ((normalMeridianClosedBand_compact p (a/2)).image_of_continuousOn (hPcont.mono hZU)).isClosed
  have hPUopen : IsOpen (P '' U) := by
    change IsOpen ((S.baseMap ∘ euc2ProdToEuc4) '' U)
    rw [image_comp]
    apply isOpen_image_of_contMDiffOn_bijective_fderiv S.isOpen_baseOpenDom
      S.contMDiffOn_baseMap S.bij_fderiv_baseMap
    · exact euc4HomeoEuc2Prod.symm.isOpenMap _ (normalMeridianBand_open p (a/2))
    · rintro _ ⟨z,hz,rfl⟩
      exact hWdom (hbandW z (hZU (hUZ hz)))
  let A := F ⁻¹' (P '' Z)
  let B := F ⁻¹' (P '' U)ᶜ
  have hA : IsClosed A := hPZclosed.preimage F.continuous
  have hB : IsClosed B := hPUopen.isClosed_compl.preimage F.continuous
  let q : A → Euc2 × Euc2 := fun x => euc4ToEuc2Prod (inv (F x.1))
  have hq (x : A) : q x ∈ Z ∧ P (q x) = F x.1 := by
    obtain ⟨z,hz,heq⟩ := x.2
    have hinv : inv (F x.1) = euc2ProdToEuc4 z := by
      rw [← heq]
      exact hInvL _ (hbandW z (hZU hz))
    have hqz : q x = z := by
      change euc4ToEuc2Prod (inv (F x.1)) = z
      rw [hinv,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hqz]
    exact ⟨hz,heq⟩
  have hqcont : Continuous q := euc4HomeoEuc2Prod.continuous.comp
    (hInvcd.continuousOn.comp_continuous (F.continuous.comp continuous_subtype_val)
      (fun x => by
        obtain ⟨z,hz,heq⟩ := x.2
        exact ⟨_,hbandW z (hZU hz),heq⟩))
  let s : A → ℝ := fun x =>
    (1 - ‖(x.1 : Euc2)‖) * (a/2 - ‖(q x).1 - p‖) * (a/2 - |‖(q x).2‖ - 1|)
  have hscont : Continuous s := by
    have hxcont : Continuous (fun x : A => ‖(x.1 : Euc2)‖) :=
      (continuous_subtype_val.comp continuous_subtype_val).norm
    exact ((continuous_const.sub hxcont).mul
      (continuous_const.sub (((continuous_fst.comp hqcont).sub continuous_const).norm))).mul
      (continuous_const.sub (((continuous_snd.comp hqcont).norm.sub continuous_const).abs))
  have hs0 (x : A) : 0 ≤ s x := by
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (norm_le_one_of_closedD2 x.1)) (sub_nonneg.mpr (hq x).1.1))
      (sub_nonneg.mpr (hq x).1.2)
  have hsbound (x : A) : s x ≤ a/4 := by
    have h1 : 1 - ‖(x.1 : Euc2)‖ ≤ 1 := by linarith [norm_nonneg (x.1 : Euc2)]
    have h2 : 0 ≤ a/2 - ‖(q x).1 - p‖ := sub_nonneg.mpr (hq x).1.1
    have h3 : 0 ≤ a/2 - |‖(q x).2‖ - 1| := sub_nonneg.mpr (hq x).1.2
    have h4 : a/2 - ‖(q x).1 - p‖ ≤ a/2 := by linarith [norm_nonneg ((q x).1 - p)]
    have h5 : a/2 - |‖(q x).2‖ - 1| ≤ a/2 := by linarith [abs_nonneg (‖(q x).2‖ - 1)]
    have h6 : (1 - ‖(x.1 : Euc2)‖) * (a/2 - ‖(q x).1 - p‖) ≤ a/2 := by
      exact (mul_le_mul_of_nonneg_right h1 h2).trans (by simpa using h4)
    calc s x ≤ (a/2) * (a/2) :=
      mul_le_mul h6 h5 h3 (by positivity)
      _ ≤ a/4 := by nlinarith
  let t : A → Euc2 × Euc2 := fun x => ((q x).1, (1+s x) • (q x).2)
  have htcont : Continuous t := (continuous_fst.comp hqcont).prodMk
    ((continuous_const.add hscont).smul (continuous_snd.comp hqcont))
  have htnorm (x : A) : ‖(t x).2‖ = (1+s x) * ‖(q x).2‖ := by
    change ‖(1+s x) • (q x).2‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs0 x])]
  have htband (x : A) : t x ∈ normalMeridianBand p a := by
    refine ⟨(hZU (hq x).1).1,?_⟩
    have hnhi := (abs_le.mp (hq x).1.2).2
    have hnlo := (abs_le.mp (hq x).1.2).1
    have htonorm := htnorm x
    have hmore : ‖(q x).2‖ ≤ ‖(t x).2‖ := by
      rw [htonorm]
      nlinarith [mul_nonneg (hs0 x) (norm_nonneg (q x).2)]
    have hupper : ‖(t x).2‖ ≤ (1+a/4)*(1+a/2) := by
      rw [htonorm]
      exact mul_le_mul (by linarith [hsbound x]) (by linarith) (norm_nonneg _) (by positivity)
    exact abs_lt.mpr ⟨by linarith,by nlinarith⟩
  let d : ClosedD2 → M := fun x => if hx : x ∈ A then P (t ⟨x,hx⟩) else F x
  have hdA : ContinuousOn d A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : A.domRestrict d = P ∘ t := by
      funext x
      exact dif_pos x.2
    rw [he]
    exact hPcont.comp_continuous htcont htband
  have hdB (x : ClosedD2) (hx : x ∈ B) : d x = F x := by
    by_cases ha' : x ∈ A
    · have hnotU : q ⟨x,ha'⟩ ∉ U := fun h =>
        hx ⟨_,h,(hq ⟨x,ha'⟩).2⟩
      have hzero : s ⟨x,ha'⟩ = 0 := by
        by_contra hn
        apply hnotU
        have h1 := (hq ⟨x,ha'⟩).1.1
        have h2 := (hq ⟨x,ha'⟩).1.2
        refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
        · intro heq
          exact hn (by simp [s,heq])
        · intro heq
          exact hn (by simp [s,heq])
      have htq : t ⟨x,ha'⟩ = q ⟨x,ha'⟩ := by simp [t,hzero]
      simpa only [d,dif_pos ha',htq] using (hq ⟨x,ha'⟩).2
    · exact dif_neg ha'
  have hdBc : ContinuousOn d B := F.continuous.continuousOn.congr hdB
  have hAB : A ∪ B = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases hx : x ∈ A
      · exact Or.inl hx
      · exact Or.inr (fun he => hx (image_mono hUZ he))
  have hdcont := continuousOn_univ.mp (hAB ▸ hdA.union_of_isClosed hdBc hA hB)
  refine ⟨⟨d,hdcont⟩,?_,?_,?_⟩
  · intro z
    by_cases h : boundaryS1ToD2 z ∈ A
    · let x : A := ⟨boundaryS1ToD2 z,h⟩
      have hzero : s x = 0 := by simp [s,x,boundaryS1ToD2,norm_eq_one_of_boundaryS1 z]
      have htq : t x = q x := by simp [t,hzero]
      change d (boundaryS1ToD2 z) = F (boundaryS1ToD2 z)
      rw [show d (boundaryS1ToD2 z) = P (t x) from dif_pos h,htq]
      exact (hq x).2
    · exact dif_neg h
  · rintro _ ⟨x,rfl⟩
    change d x ∈ V
    by_cases hx : x ∈ A
    · rw [show d x = P (t ⟨x,hx⟩) from dif_pos hx]
      exact hbandV _ (htband _)
    · rw [show d x = F x from dif_neg hx]
      exact hF ⟨x,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hD
    change d x ∈ S.toThickened.thickening at hD
    by_cases hxA : x ∈ A
    · let y : A := ⟨x,hxA⟩
      have htD : P (t y) ∈ S.toThickened.thickening := by
        rwa [show d x = P (t y) from dif_pos hxA] at hD
      have ht_le := (hbandT _ (htband y)).mp htD
      have hq_le : ‖(q y).2‖ ≤ 1 := by
        have hh := htnorm y
        nlinarith [mul_nonneg (hs0 y) (norm_nonneg (q y).2)]
      have hFroot : F x ∈ S.toThickened.thickening := by
        rw [← (hq y).2]
        exact (hbandT _ (hZU (hq y).1)).mpr hq_le
      obtain ⟨z,hz⟩ := hmeet ⟨⟨x,rfl⟩,hFroot⟩
      have hzm : (p,z.1) ∈ normalMeridianBand p a := by
        constructor
        · simpa using ha
        · simpa [norm_eq_one_of_boundaryS1 z] using ha
      have heq : P (q y) = P (p,z.1) := (hq y).2.trans (hz.symm.trans (hbdy z))
      have hinj := hWinj (hbandW _ (hZU (hq y).1)) (hbandW _ hzm) heq
      have hqeq : q y = (p,z.1) := euc4HomeoEuc2Prod.symm.injective hinj
      have hspos : 0 < s y := by
        have hn : ‖(x : Euc2)‖ < 1 := mem_ball_zero_iff.mp hx
        change 0 < (1 - ‖(x : Euc2)‖) * (a/2 - ‖(q y).1 - p‖) * (a/2 - |‖(q y).2‖ - 1|)
        rw [hqeq]
        simp only [sub_self,norm_zero,sub_zero,norm_eq_one_of_boundaryS1 z,abs_zero]
        positivity
      have heqnorm : ‖(q y).2‖ = 1 := by rw [hqeq]; exact norm_eq_one_of_boundaryS1 z
      rw [htnorm y,heqnorm,mul_one] at ht_le
      linarith
    · rw [show d x = F x from dif_neg hxA] at hD
      obtain ⟨z,hz⟩ := hmeet ⟨⟨x,rfl⟩,hD⟩
      apply hxA
      have hzm : (p,z.1) ∈ Z := by
        constructor
        · simp; positivity
        · simp [norm_eq_one_of_boundaryS1 z]; positivity
      exact ⟨(p,z.1),hzm,(hbdy z).symm.trans hz⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.exists_rootMeridianProperFill
