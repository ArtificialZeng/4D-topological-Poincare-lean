import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18RelativeCapArcPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.OAIRootBaseMeridianTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A smooth globally embedded arc from any strict punctured-base
point to any clear point of the original attaching circle. The arc
extends beyond the circle. We use the existing quadratic arc, then
pull it back through disjoint compactly-supported shrinks of the
actual puncture disks. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma punctureArc_roundBuffer (c : Euc2) {ρ R : ℝ} (hρ : 0<ρ) :
    (EmbeddedDisc2D.ofRoundBall c hρ).bufferR R=closedBall c (ρ*R) := by
  ext x; constructor
  · rintro ⟨u,hu,rfl⟩
    change c+ρ • u ∈ closedBall c (ρ*R)
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hρ.le
  · intro hx
    have hx' : ‖x-c‖≤ρ*R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    refine ⟨ρ⁻¹ • (x-c),?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hρ,inv_mul_eq_div]
      exact (div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hx')
    · change c+ρ • (ρ⁻¹ • (x-c))=x
      rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,add_sub_cancel]

/-- The actual punctured-plane arc, with arbitrary boundary endpoint,
all finite forbidden parameters avoided, and a smooth embedded
extension past the incoming circle. -/
theorem exists_puncturedBase_arc_to_boundary {g : ℕ} (hg : 1≤g)
    {p q : Euc2} (hp : p∈strictRootPuncturedBase g) (hq : ‖q‖=1)
    {B : Set Euc2} (hB : B.Finite) (hpB : p∉B) (hqB : q∉B) :
    ∃ (γ : ℝ→Euc2) (δ : ℝ),
      0<δ ∧ ContDiff ℝ ∞ γ ∧ γ 0=p ∧ γ 1=q ∧
      Injective γ ∧ (∀ t, deriv γ t≠0) ∧
      (∀ t∈Ico (0:ℝ) 1, γ t∈strictRootPuncturedBase g) ∧
      (∀ t∈Ioc (1:ℝ) (1+δ),1<‖γ t‖) ∧
      Disjoint (γ '' Icc (0:ℝ) 1) B := by
  classical
  let D : Fin g → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofRoundBall (punctureCenter g j) (punctureRadius_pos hg)
  let ρ := punctureRadius g
  have hρ : 0<ρ := punctureRadius_pos hg
  have hBuffer (j : Fin g) (R : ℝ) :
      (D j).bufferR R=closedBall (punctureCenter g j) (ρ*R) :=
    punctureArc_roundBuffer _ hρ
  have hDisc (j : Fin g) : (D j).disc=closedBall (punctureCenter g j) ρ := by
    change (D j).bufferR 1=_
    rw [hBuffer,mul_one]
  have hpD (j : Fin g) : p∉(D j).disc := by
    rw [hDisc,Metric.mem_closedBall,dist_eq_norm]
    exact not_le_of_gt (hp.2 j)
  have hqD (j : Fin g) : q∉(D j).disc := by
    rw [hDisc,Metric.mem_closedBall,dist_eq_norm]
    intro h
    linarith [punctureBall_norm_lt_quarter hg j h]
  let Hole := ⋃ j : Fin g,(D j).disc
  let B' := B \ Hole
  have hB' : B'.Finite := hB.subset sdiff_subset
  have hpB' : p∉B' := fun h => hpB h.1
  have hqB' : q∉B' := fun h => hqB h.1
  let Z := B' ∪ range (fun j : Fin g => punctureCenter g j)
  have hZ : Z.Finite := hB'.union (finite_range _)
  have hCenter (j : Fin g) : punctureCenter g j∈(D j).disc := by
    rw [hDisc]; exact mem_closedBall_self hρ.le
  have hpZ : p∉Z := by
    rintro (h|⟨j,h⟩)
    · exact hpB' h
    · exact hpD j (h ▸ hCenter j)
  have hqZ : q∉Z := by
    rintro (h|⟨j,h⟩)
    · exact hqB' h
    · exact hqD j (h ▸ hCenter j)
  obtain ⟨γ₀,δ,hδ,hγ₀cd,hγ₀p,hγ₀q,hγ₀inj,hγ₀imm,hγ₀open,hγ₀out,hγ₀Z⟩ :=
    exists_2d_quad_arc_avoiding_fin hp.1 hq hZ hpZ hqZ
  let L := γ₀ '' Icc (0:ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image hγ₀cd.continuous
  let Safe := OpenD2 \ (B' ∪ {p,q})
  have hSafeo : IsOpen Safe := Metric.isOpen_ball.sdiff
    (hB'.union ((finite_singleton p).union (finite_singleton q))).isClosed
  have hDSafe (j : Fin g) : (D j).disc ⊆ Safe := by
    intro x hx
    refine ⟨?_,?_⟩
    · rw [hDisc,Metric.mem_closedBall,dist_eq_norm] at hx
      exact mem_ball_zero_iff.mpr ((punctureBall_norm_lt_quarter hg j hx).trans (by norm_num))
    · rintro (h|h)
      · exact h.2 (mem_iUnion.mpr ⟨j,hx⟩)
      · rcases h with h | h
        · exact hpD j (h ▸ hx)
        · exact hqD j (h ▸ hx)
  have hR (j : Fin g) : ∃ R : ℝ, 1<R ∧ R<2 ∧ (D j).bufferR R ⊆ Safe := by
    have hpre : IsOpen ((D j).φ ⁻¹' Safe ∩ ball (0:Euc2) 2) := by
      have h := (D j).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hSafeo
      simpa only [inter_comm] using h
    have hsub : closedBall (0:Euc2) 1 ⊆ (D j).φ ⁻¹' Safe ∩ ball (0:Euc2) 2 :=
      fun u hu => ⟨hDSafe j ⟨u,hu,rfl⟩,Metric.closedBall_subset_ball (by norm_num) hu⟩
    obtain ⟨η,hη,hηsub⟩ := (isCompact_closedBall (0:Euc2) 1).exists_thickening_subset_open hpre hsub
    let a := min (η/2) (1/2)
    have ha : 0<a := lt_min (by positivity) (by norm_num)
    refine ⟨1+a,by linarith,by linarith [min_le_right (η/2) (1/2:ℝ)],?_⟩
    rintro _ ⟨u,hu,rfl⟩
    apply (hηsub ?_).1
    by_cases hle : ‖u‖≤1
    · exact Metric.self_subset_thickening hη _ (mem_closedBall_zero_iff.mpr hle)
    · push Not at hle
      let v := ‖u‖⁻¹ • u
      have hv : v∈ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        dsimp [v]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by linarith),inv_mul_cancel₀ (by linarith)]
      refine Metric.mem_thickening_iff.mpr ⟨v,hv,?_⟩
      rw [dist_eq_norm]
      have he : u-v=(1-‖u‖⁻¹) • u := by dsimp [v]; rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hle.le)),
        sub_mul,one_mul,inv_mul_cancel₀ (by linarith)]
      have hu' := mem_closedBall_zero_iff.mp hu
      have ha' : a≤η/2 := min_le_left _ _
      linarith
  choose R hR1 hR2 hRsub using hR
  let Buf (j : Fin g) := (D j).bufferR (R j)
  have hBufPW : Pairwise (fun i j : Fin g => Disjoint (Buf i) (Buf j)) := by
    intro i j hij
    rw [show Buf i=(D i).bufferR (R i) from rfl,show Buf j=(D j).bufferR (R j) from rfl,
      hBuffer,hBuffer,Set.disjoint_left]
    intro u hi hj
    rw [Metric.mem_closedBall,dist_eq_norm] at hi hj
    have htri := norm_add_le (punctureCenter g i-u) (u-punctureCenter g j)
    rw [show punctureCenter g i-u+(u-punctureCenter g j)=punctureCenter g i-punctureCenter g j by abel,
      norm_sub_rev (punctureCenter g i) u] at htri
    have hs := punctureCenter_sep hg hij
    change 4*ρ≤‖punctureCenter g i-punctureCenter g j‖ at hs
    nlinarith only [hi,hj,htri,hs,mul_lt_mul_of_pos_left (hR2 i) hρ,
      mul_lt_mul_of_pos_left (hR2 j) hρ]
  have hε (j : Fin g) : ∃ ε : ℝ,0<ε ∧ ε<1 ∧
      Disjoint ((D j).φ '' closedBall (0:Euc2) ε) L := by
    have hjnot : punctureCenter g j∉L := fun h =>
      Set.disjoint_left.mp hγ₀Z h (Or.inr ⟨j,rfl⟩)
    let O := (D j).φ ⁻¹' Lᶜ ∩ ball (0:Euc2) 2
    have hOo : IsOpen O := by
      have h := (D j).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hLc.isClosed.isOpen_compl
      simpa only [O,inter_comm] using h
    have h0 : (0:Euc2)∈O := by
      refine ⟨?_,mem_ball_self (by norm_num)⟩
      change punctureCenter g j+ρ • (0:Euc2)∉L
      simpa using hjnot
    obtain ⟨d,hd,hdO⟩ := Metric.isOpen_iff.mp hOo 0 h0
    let ε := min (d/2) (1/2)
    refine ⟨ε,lt_min (by positivity) (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩
    apply (hdO ?_).1
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hu).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
  choose ε hε0 hε1 hεdisj using hε
  choose Ψ hΨcd hΨinv hΨout hΨin using fun j : Fin g =>
    (D j).exists_shrink_diffeo_in (hR1 j) (hR2 j) (hε0 j) (hε1 j)
  have hComp : ∀ n : ℕ, n≤g → ∃ Φ : Euc2≃ₜEuc2,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ y, (∀ j : Fin g,j.1<n → y∉Buf j) → Φ y=y ∧ Φ.symm y=y) ∧
      (∀ j : Fin g,j.1<n → ∀ y∈Buf j, Φ y=Ψ j y ∧ Φ.symm y=(Ψ j).symm y) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl _,contDiff_id,contDiff_id,fun _ _ => ⟨rfl,rfl⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ,hΦcd,hΦinv,hΦout,hΦin⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin g := ⟨k,hk⟩
      let Φ' := Φ.trans (Ψ j₀)
      refine ⟨Φ',(hΨcd j₀).comp hΦcd,hΦinv.comp (hΨinv j₀),?_,?_⟩
      · intro y hy
        have h1 := hΦout y (fun j hj => hy j (Nat.lt_succ_of_lt hj))
        have h2 := hΨout j₀ y (hy j₀ (Nat.lt_succ_self k))
        exact ⟨by dsimp [Φ']; rw [h1.1,h2.1],by dsimp [Φ']; rw [h2.2,h1.2]⟩
      · intro j hj y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hne : j≠j₀ := fun h => by subst j; exact Nat.lt_irrefl _ hlt
          have hn : y∉Buf j₀ := Set.disjoint_left.mp (hBufPW hne) hy
          have hIn : Ψ j y∈Buf j := by
            by_contra hnot
            have hfix := (hΨout j _ hnot).2
            rw [(Ψ j).symm_apply_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hn' : Ψ j y∉Buf j₀ := Set.disjoint_left.mp (hBufPW hne) hIn
          have h := hΦin j hlt y hy
          exact ⟨by dsimp [Φ']; rw [h.1,(hΨout j₀ _ hn').1],
            by dsimp [Φ']; rw [(hΨout j₀ y hn).2,h.2]⟩
        · have hj' : j=j₀ := Fin.ext heq
          subst j
          have hn : ∀ i : Fin g,i.1<k → y∉Buf i := fun i hi =>
            Set.disjoint_left.mp (hBufPW (fun h => by subst i; exact Nat.lt_irrefl _ hi)) hy
          have hin : (Ψ j₀).symm y∈Buf j₀ := by
            by_contra hnot
            have hfix := (hΨout j₀ _ hnot).1
            rw [(Ψ j₀).apply_symm_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hn' : ∀ i : Fin g,i.1<k → (Ψ j₀).symm y∉Buf i := fun i hi =>
            Set.disjoint_left.mp (hBufPW (fun h => by subst i; exact Nat.lt_irrefl _ hi)) hin
          exact ⟨by dsimp [Φ']; rw [(hΦout y hn).1],
            by dsimp [Φ']; exact (hΦout _ hn').2⟩
  obtain ⟨Φ,hΦcd,hΦinv,hΦout,hΦin⟩ := hComp g le_rfl
  let P : SmoothEucDiffeo 2 := ⟨Φ.toEquiv,hΦcd,hΦinv⟩
  let γ : ℝ→Euc2 := Φ.symm ∘ γ₀
  have hγcd : ContDiff ℝ ∞ γ := hΦinv.comp hγ₀cd
  have hFixOutside (u : Euc2) (hu : 1≤‖u‖) : Φ u=u ∧ Φ.symm u=u :=
    hΦout u fun j _ hj => (not_lt_of_ge hu) (mem_ball_zero_iff.mp (hRsub j hj).1)
  have hpfix : Φ.symm p=p := (hΦout p fun j _ hj =>
    (hRsub j hj).2 (Or.inr (Or.inl rfl))).2
  have hqfix : Φ.symm q=q := (hFixOutside q hq.ge).2
  have hγdisc : ∀ t∈Icc (0:ℝ) 1,∀ j : Fin g,γ t∉(D j).disc := by
    intro t ht j hD
    have hBuf : γ t∈Buf j := by
      obtain ⟨u,hu,heq⟩ := hD
      exact ⟨u,closedBall_subset_closedBall (hR1 j).le hu,heq⟩
    have hφ := (hΦin j j.2 _ hBuf).1
    change Φ (Φ.symm (γ₀ t))=Ψ j (γ t) at hφ
    rw [Φ.apply_symm_apply] at hφ
    have hmem := hΨin j (γ t) hD
    rw [←hφ] at hmem
    exact Set.disjoint_left.mp (hεdisj j) hmem ⟨t,ht,rfl⟩
  refine ⟨γ,δ,hδ,hγcd,?_,?_,Φ.symm.injective.comp hγ₀inj,?_,?_,?_,?_⟩
  · change Φ.symm (γ₀ 0)=p
    rw [hγ₀p,hpfix]
  · change Φ.symm (γ₀ 1)=q
    rw [hγ₀q,hqfix]
  · intro t
    have hchain := (hΦinv.differentiable (by simp) (γ₀ t)).hasFDerivAt.comp_hasDerivAt t
      ((hγ₀cd.differentiable (by simp) t).hasDerivAt)
    have hd : deriv γ t = (fderiv ℝ Φ.symm (γ₀ t)) (deriv γ₀ t) :=
      hchain.deriv
    rw [hd]
    intro hzero
    apply hγ₀imm t
    exact (P.symm.bijective_fderiv (γ₀ t)).1 (hzero.trans (map_zero _).symm)
  · intro t ht
    refine ⟨?_,fun j => ?_⟩
    · by_contra! hout
      have hfix := (hFixOutside (γ t) hout).1
      change Φ (Φ.symm (γ₀ t))=γ t at hfix
      rw [Φ.apply_symm_apply] at hfix
      exact (not_lt_of_ge hout) (hfix ▸ hγ₀open t ht)
    · have h := hγdisc t ⟨ht.1,ht.2.le⟩ j
      rw [hDisc,Metric.mem_closedBall,dist_eq_norm] at h
      exact lt_of_not_ge h
  · intro t ht
    have h := hγ₀out t ht
    change 1<‖Φ.symm (γ₀ t)‖
    rw [(hFixOutside _ h.le).2]
    exact h
  · rw [Set.disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hBhit
    have hBhit' : γ t∈B' := ⟨hBhit,fun h => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact hγdisc t ht j hj⟩
    have hfix := (hΦout (γ t) fun j _ hj => (hRsub j hj).2 (Or.inl hBhit')).1
    change Φ (Φ.symm (γ₀ t))=γ t at hfix
    rw [Φ.apply_symm_apply] at hfix
    exact Set.disjoint_left.mp hγ₀Z ⟨t,ht,rfl⟩ (Or.inl (hfix.symm ▸ hBhit'))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_puncturedBase_arc_to_boundary
