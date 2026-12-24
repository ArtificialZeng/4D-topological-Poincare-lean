import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem cdx24_small_remainder_prod
    (w : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hw : ContDiff ℝ ∞ w) (hD : ∀ x, ‖fderiv ℝ w x‖ ≤ 1/2) :
    Bijective (fun x => x + w x) ∧
      (∀ x, Bijective (fderiv ℝ (fun z => z + w z) x)) := by
  have hLip (x y : Euc 2 × Euc 2) : ‖w x-w y‖ ≤ (1/2:ℝ)*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=w) (s:=Set.univ) (C:=1/2)
      (fun x _ => hw.differentiable (by simp) x) (fun x _ => hD x)
      convex_univ (mem_univ y) (mem_univ x)
  have hInj : Injective (fun x => x+w x) := by
    intro x y heq
    have hsub : x-y=w y-w x :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
    have h := hLip y x
    rw [← hsub,norm_sub_rev y x] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have hSurj : Surjective (fun x => x+w x) := by
    intro y
    let T : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun z => y-w z
    have hT : ContractingWith (⟨1/2,by norm_num⟩:NNReal) T := by
      refine ⟨show (1/2:ℝ)<1 by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (y-w x) (y-w z)≤(1/2:ℝ)*dist x z
      rw [dist_eq_norm,dist_eq_norm,show (y-w x)-(y-w z)=w z-w x by abel]
      exact (hLip z x).trans (by rw [norm_sub_rev])
    obtain ⟨z,hz,-,-⟩ := hT.exists_fixedPoint 0 (by simp)
    have h : y-w z=z := hz
    refine ⟨z,?_⟩
    have he := congrArg (fun u : Euc 2 × Euc 2 => u+w z) h
    simpa only [sub_add_cancel] using he.symm
  refine ⟨⟨hInj,hSurj⟩,fun x => ?_⟩
  have hDeriv : fderiv ℝ (fun z => z+w z) x =
      ContinuousLinearMap.id ℝ (Euc 2 × Euc 2) + fderiv ℝ w x :=
    ((hasFDerivAt_id x).add (hw.differentiable (by simp) x).hasFDerivAt).fderiv
  have hI : Injective (fderiv ℝ (fun z => z+w z) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hDeriv,add_apply,ContinuousLinearMap.id_apply] at hv
    have hn : ‖v‖=‖fderiv ℝ w x v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hv]
      rw [norm_neg]
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) v).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg v))
    rw [← hn] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hI⟩

/-- Smooth compactly supported normal contraction fixing exactly the required
trace (and the zero section). Even a nonclosed set of normal boundary contacts
is eliminated: the smooth cutoff is positive at every point outside T in R,
though no uniform positive lower bound is required. -/
theorem cdx24_exists_smooth_normal_trim {D : Set (Euc 2)} (hD : IsCompact D)
    {T C : Set (Euc 2 × Euc 2)}
    (hT : IsClosed T)
    (hTC : Disjoint T C)
    (hContact : (D ×ˢ Metric.closedBall (0 : Euc 2) 1) ∩ C ⊆ {p | ‖p.2‖ = 1}) :
    ∃ g : Euc 2 × Euc 2 → Euc 2 × Euc 2,
      ContDiff ℝ ∞ g ∧ Bijective g ∧ (∀ p, Bijective (fderiv ℝ g p)) ∧
      (∀ p, (g p).1 = p.1) ∧ (∀ u, g (u,0) = (u,0)) ∧ (∀ p ∈ T, g p = p) ∧
      g '' (D ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ D ×ˢ Metric.closedBall (0 : Euc 2) 1 ∧
      Disjoint (g '' (D ×ˢ Metric.closedBall (0 : Euc 2) 1)) C := by
  let R : Set (Euc 2 × Euc 2) := D ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hR : IsCompact R := hD.prod (isCompact_closedBall _ _)
  obtain ⟨b,hb⟩ := hR.exists_bound_of_continuousOn continuous_id.continuousOn
  let A := max 1 b + 1
  have hApos : 0 < A := by dsimp [A]; linarith [le_max_left (1:ℝ) b]
  have hRA : R ⊆ Metric.ball 0 A := by
    intro p hp
    have hh : ‖p‖ ≤ b := hb p hp
    exact mem_ball_zero_iff.mpr (by dsimp [A]; linarith [hh,le_max_right (1:ℝ) b])
  obtain ⟨χ,hχsupp,hχdiff,hχrange⟩ :=
    (Metric.isOpen_ball.sdiff hT : IsOpen (Metric.ball (0 : Euc 2 × Euc 2) A \ T)).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hχb (p : Euc 2 × Euc 2) : 0 ≤ χ p ∧ χ p ≤ 1 := hχrange ⟨p,rfl⟩
  have hχfix (p : Euc 2 × Euc 2) (hp : p ∈ T) : χ p = 0 := by
    by_contra hn
    exact (show p ∉ Metric.ball 0 A \ T from fun hh => hh.2 hp) (hχsupp ▸ (show p ∈ Function.support χ from hn))
  have hχpos (p : Euc 2 × Euc 2) (hp : p ∈ R) (hn : p ∉ T) : 0 < χ p := by
    have hne : χ p ≠ 0 := show p ∈ Function.support χ from hχsupp.symm ▸ (show p ∈ Metric.ball 0 A \ T from ⟨hRA hp,hn⟩)
    exact lt_of_le_of_ne (hχb p).1 hne.symm
  let w : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => -(χ p) • ((0 : Euc 2),p.2)
  have hwcd : ContDiff ℝ ∞ w := hχdiff.neg.smul (contDiff_const.prodMk contDiff_snd)
  have hwsupp : Function.support w ⊆ Metric.closedBall 0 A := by
    intro p hp
    have hn : p ∈ Function.support χ := by
      intro hz; exact hp (by simp [w,hz])
    rw [hχsupp] at hn
    exact Metric.ball_subset_closedBall hn.1
  have hwcs : HasCompactSupport w :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal hwsupp isClosed_closedBall)
  obtain ⟨c,hc⟩ := (hwcd.continuous_fderiv (by simp)).bounded_above_of_compact_support (hwcs.fderiv (𝕜 := ℝ))
  let L := max 1 c
  have hL : 1 ≤ L := le_max_left _ _
  let e : ℝ := 1 / (2 * L)
  have he0 : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1/2 := by dsimp [e]; apply (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr; nlinarith
  let g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => p + e • w p
  have hgcd : ContDiff ℝ ∞ g := contDiff_id.add (hwcd.const_smul e)
  have hDer (p : Euc 2 × Euc 2) : ‖fderiv ℝ (fun p => e • w p) p‖ ≤ 1/2 := by
    change ‖fderiv ℝ (e • w) p‖ ≤ 1/2
    rw [fderiv_const_smul_field]
    change ‖e • fderiv ℝ w p‖ ≤ 1/2
    rw [norm_smul,Real.norm_of_nonneg he0.le]
    calc e * ‖fderiv ℝ w p‖ ≤ e * L := mul_le_mul_of_nonneg_left ((hc p).trans (le_max_right _ _)) he0.le
      _ = 1/2 := by dsimp [e]; field_simp
  obtain ⟨hgb,hgDb⟩ := cdx24_small_remainder_prod (fun p => e • w p) (hwcd.const_smul e) hDer
  have hfst (p : Euc 2 × Euc 2) : (g p).1 = p.1 := by simp [g,w]
  have hsnd (p : Euc 2 × Euc 2) : (g p).2 = (1 - e * χ p) • p.2 := by
    change p.2 + e • (-(χ p) • p.2) = (1 - e * χ p) • p.2
    rw [smul_smul,sub_smul,one_smul,mul_neg,neg_smul,sub_eq_add_neg]
  have hFac (p : Euc 2 × Euc 2) : 0 < 1 - e * χ p ∧ 1 - e * χ p ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (hχb p).2 he0.le
    have hn := mul_nonneg he0.le (hχb p).1
    simp only [mul_one] at hm
    constructor <;> linarith
  have hgsub : g '' R ⊆ R := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hfst p ▸ hp.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [hsnd,norm_smul,Real.norm_of_nonneg (hFac p).1.le]
    exact (mul_le_mul_of_nonneg_right (hFac p).2 (norm_nonneg p.2)).trans (by simpa using mem_closedBall_zero_iff.mp hp.2)
  refine ⟨g,hgcd,hgb,hgDb,hfst,fun u => by simp [g,w],fun p hp => by simp [g,w,hχfix p hp],hgsub,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ hc'
  have hgp : g p ∈ R := hgsub ⟨p,hp,rfl⟩
  have hn : ‖(g p).2‖ = 1 := hContact ⟨hgp,hc'⟩
  by_cases hpt : p ∈ T
  · have heq : g p = p := by simp [g,w,hχfix p hpt]
    exact Set.disjoint_left.mp hTC hpt (heq ▸ hc')
  · have hpos := hχpos p hp hpt
    rw [hsnd,norm_smul,Real.norm_of_nonneg (hFac p).1.le] at hn
    have hprod : 0 < e * χ p := mul_pos he0 hpos
    have hnorm : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.2
    have hle := mul_le_mul_of_nonneg_left hnorm (hFac p).1.le
    linarith

#print axioms cdx24_exists_smooth_normal_trim
end Poincare4DModern.Core
