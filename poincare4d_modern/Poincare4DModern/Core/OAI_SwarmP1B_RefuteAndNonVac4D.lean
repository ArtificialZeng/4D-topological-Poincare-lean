import Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D

/-! The local Brouwer obstruction used in the Decision 4 attack.
The obstruction below concerns *all* continuous replacement cores, not just
the original intersecting disks or smooth perturbations of them. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def swarmClamp (x : Euc2) : ClosedD2 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

private theorem continuous_swarmClamp : Continuous swarmClamp := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)))).smul continuous_id

private theorem swarmClamp_eq_of_le {x : Euc2} (h : ‖x‖ ≤ 1) :
    (swarmClamp x : Euc2) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

private theorem swarmClamp_eq_of_norm_lt {x : Euc2} (h : ‖(swarmClamp x : Euc2)‖ < 1) :
    (swarmClamp x : Euc2) = x := by
  apply swarmClamp_eq_of_le
  by_contra! hn
  change ‖(max 1 ‖x‖)⁻¹ • x‖ < 1 at h
  rw [max_eq_right hn.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (zero_lt_one.trans hn)), inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hn))] at h
  exact (lt_irrefl _ h)

/-- Brouwer for the actual four-dimensional product of two closed unit disks.
The product retracts onto itself from a rescaled Euclidean 4-ball by coordinate
clamping; the proof calls the homological no-retraction based fixed point theorem. -/
theorem swarm_brouwer_standardHandle (F : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2)
    (hF : Continuous F) : ∃ p, F p = p := by
  let e : ClosedD2 × ClosedD2 → stdDisk 4 := fun p =>
    ⟨(1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1,p.2.1), by
      have hnorm : ‖euc2ProdToEuc4 (p.1.1,p.2.1)‖ ≤ ‖p.1.1‖ + ‖p.2.1‖ := by
        have hzero : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = 0 := by
          ext i; fin_cases i <;> rfl
        simpa only [hzero, sub_zero, norm_zero] using norm_euc2ProdToEuc4_sub_le p.1.1 p.2.1 0 0
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]⟩
  let d : stdDisk 4 → ClosedD2 × ClosedD2 := fun z =>
    (swarmClamp ((2:ℝ) • (euc4ToEuc2Prod z.1).1), swarmClamp ((2:ℝ) • (euc4ToEuc2Prod z.1).2))
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact (continuous_const (y := (1/2:ℝ))).smul (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hfst : Continuous (fun z : stdDisk 4 => (euc4ToEuc2Prod z.1).1) :=
    continuous_fst.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val)
  have hsnd : Continuous (fun z : stdDisk 4 => (euc4ToEuc2Prod z.1).2) :=
    continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val)
  have hfst' : Continuous (fun z : stdDisk 4 => (2:ℝ) • (euc4ToEuc2Prod z.1).1) :=
    (continuous_const (y := (2:ℝ))).smul hfst
  have hsnd' : Continuous (fun z : stdDisk 4 => (2:ℝ) • (euc4ToEuc2Prod z.1).2) :=
    (continuous_const (y := (2:ℝ))).smul hsnd
  have hd : Continuous d :=
    (continuous_swarmClamp.comp hfst').prodMk (continuous_swarmClamp.comp hsnd')
  have hde (p : ClosedD2 × ClosedD2) : d (e p) = p := by
    have hz : euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1,p.2.1)) =
        ((1 / 2 : ℝ) • p.1.1, (1 / 2 : ℝ) • p.2.1) := by
      apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
    have hcancel (u : Euc2) : (2:ℝ) • ((1/2:ℝ) • u) = u := by
      rw [smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change (swarmClamp ((2:ℝ) • (euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4
        (p.1.1,p.2.1))).1) : Euc2) = p.1.1
      rw [hz, hcancel, swarmClamp_eq_of_le (mem_closedBall_zero_iff.mp p.1.2)]
    · change (swarmClamp ((2:ℝ) • (euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4
        (p.1.1,p.2.1))).2) : Euc2) = p.2.1
      rw [hz, hcancel, swarmClamp_eq_of_le (mem_closedBall_zero_iff.mp p.2.2)]
  let H : C(stdDisk 4, stdDisk 4) := ⟨e ∘ F ∘ d, he.comp (hF.comp hd)⟩
  obtain ⟨z, hz⟩ := brouwer_fixed_point_stdDisk 4 H
  refine ⟨d z, ?_⟩
  have h := congrArg d hz
  change d (e (F (d z))) = d z at h
  exact (hde (F (d z))).symm.trans h

/-- The two disk cores cannot be made disjoint while confined to their
crossing slabs and retaining the complementary boundary circles. -/
theorem swarm_crossing_disks_intersect
    (f g : C(ClosedD2, Euc2 × Euc2))
    (hf : ∀ u : ClosedD2, ‖u.1‖ = 1 → f u = (u.1, 0))
    (hg : ∀ v : ClosedD2, ‖v.1‖ = 1 → g v = (0, v.1))
    (hfsmall : ∀ u, ‖(f u).2‖ < 1)
    (hgsmall : ∀ v, ‖(g v).1‖ < 1) :
    ∃ u v, f u = g v := by
  let F : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
    (swarmClamp (p.1.1 - (f p.1).1 + (g p.2).1),
     swarmClamp (p.2.1 - (g p.2).2 + (f p.1).2))
  have hF : Continuous F := by
    apply Continuous.prodMk
    · exact continuous_swarmClamp.comp (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_fst.comp (f.continuous.comp continuous_fst))).add
        (continuous_fst.comp (g.continuous.comp continuous_snd)))
    · exact continuous_swarmClamp.comp (((continuous_subtype_val.comp continuous_snd).sub
        (continuous_snd.comp (g.continuous.comp continuous_snd))).add
        (continuous_snd.comp (f.continuous.comp continuous_fst)))
  obtain ⟨⟨u,v⟩, hp⟩ := swarm_brouwer_standardHandle F hF
  have h₁ : (swarmClamp (u.1 - (f u).1 + (g v).1) : Euc2) = u.1 :=
    congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hp
  have h₂ : (swarmClamp (v.1 - (g v).2 + (f u).2) : Euc2) = v.1 :=
    congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hp
  have hu : ‖u.1‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) ?_
    intro hn
    rw [hf u hn, sub_self, zero_add, swarmClamp_eq_of_le (hgsmall v).le] at h₁
    rw [← h₁] at hn
    exact (ne_of_lt (hgsmall v)) hn
  have hv : ‖v.1‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) ?_
    intro hn
    rw [hg v hn, sub_self, zero_add, swarmClamp_eq_of_le (hfsmall u).le] at h₂
    rw [← h₂] at hn
    exact (ne_of_lt (hfsmall u)) hn
  rw [swarmClamp_eq_of_norm_lt (h₁.symm ▸ hu)] at h₁
  rw [swarmClamp_eq_of_norm_lt (h₂.symm ▸ hv)] at h₂
  refine ⟨u,v,Prod.ext ?_ ?_⟩
  · calc
      (f u).1 = u.1 - (u.1 - (f u).1 + (g v).1) + (g v).1 := by abel
      _ = (g v).1 := by rw [h₁, sub_self, zero_add]
  · calc
      (f u).2 = v.1 - (g v).2 + (f u).2 - v.1 + (g v).2 := by abel
      _ = (g v).2 := by rw [h₂, sub_self, zero_add]

/-- A concrete local two-disk crossing can be separated by leaving its
original slab, preserving both exact boundary core parametrizations.
This does not claim the much stronger full grope-handoff non-vacuity. -/
theorem swarm_local_enlargement_nonvacuous :
    ∃ f g f' : C(ClosedD2, Euc2 × Euc2),
      Injective f ∧ Injective g ∧ Injective f' ∧
      (∀ u, f u = (u.1,0)) ∧ (∀ v, g v = (0,v.1)) ∧
      (range f ∩ range g = {(0,0)}) ∧
      (∀ u : ClosedD2, ‖u.1‖ = 1 → f' u = f u) ∧
      Disjoint (range f') (range g) ∧
      (∃ u, 1 < ‖(f' u).2‖) := by
  let e : Euc2 := EuclideanSpace.single 0 (2:ℝ)
  have he : ‖e‖ = 2 := by simp [e]
  let f : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun u => (u.1,0), continuous_subtype_val.prodMk continuous_const⟩
  let g : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun v => (0,v.1), continuous_const.prodMk continuous_subtype_val⟩
  let f' : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun u => (u.1,(1 - ‖u.1‖ ^ 2) • e),
      continuous_subtype_val.prodMk
        ((continuous_const.sub (continuous_subtype_val.norm.pow 2)).smul continuous_const)⟩
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  refine ⟨f,g,f',?_,?_,?_,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro u v h; exact Subtype.ext (congrArg Prod.fst h)
  · intro u v h; exact Subtype.ext (congrArg Prod.snd h)
  · intro u v h; exact Subtype.ext (congrArg Prod.fst h)
  · ext z
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      have h1 : z.1 = 0 := (congrArg Prod.fst hv).symm
      have h2 : z.2 = 0 := (congrArg Prod.snd hu).symm
      exact mem_singleton_iff.mpr (Prod.ext h1 h2)
    · rintro hz
      have hz' := mem_singleton_iff.mp hz
      rw [hz']
      exact ⟨⟨o,rfl⟩,⟨o,rfl⟩⟩
  · intro u hu
    change (u.1,(1 - ‖u.1‖ ^ 2) • e) = (u.1,0)
    rw [hu]; simp
  · rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    have hu : u.1 = 0 := (congrArg Prod.fst hv).symm
    have h2 : v.1 = (1 - ‖u.1‖ ^ 2) • e := congrArg Prod.snd hv
    rw [hu, norm_zero] at h2
    norm_num at h2
    have hb := mem_closedBall_zero_iff.mp v.2
    rw [h2, he] at hb
    norm_num at hb
  · refine ⟨o,?_⟩
    change 1 < ‖(1 - ‖(0:Euc2)‖ ^ 2) • e‖
    norm_num [he]


/-! Smooth local crossing model, including the full two-dimensional normal
fibers and not just the boundary core circles. -/

private def swarmShear (a : Euc2 → Euc2) (ha : ContDiff ℝ ∞ a) :
    SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      a (euc4ToEuc2Prod z).1 + (1/4:ℝ) • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (4:ℝ) • ((euc4ToEuc2Prod z).2 - a (euc4ToEuc2Prod z).1))
    left_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul]
      norm_num
    right_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      norm_num
  }
  contDiff_toFun := by
    change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      a (euc4ToEuc2Prod z).1 + (1/4:ℝ) • (euc4ToEuc2Prod z).2))
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk ((ha.comp h1).add ((show ContDiff ℝ ∞ (fun _ : Euc4 => (1/4:ℝ)) from contDiff_const).smul h2)))
  contDiff_invFun := by
    change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (4:ℝ) • ((euc4ToEuc2Prod z).2 - a (euc4ToEuc2Prod z).1)))
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk ((show ContDiff ℝ ∞ (fun _ : Euc4 => (4:ℝ)) from contDiff_const).smul (h2.sub (ha.comp h1))))

private def swarmSwap : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2,(euc4ToEuc2Prod z).1)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2,(euc4ToEuc2Prod z).1)
    left_inv := fun z => by simp
    right_inv := fun z => by simp
  }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk (contDiff_fst.comp contDiff_euc4ToEuc2Prod))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk (contDiff_fst.comp contDiff_euc4ToEuc2Prod))

private def swarmDiffeoBoundary (F : SmoothEucDiffeo 4) :
    FramedDiskBoundary Euc4 ∅ where
  map p := F.toEquiv (handleToEuc4 p.1)
  isEmbedding := by
    let H : Euc4 ≃ₜ Euc4 := {
      toEquiv := F.toEquiv
      continuous_toFun := F.contDiff_toFun.continuous
      continuous_invFun := F.contDiff_invFun.continuous
    }
    exact H.isEmbedding.comp (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

private def swarmDiffeoCap (F G : SmoothEucDiffeo 4)
    (h : ∀ p : attachingRegion, G.toEquiv (handleToEuc4 p.1) = F.toEquiv (handleToEuc4 p.1)) :
    SmoothCap4D (swarmDiffeoBoundary F) where
  disc := {
    framing := ⟨fun p => G.toEquiv (handleToEuc4 p),
      G.contDiff_toFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := h
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, Filter.univ_mem, fun _ _ _ _ he =>
      isEmbedding_handleToEuc4.injective (G.toEquiv.injective he)⟩
    extMap := G.toEquiv
    contMDiff_extMap := G.contDiff_toFun.contMDiff
    extMap_eq := fun _ => rfl
  }
  bij_fderiv p := by simpa [chartAt_self_eq] using G.bijective_fderiv (handleToEuc4 p)
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq⟩
    change F.toEquiv (handleToEuc4 q.1) = G.toEquiv (handleToEuc4 p) at hq
    rw [← h q] at hq
    have hpeq := isEmbedding_handleToEuc4.injective (G.toEquiv.injective hq)
    have hqnorm : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp' : ‖p.1.1‖ < 1 := mem_ball_zero_iff.mp hp
    rw [← hpeq, hqnorm] at hp'
    exact lt_irrefl _ hp'

private def swarmBump (u : Euc2) : Euc2 :=
  Real.smoothTransition (2 - 4 * ‖u‖ ^ 2) • EuclideanSpace.single 0 (2:ℝ)

private theorem swarmBump_smooth : ContDiff ℝ ∞ swarmBump :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))).smul contDiff_const

private theorem swarmBump_boundary {u : Euc2} (h : ‖u‖ = 1) : swarmBump u = 0 := by
  unfold swarmBump
  rw [h, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]

private theorem swarmBump_center {u : Euc2} (h : ‖u‖ ≤ 1/4) :
    swarmBump u = EuclideanSpace.single 0 (2:ℝ) := by
  unfold swarmBump
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u]), one_smul]

/-- Genuine smooth framed two-cap local model: the original two embedded
cores intersect once, the replacement preserves the *entire* framed
attaching region, and the two replacement full normal thickenings are
disjoint. The original neighborhoods have complementary slab bounds,
so the replacement must go outside at least one of those slabs. -/
theorem swarm_smooth_local_enlargement_nonvacuous :
    ∃ (b c : FramedDiskBoundary Euc4 ∅) (A A' : SmoothCap4D b) (B : SmoothCap4D c),
      Injective A.disc.framing ∧ Injective A'.disc.framing ∧ Injective B.disc.framing ∧
      (∀ u : ClosedD2, euc4ToEuc2Prod (A.disc.core u) = (u.1,0)) ∧
      (∀ v : ClosedD2, euc4ToEuc2Prod (B.disc.core v) = (0,v.1)) ∧
      (∀ p : StandardHandle, ‖p.1.1‖ = 1 → A'.disc.framing p = A.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(euc4ToEuc2Prod (A.disc.framing p)).2‖ < 1) ∧
      (∀ p : StandardHandle, ‖(euc4ToEuc2Prod (B.disc.framing p)).1‖ < 1) ∧
      Disjoint (range A'.disc.framing) (range B.disc.framing) := by
  let F := swarmShear (fun _ => 0) contDiff_const
  let G := swarmShear swarmBump swarmBump_smooth
  let J := F.trans swarmSwap
  have hG (p : attachingRegion) : G.toEquiv (handleToEuc4 p.1) = F.toEquiv (handleToEuc4 p.1) := by
    simp only [G,F,swarmShear,handleToEuc4,Equiv.coe_fn_mk,euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmBump_boundary (mem_sphere_zero_iff_norm.mp p.2)]
  let A := swarmDiffeoCap F F (fun _ => rfl)
  let A' := swarmDiffeoCap F G hG
  let B := swarmDiffeoCap J J (fun _ => rfl)
  refine ⟨_,_,A,A',B,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y h; exact isEmbedding_handleToEuc4.injective (F.toEquiv.injective h)
  · intro x y h; exact isEmbedding_handleToEuc4.injective (G.toEquiv.injective h)
  · intro x y h; exact isEmbedding_handleToEuc4.injective (J.toEquiv.injective h)
  · intro u
    change euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,(0:Euc2) + (1/4:ℝ) • 0)) = _
    simp
  · intro v
    change euc4ToEuc2Prod (swarmSwap.toEquiv (euc2ProdToEuc4 (v.1,(0:Euc2) + (1/4:ℝ) • 0))) = _
    simp [swarmSwap]
  · intro p h
    exact hG ⟨p,mem_sphere_zero_iff_norm.mpr h⟩
  · intro p
    change ‖(euc4ToEuc2Prod (F.toEquiv (handleToEuc4 p))).2‖ < 1
    simp only [F,swarmShear,handleToEuc4,Equiv.coe_fn_mk,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,norm_smul]
    norm_num
    linarith [mem_closedBall_zero_iff.mp p.2.2]
  · intro p
    change ‖(euc4ToEuc2Prod (J.toEquiv (handleToEuc4 p))).1‖ < 1
    simp only [J,F,SmoothEucDiffeo.trans,Equiv.trans_apply,swarmShear,swarmSwap,
      handleToEuc4,Equiv.coe_fn_mk,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,norm_smul]
    norm_num
    linarith [mem_closedBall_zero_iff.mp p.2.2]
  · rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have he := congrArg euc4ToEuc2Prod hq
    change euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q)) =
      euc4ToEuc2Prod (G.toEquiv (handleToEuc4 p)) at he
    simp only [J,F,G,SmoothEucDiffeo.trans,Equiv.trans_apply,swarmShear,swarmSwap,handleToEuc4,
      Equiv.coe_fn_mk,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add] at he
    have h1 : (1/4:ℝ) • q.2.1 = p.1.1 := congrArg Prod.fst he
    have h2 : q.1.1 = swarmBump p.1.1 + (1/4:ℝ) • p.2.1 := congrArg Prod.snd he
    have hp : ‖p.1.1‖ ≤ 1/4 := by
      rw [← h1,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    have hn : ‖(EuclideanSpace.single 0 (2:ℝ) : Euc2)‖ = 2 := by simp
    have hb := norm_sub_le q.1.1 ((1/4:ℝ) • p.2.1)
    rw [h2,add_sub_cancel_right,swarmBump_center hp,hn,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at hb
    have hq1 := mem_closedBall_zero_iff.mp q.1.2
    rw [h2,swarmBump_center hp] at hq1
    linarith [hq1,mem_closedBall_zero_iff.mp p.2.2]


/-- An unconditional refutation of the *local* fixed-slab cap problem,
with concrete nonempty original smooth cap inputs which allow disjoint
replacement frames after the slabs are enlarged. -/
theorem swarm_smooth_local_fixed_slabs_refuted :
    ∃ (b c : FramedDiskBoundary Euc4 ∅) (A A' : SmoothCap4D b) (B : SmoothCap4D c),
      Disjoint (range A'.disc.framing) (range B.disc.framing) ∧
      (∀ p : StandardHandle, ‖(euc4ToEuc2Prod (A.disc.framing p)).2‖ < 1) ∧
      (∀ p : StandardHandle, ‖(euc4ToEuc2Prod (B.disc.framing p)).1‖ < 1) ∧
      ¬ ∃ (D : SmoothCap4D b) (E : SmoothCap4D c),
          range D.disc.framing ⊆ range A.disc.framing ∧
          range E.disc.framing ⊆ range B.disc.framing ∧
          Disjoint (range D.disc.core) (range E.disc.core) := by
  obtain ⟨b,c,A,A',B,_,_,_,hA,hB,_,hslabA,hslabB,hSep⟩ :=
    swarm_smooth_local_enlargement_nonvacuous
  refine ⟨b,c,A,A',B,hSep,hslabA,hslabB,?_⟩
  rintro ⟨D,E,hD,hE,hdisj⟩
  let co : C(Euc4, Euc2 × Euc2) := ⟨euc4ToEuc2Prod,contDiff_euc4ToEuc2Prod.continuous⟩
  let f := co.comp D.disc.core
  let g := co.comp E.disc.core
  have hf (u : ClosedD2) (hu : ‖u.1‖ = 1) : f u = (u.1,0) := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change euc4ToEuc2Prod (D.disc.core u) = _
    rw [← hz, D.disc.toFramedImmersedDisc.core_agrees_boundary,
      ← A.disc.toFramedImmersedDisc.core_agrees_boundary z, hz]
    exact hA u
  have hg (u : ClosedD2) (hu : ‖u.1‖ = 1) : g u = (0,u.1) := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change euc4ToEuc2Prod (E.disc.core u) = _
    rw [← hz, E.disc.toFramedImmersedDisc.core_agrees_boundary,
      ← B.disc.toFramedImmersedDisc.core_agrees_boundary z, hz]
    exact hB u
  have hfs (u : ClosedD2) : ‖(f u).2‖ < 1 := by
    obtain ⟨p,hp⟩ := hD (D.disc.range_core_subset (mem_range_self u))
    change ‖(euc4ToEuc2Prod (D.disc.core u)).2‖ < 1
    rw [← hp]
    exact hslabA p
  have hgs (u : ClosedD2) : ‖(g u).1‖ < 1 := by
    obtain ⟨p,hp⟩ := hE (E.disc.range_core_subset (mem_range_self u))
    change ‖(euc4ToEuc2Prod (E.disc.core u)).1‖ < 1
    rw [← hp]
    exact hslabB p
  obtain ⟨u,v,he⟩ := swarm_crossing_disks_intersect f g hf hg hfs hgs
  have hEq : D.disc.core u = E.disc.core v := by
    have he' := congrArg euc2ProdToEuc4 he
    change euc2ProdToEuc4 (euc4ToEuc2Prod (D.disc.core u)) =
      euc2ProdToEuc4 (euc4ToEuc2Prod (E.disc.core v)) at he'
    simpa only [euc2ProdToEuc4_euc4ToEuc2Prod] using he'
  exact Set.disjoint_left.mp hdisj (mem_range_self u) ⟨v,hEq.symm⟩


section ActualHandoff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- A sufficient geometric certificate for the Decision 4 attack.
Both closed working neighborhoods lie in complementary open slabs in
the *same injective coordinate map*, with the specified two exact framed
boundary core circles. This certificate is not asserted to exist yet. -/
structure SwarmCrossingSlabCertificate
    (k l : OG.κ) (i : Height2CapIndex (G_W k)) (j : Height2CapIndex (G_W l)) where
  coordinates : C(M, Euc2 × Euc2)
  inj : Injective coordinates
  slabA : ∀ x ∈ N₀ k, ‖(coordinates x).2‖ < 1
  slabB : ∀ x ∈ N₀ l, ‖(coordinates x).1‖ < 1
  seamA : ∀ z : BoundaryS1,
    coordinates ((height2CapBoundary (G_W k) i).map
      ⟨(boundaryS1ToD2 z, ⟨0,mem_closedBall_self zero_le_one⟩),z.2⟩) = (z.1,0)
  seamB : ∀ z : BoundaryS1,
    coordinates ((height2CapBoundary (G_W l) j).map
      ⟨(boundaryS1ToD2 z, ⟨0,mem_closedBall_self zero_le_one⟩),z.2⟩) = (0,z.1)

/-- No old output can exist on a V3 handoff with this actual crossing
certificate. The contradiction uses only the exact seam, confinement
and global pairwise core separation fields. -/
theorem swarm_old_caps_impossible_of_slabs
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    {k l : OG.κ} (hkl : k ≠ l)
    (i : Height2CapIndex (G_W k)) (j : Height2CapIndex (G_W l))
    (H : SwarmCrossingSlabCertificate (N₀ := N₀) (G_W := G_W) k l i j) :
    ¬ Nonempty (V3BalancedCoreCaps Q) := by
  rintro ⟨B⟩
  let f := H.coordinates.comp (B.cap k i).disc.core
  let g := H.coordinates.comp (B.cap l j).disc.core
  have hf (u : ClosedD2) (hu : ‖u.1‖ = 1) : f u = (u.1,0) := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coordinates ((B.cap k i).disc.core u) = _
    rw [← hz, (B.cap k i).disc.toFramedImmersedDisc.core_agrees_boundary]
    exact H.seamA z
  have hg (u : ClosedD2) (hu : ‖u.1‖ = 1) : g u = (0,u.1) := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coordinates ((B.cap l j).disc.core u) = _
    rw [← hz, (B.cap l j).disc.toFramedImmersedDisc.core_agrees_boundary]
    exact H.seamB z
  have hfa (u : ClosedD2) : ‖(f u).2‖ < 1 :=
    H.slabA _ (B.cap_sub k i ((B.cap k i).disc.range_core_subset ⟨u,rfl⟩))
  have hgb (v : ClosedD2) : ‖(g v).1‖ < 1 :=
    H.slabB _ (B.cap_sub l j ((B.cap l j).disc.range_core_subset ⟨v,rfl⟩))
  obtain ⟨u,v,heq⟩ := swarm_crossing_disks_intersect f g hf hg hfa hgb
  have he : (B.cap k i).disc.core u = (B.cap l j).disc.core v := H.inj heq
  have hp := B.coreBoundary_pair
    (show (⟨k,i⟩ : Σ t, Height2CapIndex (G_W t)) ≠ ⟨l,j⟩
      from fun h => hkl (congrArg Sigma.fst h))
  exact Set.disjoint_left.mp hp (Or.inl ⟨u,rfl⟩) (Or.inl ⟨v,he.symm⟩)

/-- Conditional refutation of the exact old frontier, with all auxiliary
generic-cap and transverse-copy producer obligations derived from existing
theorems rather than postulated. The missing step for an unconditional
refutation is constructing the geometric handoff and slab certificate. -/
theorem swarm_old_sep_refuted_of_slabs
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hNdisj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGsub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGint : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hNouter : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hNother : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hLF : LocallyFinite N₀)
    {k l : OG.κ} (hkl : k ≠ l)
    (i : Height2CapIndex (G_W k)) (j : Height2CapIndex (G_W l))
    (H : SwarmCrossingSlabCertificate (N₀ := N₀) (G_W := G_W) k l i j) :
    ¬ P1BHeight2CoreCapSeparationV3 := by
  intro hSep
  let Cgen t := Classical.choice (Q.exists_preparedTransverseCaps hNdisj hNouter hNother
    hGsub hGint hCross hLF t)
  let Ctf t := Classical.choice (Cgen t).exists_preparedTripleFreeCaps
  obtain ⟨Ncopy,hsub,hforeign,hfactory⟩ :=
    exists_controlled_heightTwoTransverseCopyFactory OG N₀ G_W hNdisj hGsub hGint hBody hCross hLF
  exact swarm_old_caps_impossible_of_slabs Q hkl i j H
    (hSep OG N₀ hNdisj hNsmall G_W hGsub hGint hNouter hNother hBody hCross Q
      hLF Cgen Ctf Ncopy hsub hforeign hfactory)

omit [SecondCountableTopology M] in
/-- A smooth embedded cap has no ordered double points, hence algebraic
self-intersection sum zero in the actual V3 convention. -/
theorem swarm_embedded_cap_balance
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD : Injective D.core) (orient : SmoothOrientation4D M) :
    discSelfInterSignSum orient D = 0 := by
  classical
  have hEmpty : orderedDPSet4D (fun u => D.extMap (euc2ProdToEuc4 (u,0))) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,v⟩ ⟨hu,hv,hne,heq⟩
    let u' : ClosedD2 := ⟨u,hu⟩
    let v' : ClosedD2 := ⟨v,hv⟩
    have he (w : ClosedD2) : D.extMap (euc2ProdToEuc4 (w.1,0)) = D.core w :=
      D.extMap_eq (w,⟨0,mem_closedBall_self zero_le_one⟩)
    have heq' : D.core u' = D.core v' := (he u').symm.trans (heq.trans (he v'))
    exact hne (congrArg Subtype.val (hD heq'))
  unfold discSelfInterSignSum selfInterSignSum4D
  dsimp only
  simp [hEmpty]

/-- Constructor for an actual repaired handoff once a separated embedded
cap family in enlarged neighborhoods has been constructed. All four
double-point obligations follow, so the geometric producer need not prove
sign or balance facts separately. This is a conditional packaging lemma. -/
theorem swarm_v2_of_embedded_caps
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (N_sep : OG.κ → Set M)
    (hSup : ∀ k, N₀ k ⊆ N_sep k)
    (hDisj : ∀ k, Disjoint (N_sep k) OG.obstacleW)
    (hOuter : ∀ k l, Disjoint (N_sep k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hOther : ∀ k l, k ≠ l → Disjoint (N_sep k) (range (OG.outerCollar l).collarMap))
    (hSmall : ∀ k, HasControlDiameter r δ_out (N_sep k))
    (hLF : LocallyFinite N_sep)
    (D : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hSub : ∀ k i, range (D k i).disc.framing ⊆ N_sep k)
    (hInt : ∀ k i, (D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N_sep k))
    (hExt : ∀ k i, (D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ)
    (hBody : ∀ k i l, Disjoint ((D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hForeign : ∀ k i l, k ≠ l → Disjoint (range (D k i).disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual : ∀ k i l, Disjoint (range (D k i).disc.framing) (range (Q.dual l).framing))
    (hPair : Pairwise (fun a b : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (D a.1 a.2).disc.framing) (range (D b.1 b.2).disc.framing)))
    (hEmb : ∀ k i, Injective (D k i).disc.core) :
    Nonempty (V3BalancedCoreCaps_v2 Q N_sep) := by
  refine ⟨{
    N_sep_sup := hSup
    N_sep_disj := hDisj
    N_sep_outer := hOuter
    N_sep_other := hOther
    N_sep_small := hSmall
    N_sep_lf := hLF
    cap := D
    cap_sub := hSub
    cap_open_int := hInt
    cap_open_ext := hExt
    cap_open_body := hBody
    cap_foreign_body := hForeign
    cap_dual := hDual
    coreBoundary_pair := ?_
    cap_sign := fun k i u v hne heq => (hne (hEmb k i heq)).elim
    cap_finite := ?_
    cap_no_triple := fun k i x y _ hne _ _ heq => (hne (hEmb k i heq)).elim
    cap_balance := fun k i => swarm_embedded_cap_balance (D k i).disc (hEmb k i) P.orient
  }⟩
  · have hs (k : OG.κ) (i : Height2CapIndex (G_W k)) :
        range (D k i).disc.core ∪ range (height2CapBoundary (G_W k) i).map ⊆
          range (D k i).disc.framing := by
      apply union_subset (D k i).disc.range_core_subset
      rintro _ ⟨p,rfl⟩
      exact ⟨p.1,(D k i).disc.agrees_boundary p⟩
    intro a b hab
    exact (hPair hab).mono (hs a.1 a.2) (hs b.1 b.2)
  · intro k i
    have he : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (D k i).disc.core p.1 = (D k i).disc.core p.2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hne,heq⟩
      exact hne (hEmb k i heq)
    rw [he]
    exact Set.finite_empty


end ActualHandoff

#print axioms swarm_embedded_cap_balance
#print axioms swarm_v2_of_embedded_caps
#print axioms swarm_old_caps_impossible_of_slabs
#print axioms swarm_old_sep_refuted_of_slabs

#print axioms swarm_smooth_local_fixed_slabs_refuted
#print axioms swarm_smooth_local_enlargement_nonvacuous
#print axioms swarm_local_enlargement_nonvacuous
#print axioms swarm_brouwer_standardHandle
#print axioms swarm_crossing_disks_intersect

end Poincare4DModern.Core
