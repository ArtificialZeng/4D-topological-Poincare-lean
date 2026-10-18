import RelativeWhitneyFilling

/-! Genuine local perturbations for the self-intersection problem of a Whitney
filling. Both sheets are evaluations of the same map. Previously achieved
transversality is preserved on a compact pair set while a new separated pair
region is made transverse. This supplies the finite self-position induction;
it does not assume that the final self-intersections are already generic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.WhitneySelfPosition
open Set Filter Metric Topology
open WhitneyGeneralPosition RelativeWhitneyFilling
open scoped ContDiff

def SelfTransverseOn (δ : ℂ → Ambient) (T : Set Ambient) : Prop :=
  ∀ p ∈ T, δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p)

theorem self_transverse_swap (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ) (p : Ambient)
    (h : Function.Bijective (fderiv ℝ (difference δ δ) (p.2,p.1))) :
    Function.Bijective (fderiv ℝ (difference δ δ) p) := by
  let e : Ambient ≃L[ℝ] Ambient := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hD : ContDiff ℝ ∞ (difference δ δ) := (hδ.comp contDiff_fst).sub (hδ.comp contDiff_snd)
  have heq : difference δ δ ∘ e = -(difference δ δ) := by
    funext q
    change δ q.2 - δ q.1 = -(δ q.1 - δ q.2)
    abel
  have hd := ((hD.differentiable (by simp) (e p)).hasFDerivAt.comp p e.hasFDerivAt).fderiv
  rw [heq,fderiv_neg] at hd
  have hi : Function.Injective (fderiv ℝ (difference δ δ) p) := by
    intro x y hxy
    apply (h.1.comp e.injective)
    change (fderiv ℝ (difference δ δ) (e p)).comp e.toContinuousLinearMap x =
      (fderiv ℝ (difference δ δ) (e p)).comp e.toContinuousLinearMap y
    rw [←hd]
    exact congrArg Neg.neg hxy
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def goodPairs (δ : ℂ → Ambient) : Set Ambient :=
  {p | difference δ δ p ≠ 0} ∪ {p | Function.Injective (fderiv ℝ (difference δ δ) p)}

theorem isOpen_goodPairs (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ) : IsOpen (goodPairs δ) := by
  have hD : ContDiff ℝ ∞ (difference δ δ) := (hδ.comp contDiff_fst).sub (hδ.comp contDiff_snd)
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (difference δ δ)) := hD.fderiv_right (by simp)
  exact (isClosed_singleton.preimage hD.continuous).isOpen_compl.union
    (ContinuousLinearMap.isOpen_injective.preimage hDD.continuous)

theorem selfTransverseOn_of_subset_goodPairs (δ : ℂ → Ambient) {T : Set Ambient}
    (hT : T ⊆ goodPairs δ) : SelfTransverseOn δ T := by
  intro p hp he
  have hi : Function.Injective (fderiv ℝ (difference δ δ) p) :=
    (hT hp).resolve_left (fun hn => hn (sub_eq_zero.mpr he))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem difference_perturb (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (v : Ambient) :
    difference (perturb δ ρ v) (perturb δ ρ v) =
      fun p => difference δ δ p - (ρ p.1 - ρ p.2) • v := by
  funext p
  dsimp only [difference,perturb]
  rw [sub_smul]
  abel

theorem exists_small_preserving_self_transversality
    (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ)
    {T : Set Ambient} (hT : IsCompact T) (htrans : SelfTransverseOn δ T) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Ambient, ‖v‖ < η →
      SelfTransverseOn (perturb δ ρ v) T := by
  let R : Ambient → ℝ := fun p => ρ p.1 - ρ p.2
  have hR : ContDiff ℝ ∞ R := (hρ.comp contDiff_fst).sub (hρ.comp contDiff_snd)
  have hD : ContDiff ℝ ∞ (difference δ δ) := (hδ.comp contDiff_fst).sub (hδ.comp contDiff_snd)
  let D : Ambient × Ambient → Ambient := fun p => difference δ δ p.2 - R p.2 • p.1
  let A : Ambient × Ambient → Ambient →L[ℝ] Ambient := fun p =>
    fderiv ℝ (difference δ δ) p.2 - (fderiv ℝ R p.2).smulRight p.1
  have hDc : Continuous D := (hD.continuous.comp continuous_snd).sub
    ((hR.continuous.comp continuous_snd).smul continuous_fst)
  have hAc : Continuous A := by
    have hDD : ContDiff ℝ ∞ (fderiv ℝ (difference δ δ)) := hD.fderiv_right (by simp)
    have hDR : ContDiff ℝ ∞ (fderiv ℝ R) := hR.fderiv_right (by simp)
    exact (hDD.continuous.comp continuous_snd).sub
      (((ContinuousLinearMap.smulRightL ℝ Ambient Ambient).continuous.comp
        (hDR.continuous.comp continuous_snd)).clm_apply continuous_fst)
  have hderiv (v : Ambient) (p : Ambient) :
      fderiv ℝ (difference (perturb δ ρ v) (perturb δ ρ v)) p = A (v,p) := by
    rw [difference_perturb]
    exact ((hD.differentiable (by simp) p).hasFDerivAt.sub
      ((hR.differentiable (by simp) p).hasFDerivAt.smul_const v)).fderiv
  let O : Set (Ambient × Ambient) := {p | D p ≠ 0} ∪ {p | Function.Injective (A p)}
  have hO : IsOpen O :=
    (isClosed_singleton.preimage hDc).isOpen_compl.union
      (ContinuousLinearMap.isOpen_injective.preimage hAc)
  have hQ : IsCompact ({(0 : Ambient)} ×ˢ T) := isCompact_singleton.prod hT
  have hQO : {(0 : Ambient)} ×ˢ T ⊆ O := by
    rintro ⟨v,p⟩ ⟨hv,hp⟩
    have hv0 : v = 0 := hv
    subst v
    by_cases he : δ p.1 = δ p.2
    · right
      simpa [A] using (htrans p hp he).1
    · left
      simpa [D,difference] using sub_ne_zero.mpr he
  obtain ⟨η,hη,hsub⟩ := hQ.exists_cthickening_subset_open hO hQO
  refine ⟨η,hη,?_⟩
  intro v hv p hp he
  have hin : (v,p) ∈ O := hsub
    (mem_cthickening_of_dist_le (v,p) (0,p) η ({(0 : Ambient)} ×ˢ T) ⟨rfl,hp⟩
      (by simpa [Prod.dist_eq,dist_zero_right] using hv.le))
  have hzero : D (v,p) = 0 := by
    change difference δ δ p - (ρ p.1 - ρ p.2) • v = 0
    exact (congrFun (difference_perturb δ ρ v) p).symm.trans (sub_eq_zero.mpr he)
  have hi : Function.Injective (A (v,p)) := hin.resolve_left (fun hn => hn hzero)
  rw [hderiv]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- Both evaluations are of the same perturbed disk. A cutoff distinguishes
the two source neighborhoods, so the actual self-coincidence map becomes a
translation of the old one on the new region. -/
theorem exists_self_perturbation_on_pair_region
    (δ : ℂ → Ambient) (ρ : ℂ → ℝ) (hδ : ContDiff ℝ ∞ δ) (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : HasCompactSupport ρ) (hbound : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1)
    {S : Set ℂ} (hsuppS : tsupport ρ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {T U : Set Ambient} (hT : IsCompact T) (htrans : SelfTransverseOn δ T)
    (hU : IsOpen U) (hleft : ∀ p ∈ U, ρ p.1 = 1) (hright : ∀ p ∈ U, ρ p.2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      (∀ z ∉ tsupport ρ, g =ᶠ[𝓝 z] δ) ∧
      SelfTransverseOn g T ∧ SelfTransverseOn g U := by
  have hDρ : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  obtain ⟨R,hR,hRbound⟩ :=
    ((hsupp.fderiv ℝ).isCompact_range hDρ.continuous).isBounded.exists_pos_norm_le
  have hsize : 0 < min ε (ε/(R+1)) := lt_min hε (div_pos hε (by positivity))
  obtain ⟨η,hη,hstable⟩ := exists_small_preserving_self_transversality δ ρ hδ hρ hT htrans
  obtain ⟨κ,hκ,himmstable⟩ := exists_small_immersion_perturbations δ ρ hδ hρ hsupp hsuppS himm
  have hD : ContDiff ℝ ∞ (difference δ δ) := (hδ.comp contDiff_fst).sub (hδ.comp contDiff_snd)
  obtain ⟨v,hvreg,hvball⟩ := (dense_regular_values (hD.differentiable (by simp))).exists_mem_open
    isOpen_ball (nonempty_ball.mpr (lt_min hsize (lt_min hη hκ)) :
      (ball (0 : Ambient) (min (min ε (ε/(R+1))) (min η κ))).Nonempty)
  have hv : ‖v‖ < min (min ε (ε/(R+1))) (min η κ) := mem_ball_zero_iff.mp hvball
  have hvε : ‖v‖ < ε := hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hvD : ‖v‖ < ε/(R+1) := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvη : ‖v‖ < η := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvκ : ‖v‖ < κ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨perturb δ ρ v,hδ.sub (hρ.smul contDiff_const),himmstable v hvκ,?_,?_,?_,hstable v hvη,?_⟩
  · intro z
    change ‖(δ z - ρ z • v) - δ z‖ < ε
    rw [sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hbound z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound z).2).trans_lt hvε
  · intro z
    have hd : fderiv ℝ (perturb δ ρ v) z =
        fderiv ℝ δ z - (fderiv ℝ ρ z).smulRight v :=
      ((hδ.differentiable (by simp) z).hasFDerivAt.sub
        ((hρ.differentiable (by simp) z).hasFDerivAt.smul_const v)).fderiv
    rw [hd,sub_sub_cancel_left,norm_neg,ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖fderiv ℝ ρ z‖ * ‖v‖ ≤ R * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hRbound _ (mem_range_self z)) (norm_nonneg _)
      _ < R * (ε/(R+1)) := mul_lt_mul_of_pos_left hvD hR
      _ < ε := by field_simp; nlinarith
  · intro z hz
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with y hy
    simp only [perturb,image_eq_zero_of_notMem_tsupport hy,zero_smul,sub_zero]
  · intro p hp he
    have hevent : difference (perturb δ ρ v) (perturb δ ρ v) =ᶠ[𝓝 p]
        (fun q => difference δ δ q - v) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simp only [difference,perturb,hleft q hq,hright q hq,one_smul,zero_smul,sub_zero]
      abel
    have hvalue : difference δ δ p = v := by
      have hz : difference (perturb δ ρ v) (perturb δ ρ v) p = 0 := sub_eq_zero.mpr he
      rw [hevent.self_of_nhds] at hz
      exact sub_eq_zero.mp hz
    rw [hevent.fderiv_eq,((hD.differentiable (by simp) p).hasFDerivAt.sub_const v).fderiv]
    exact hvreg p hvalue

/-- Finite induction preserves all earlier pair regions and adds arbitrarily
small errors in both values and first derivatives. Each region uses a real
source cutoff separating its two evaluations. -/
theorem exists_self_position_on_finite_regions {ι : Type*} (s : Finset ι)
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S W : Set ℂ} (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {B : Set Ambient} (hB : IsCompact B) (hbase : SelfTransverseOn δ B)
    (ρ : ι → ℂ → ℝ) (A U : ι → Set Ambient)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hsupp : ∀ i, HasCompactSupport (ρ i))
    (hsuppW : ∀ i, tsupport (ρ i) ⊆ W) (hbound : ∀ i z, 0 ≤ ρ i z ∧ ρ i z ≤ 1)
    (hA : ∀ i, IsCompact (A i)) (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i)
    (hleft : ∀ i p, p ∈ U i → ρ i p.1 = 1)
    (hright : ∀ i p, p ∈ U i → ρ i p.2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      SelfTransverseOn g B ∧
      (∀ i ∈ s, SelfTransverseOn g (A i)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨δ,hδ,himm,?_,?_,hbase,by simp,∅,isCompact_empty,empty_subset _,?_⟩
    · intro z; simpa using hε
    · intro z; simpa using hε
    · intro z _; exact Filter.EventuallyEq.rfl
  | @insert i s hi ih =>
    obtain ⟨f,hf,hfimm,hfsmall,hfD,hfbase,hftrans,C₀,hC₀,hC₀W,hffixed⟩ := ih (half_pos hε)
    have hT : IsCompact (B ∪ ⋃ j ∈ s, A j) :=
      hB.union (s.finite_toSet.isCompact_biUnion (fun j _ => hA j))
    have htrans : SelfTransverseOn f (B ∪ ⋃ j ∈ s, A j) := by
      intro p hp he
      rcases hp with hp | hp
      · exact hfbase p hp he
      · obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
        exact hftrans j hj p hp he
    obtain ⟨g,hg,hgimm,hgsmall,hgD,hgfixed,hgold,hgnew⟩ :=
      exists_self_perturbation_on_pair_region f (ρ i) hf (hρ i) (hsupp i) (hbound i)
        ((hsuppW i).trans hWS) hfimm hT htrans (hU i) (hleft i) (hright i) (half_pos hε)
    refine ⟨g,hg,hgimm,?_,?_,fun p hp he => hgold p (Or.inl hp) he,?_,
      C₀ ∪ tsupport (ρ i),hC₀.union (hsupp i),
      union_subset hC₀W (hsuppW i),?_⟩
    · intro z
      have h := (norm_sub_le_norm_sub_add_norm_sub (g z) (f z) (δ z)).trans_lt
        (add_lt_add (hgsmall z) (hfsmall z))
      simpa using h
    · intro z
      have h := (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ g z) (fderiv ℝ f z)
        (fderiv ℝ δ z)).trans_lt (add_lt_add (hgD z) (hfD z))
      simpa using h
    · intro j hj p hp he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hgnew p (hAU j hp) he
      · exact hgold p (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hp⟩)) he
    · intro z hz
      exact (hgfixed z (fun h => hz (Or.inr h))).trans
        (hffixed z (fun h => hz (Or.inl h)))

/-- The separating cutoff is constructed for any genuine distinct source
pair whose first point lies in the allowed modification region. -/
theorem exists_separating_pair_cutoff {W : Set ℂ} (hW : IsOpen W)
    (p : Ambient) (hp : p.1 ∈ W) (hne : p.1 ≠ p.2) :
    ∃ ρ : ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∧
      (∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1) ∧
      ∃ U : Set Ambient, IsOpen U ∧ p ∈ U ∧
        (∀ q ∈ U, ρ q.1 = 1) ∧ ∀ q ∈ U, ρ q.2 = 0 := by
  have hpW : {p.1} ⊆ W \ {p.2} := by
    intro z hz
    have he : z = p.1 := hz
    subst z
    exact ⟨hp,hne⟩
  obtain ⟨ρ,hρ,hsupp,hsuppW,hbound,hplateau⟩ :=
    exists_interior_cutoff isCompact_singleton (hW.inter isClosed_singleton.isOpen_compl) hpW
  let V : Set ℂ := interior {z | ρ z = 1}
  have hpV : p.1 ∈ V := mem_interior_iff_mem_nhds.mpr (hplateau p.1 rfl)
  have hpR : p.2 ∉ tsupport ρ := fun h => (hsuppW h).2 rfl
  refine ⟨ρ,hρ,hsupp,hsuppW.trans sdiff_subset,hbound,
    V ×ˢ (tsupport ρ)ᶜ,isOpen_interior.prod (isClosed_tsupport ρ).isOpen_compl,
    ⟨hpV,hpR⟩,?_,?_⟩
  · intro q hq
    exact interior_subset (s := {z | ρ z = 1}) hq.1
  · intro q hq
    exact image_eq_zero_of_notMem_tsupport hq.2

/-- Actual compact pair-space self-transversality, with all source cutoffs
and the finite cover constructed from distinctness and the allowed region.
The initial map need only be immersed, not already self-transverse. -/
theorem exists_self_position_on_compact_pairs
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {T : Set Ambient} (hT : IsCompact T)
    (hfirst : ∀ p ∈ T, p.1 ∈ W) (hne : ∀ p ∈ T, p.1 ≠ p.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      SelfTransverseOn g T ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  choose ρ hρ hsupp hsuppW hbound U hU hpU hleft hright using
    fun p : T => exists_separating_pair_cutoff hW p (hfirst p p.property) (hne p p.property)
  choose r hr hball using fun p : T => Metric.isOpen_iff.mp (hU p) p (hpU p)
  let A : T → Set Ambient := fun p => T ∩ closedBall (p : Ambient) (r p/2)
  have hA (p : T) : IsCompact (A p) := hT.inter_right isClosed_closedBall
  have hAU (p : T) : A p ⊆ U p := by
    intro q hq
    exact hball p ((mem_closedBall.mp hq.2).trans_lt (half_lt_self (hr p)))
  have hcover : T ⊆ ⋃ p : T, ball (p : Ambient) (r p/2) := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (half_pos (hr ⟨q,hq⟩))⟩
  obtain ⟨s,hscover⟩ := hT.elim_finite_subcover
    (fun p : T => ball (p : Ambient) (r p/2)) (fun _ => isOpen_ball) hcover
  obtain ⟨g,hg,hgimm,hgsmall,hgD,_,hgtrans,C,hC,hCW,hgfixed⟩ :=
    exists_self_position_on_finite_regions s δ hδ hWS himm isCompact_empty
      (by intro p hp; exact False.elim hp) ρ A U hρ hsupp hsuppW hbound
      hA hU hAU hleft hright hε
  refine ⟨g,hg,hgimm,hgsmall,hgD,?_,C,hC,hCW,hgfixed⟩
  intro p hp he
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hscover hp)
  exact hgtrans i hi p ⟨hp,ball_subset_closedBall hpi⟩ he

/-- Relative self-position on an arbitrary compact set of distinct pairs.
Only pairs with both points protected must initially be in general position.
All other pair regions, cutoffs, and their finite induction are constructed.
The first derivative control is retained for the near-diagonal separation
consumer; the conclusion does not by itself assert finite self-pairs. -/
theorem exists_relative_self_position_on_compact_pairs
    (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {T : Set Ambient} (hT : IsCompact T) (hne : ∀ p ∈ T, p.1 ≠ p.2)
    (hprotected : ∀ p ∈ T, p.1 ∉ W → p.2 ∉ W → δ p.1 = δ p.2 →
      Function.Bijective (fderiv ℝ (difference δ δ) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient, ContDiff ℝ ∞ g ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ g z - fderiv ℝ δ z‖ < ε) ∧
      SelfTransverseOn g T ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ W ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ := by
  classical
  let TA : Set Ambient := T ∪ Prod.swap '' T
  have hTA : IsCompact TA := hT.union (hT.image continuous_swap)
  let J := {p : Ambient // (p ∈ T ∨ (p.2,p.1) ∈ T) ∧ p.1 ∈ W ∧ p.1 ≠ p.2}
  choose ρ hρ hsupp hsuppW hbound U hU hpU hleft hright using
    fun p : J => exists_separating_pair_cutoff hW p p.property.2.1 p.property.2.2
  choose r hr hball using fun p : J => Metric.isOpen_iff.mp (hU p) p (hpU p)
  let A : J → Set Ambient := fun p => TA ∩ closedBall (p : Ambient) (r p/2)
  let V : J → Set Ambient := fun p =>
    ball (p : Ambient) (r p/2) ∪ Prod.swap ⁻¹' ball (p : Ambient) (r p/2)
  have hA (p : J) : IsCompact (A p) := hTA.inter_right isClosed_closedBall
  have hAU (p : J) : A p ⊆ U p := by
    intro q hq
    exact hball p ((mem_closedBall.mp hq.2).trans_lt (half_lt_self (hr p)))
  have hV (p : J) : IsOpen (V p) := isOpen_ball.union (isOpen_ball.preimage continuous_swap)
  have hbad : IsCompact (T \ goodPairs δ) := hT.diff (isOpen_goodPairs δ hδ)
  have hcover : T \ goodPairs δ ⊆ ⋃ p : J, V p := by
    rintro q ⟨hq,hbadq⟩
    have hw : q.1 ∈ W ∨ q.2 ∈ W := by
      by_cases h₁ : q.1 ∈ W
      · exact Or.inl h₁
      by_cases h₂ : q.2 ∈ W
      · exact Or.inr h₂
      exfalso
      apply hbadq
      by_cases he : δ q.1 = δ q.2
      · exact Or.inr (hprotected q hq h₁ h₂ he).1
      · exact Or.inl (sub_ne_zero.mpr he)
    rcases hw with hqW | hqW
    · let i : J := ⟨q,Or.inl hq,hqW,hne q hq⟩
      exact mem_iUnion.mpr ⟨i,Or.inl (mem_ball_self (half_pos (hr i)))⟩
    · let i : J := ⟨(q.2,q.1),Or.inr hq,hqW,(hne q hq).symm⟩
      exact mem_iUnion.mpr ⟨i,Or.inr (mem_ball_self (half_pos (hr i)))⟩
  obtain ⟨s,hscover⟩ := hbad.elim_finite_subcover V hV hcover
  let B : Set Ambient := T \ ⋃ i ∈ s, V i
  have hB : IsCompact B := hT.diff (isOpen_biUnion fun i _ => hV i)
  have hBgood : B ⊆ goodPairs δ := by
    intro p hp
    by_contra hn
    exact hp.2 (hscover ⟨hp.1,hn⟩)
  obtain ⟨g,hg,hgimm,hgsmall,hgD,hgB,hgtrans,C,hC,hCW,hgfixed⟩ :=
    exists_self_position_on_finite_regions s δ hδ hWS himm hB
      (selfTransverseOn_of_subset_goodPairs δ hBgood)
      ρ A U hρ hsupp hsuppW hbound hA hU hAU hleft hright hε
  refine ⟨g,hg,hgimm,hgsmall,hgD,?_,C,hC,hCW,hgfixed⟩
  intro p hp he
  by_cases hpV : p ∈ ⋃ i ∈ s, V i
  · obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp hpV
    rcases hpi with hpi | hpi
    · exact hgtrans i hi p ⟨Or.inl hp,ball_subset_closedBall hpi⟩ he
    · apply self_transverse_swap g hg p
      exact hgtrans i hi (p.2,p.1)
        ⟨Or.inr ⟨p,hp,rfl⟩,ball_subset_closedBall hpi⟩ he.symm
  · exact hgB p ⟨hp,hpV⟩ he

end Poincare4D.CoreReembedding.WhitneySelfPosition
