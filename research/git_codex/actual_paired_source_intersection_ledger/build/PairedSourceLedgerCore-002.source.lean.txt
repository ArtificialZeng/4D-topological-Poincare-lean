import PairedSourceLedgerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.ActualPairedSourceIntersectionLedger
open CoreReembedding.FiniteWhitneyCancellation CoreReembedding.SingularWhitneyMove
open CoreReembedding.GeometricDualMeridian
open ActualFiniteProtectedSourceNeighborhoods WhitneyBoundaryConsumer

/-- The public rectangle homeomorphism places the entire closed real axis in
any positive-width reference patch, including the two endpoints. -/
theorem closed_axis_in_actual_patch {X M : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace M] {S : Set M} {f : C(X,M)}
    (d : BoundaryData S f) (b : OpenPartialHomeomorph X ℂ)
    (hpatch : ∀ y : Patch d.η, d.patch y = b.symm (⟨y.val 0,y.val 2⟩:ℂ)) :
    sourceArc b ⊆ range d.patch := by
  rintro x ⟨z,⟨t,ht,rfl⟩,rfl⟩
  have ht2 : t^2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith [ht.1] : 0 ≤ t+1)
      (by linarith [ht.2] : 0 ≤ 1-t)]
  have hrect : (t:ℂ) ∈ patchRectangle d.η := by
    change t^2 < (1+d.η)^2 ∧ |(0:ℝ)| < d.η
    exact ⟨by nlinarith [d.positive,sq_nonneg d.η],by simpa using d.positive⟩
  let z : patchRectangle d.η := ⟨(t:ℂ),hrect⟩
  let y : Patch d.η := (patchHomeomorph d.η d.positive).symm z
  have hcoord : patchCoordinates y = (t:ℂ) :=
    congrArg Subtype.val ((patchHomeomorph d.η d.positive).apply_symm_apply z)
  refine ⟨y,?_⟩
  rw [hpatch]
  change b.symm (patchCoordinates y) = b.symm (t:ℂ)
  rw [hcoord]

/-- Derive the full source remainder from the raw complete endpoint ledger,
then use the existing finite weak operation and preserve the SAME normal data. -/
theorem pairedSourceIntersectionLedgerTarget_holds : pairedSourceIntersectionLedgerTarget := by
  intro ι X M _ _ _ _ S f e _he p _hp henum γ hzero hone b hclock d hpatch hdisj A hpA hprotected
  have harc (i : ι) : sourceArc (b i) ⊆ range (d i).patch :=
    closed_axis_in_actual_patch (d i) (b i) (hpatch i)
  have hends (i : ι) :
      e (Sum.inl i) ∈ range (d i).patch ∧ e (Sum.inr i) ∈ range (d i).patch := by
    have hleft : (b i).symm (-1:ℂ) = e (Sum.inl i) := by
      have h := (hclock i (-1) (by norm_num)).2
      norm_num at h
      exact h.trans (hzero i)
    have hright : (b i).symm (1:ℂ) = e (Sum.inr i) := by
      have h := (hclock i 1 (by norm_num)).2
      norm_num at h
      exact h.trans (hone i)
    constructor
    · rw [←hleft]
      exact harc i ⟨(-1:ℂ),⟨(-1:ℝ),by norm_num,by simp⟩,rfl⟩
    · rw [←hright]
      exact harc i ⟨(1:ℂ),⟨(1:ℝ),by norm_num,by simp⟩,rfl⟩
  have hlast (x : X) : ((∀ i, x ∉ range (d i).patch) ∧ f x ∈ S) ↔ x = p := by
    constructor
    · rintro ⟨hx,hfx⟩
      have hxenum : x ∈ insert p (range e) := henum ▸ hfx
      rcases hxenum with hxp | ⟨z,rfl⟩
      · exact hxp
      · rcases z with i | i
        · exact (hx i (hends i).1).elim
        · exact (hx i (hends i).2).elim
    · intro hxp
      subst x
      refine ⟨hprotected p hpA,?_⟩
      change p ∈ f ⁻¹' S
      rw [henum]
      exact mem_insert _ _
  obtain ⟨g,⟨H⟩,hg,hgfix⟩ := exists_single_intersection S f d hdisj p hlast A hprotected
  let G : C(ℝ × X,M) :=
    ⟨fun q => H (projIcc 0 1 zero_le_one q.1,q.2),
      H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  have hGzero (t : ℝ) (x : X) (ht : t ≤ 0) : G (t,x) = f x := by
    change H (projIcc 0 1 zero_le_one t,x) = f x
    rw [projIcc_eq_zero.mpr ht]
    exact H.apply_zero x
  have hGone (t : ℝ) (x : X) (ht : 1 ≤ t) : G (t,x) = g x := by
    change H (projIcc 0 1 zero_le_one t,x) = g x
    rw [projIcc_eq_one.mpr ht]
    exact H.apply_one x
  have hGfix (t : ℝ) (x : X) (hx : x ∈ A) : G (t,x) = f x :=
    H.eq_fst _ hx
  refine ⟨harc,hends,hlast,g,H,G,(fun _ _ => rfl),hGzero,hGone,hGfix,hg,?_,?_⟩
  · intro x
    rw [hGone 1 x le_rfl]
    exact hg x
  · intro a ha σ _hσ _hcenter hσA c hnormal
    constructor
    · intro t w
      exact (hGfix t (σ w) (hσA (mem_range_self w))).trans (hnormal w)
    · intro w
      exact (hgfix (σ w) (hσA (mem_range_self w))).trans (hnormal w)

end Poincare4D.ActualPairedSourceIntersectionLedger

#print axioms Poincare4D.ActualPairedSourceIntersectionLedger.closed_axis_in_actual_patch
#print axioms Poincare4D.ActualPairedSourceIntersectionLedger.pairedSourceIntersectionLedgerTarget_holds
