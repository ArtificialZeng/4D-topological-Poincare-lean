import CompactImmersionSeparation
import WhitneyFinitePatchPosition

/-! The actual self-transverse immersion is consumed to construct a finite
exceptional source set. No finite exceptional set, injectivity off that set,
properness, or already finite self-intersection hypothesis is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneySelfPositionBridge
open Set Filter Metric Topology
open CoreReembedding.WhitneyGeneralPosition
open scoped ContDiff

def selfPairs (δ : ℂ → Ambient) (S : Set ℂ) : Set Ambient :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ δ p.1 = δ p.2}

theorem isCompact_selfPairs (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S : Set ℂ} (hS : IsCompact S) (hconvex : Convex ℝ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z)) :
    IsCompact (selfPairs δ S) := by
  obtain ⟨ε,hε,r,hr,hstable⟩ :=
    exists_compact_convex_self_separation δ hδ hS hconvex himm
  have hclose : ∀ z ∈ S, ‖fderiv ℝ δ z - fderiv ℝ δ z‖ < ε := by
    intro z _
    simpa only [sub_self,norm_zero] using hε
  exact isCompact_self_coincidences hS hδ.continuous hr (hstable δ hδ hclose).2

/-- The derivative hypothesis is the literal transverse ordered coincidence
condition at every distinct source pair, not a supplied finiteness answer. -/
theorem finite_selfPairs (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S : Set ℂ} (hS : IsCompact S) (hconvex : Convex ℝ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (htransverse : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p)) :
    (selfPairs δ S).Finite := by
  have hD : ContDiff ℝ ∞ (difference δ δ) :=
    (hδ.comp contDiff_fst).sub (hδ.comp contDiff_snd)
  have hfin := CoreReembedding.WhitneyFinitePatchPosition.finite_regular_fiber_on
    (difference δ δ) (hD.of_le (by simp)) (isCompact_selfPairs δ hδ hS hconvex himm)
    (0 : Ambient) (fun p hp _ => htransverse p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  apply hfin.subset
  intro p hp
  exact ⟨hp,sub_eq_zero.mpr hp.2.2.2⟩

/-- Both ends of every ordered self-coincidence are included, since the
ordered-pair set itself is symmetric. The first projection suffices. -/
def exceptionalSet (δ : ℂ → Ambient) (S : Set ℂ) : Set ℂ :=
  Prod.fst '' selfPairs δ S

theorem exceptionalSet_subset (δ : ℂ → Ambient) (S : Set ℂ) :
    exceptionalSet δ S ⊆ S := by
  rintro z ⟨p,hp,rfl⟩
  exact hp.1

theorem finite_exceptionalSet (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S : Set ℂ} (hS : IsCompact S) (hconvex : Convex ℝ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (htransverse : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p)) :
    (exceptionalSet δ S).Finite :=
  (finite_selfPairs δ hδ hS hconvex himm htransverse).image Prod.fst

theorem unique_off_exceptionalSet (δ : ℂ → Ambient) (S : Set ℂ)
    {z : ℂ} (hz : z ∈ S \ exceptionalSet δ S)
    {w : ℂ} (hw : w ∈ S) (he : δ w = δ z) : w = z := by
  by_contra hne
  apply hz.2
  exact ⟨(z,w),⟨hz.1,hw,Ne.symm hne,he.symm⟩,rfl⟩

/-- Direct input for the finite exceptional-set / unique protected endpoint
consumer: the entire finite set and the uniqueness assertion are derived. -/
theorem exists_finite_exceptionalSet (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {S : Set ℂ} (hS : IsCompact S) (hconvex : Convex ℝ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    (htransverse : ∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
      δ p.1 = δ p.2 → Function.Bijective (fderiv ℝ (difference δ δ) p)) :
    ∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
      ∀ z ∈ S \ E, ∀ w ∈ S, δ w = δ z → w = z := by
  refine ⟨exceptionalSet δ S,finite_exceptionalSet δ hδ hS hconvex himm htransverse,
    exceptionalSet_subset δ S,?_⟩
  intro z hz w hw he
  exact unique_off_exceptionalSet δ S hz hw he

end Poincare4D.WhitneySelfPositionBridge
