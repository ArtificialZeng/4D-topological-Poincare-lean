import H2FB3ModelGateR3
import H2FProductVacuityR3
import B2CProductSeedR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition B2S

/-- The exact carrier used for the R3 four-point benchmark admits no
presentation with the rounded input required by both frozen B3 leaves. -/
theorem no_joint_B3_on_R3_product_carrier :
    ¬ ∃ (A : RoundedInput productTriadR2) (S : MorseState A.boundaryData)
      (M : MorsePresentationR2 S), JointB3ModelR3 M := by
  rintro ⟨A,_,_,_⟩
  exact isEmpty_rounded_productInput_for_B3_R3.false A

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}

/-- The same four indices and strict order, on a genuinely sided rounded
piece. Open benchmark for any proposed replacement carrier. -/
def OrderedSidedB3BenchmarkSupply (Z : RelTriad U) : Prop :=
  ∃ (A : RoundedInput Z) (S : MorseState A.boundaryData)
    (M : MorsePresentationR2 S) (p r s q : Crit S),
    Crit S = {p.val,r.val,s.val,q.val} ∧
    Index S p = 2 ∧ Index S r = 2 ∧ Index S s = 3 ∧ Index S q = 3 ∧
    S.f p < S.f r ∧ S.f r < S.f s ∧ S.f s < S.f q ∧
    B3aTargetR3 M ∧ B3bTargetR3 M

theorem joint_B3_of_ordered_sided_benchmark (h : OrderedSidedB3BenchmarkSupply Z) :
    ∃ (A : RoundedInput Z) (S : MorseState A.boundaryData)
      (M : MorsePresentationR2 S), JointB3ModelR3 M := by
  obtain ⟨A,S,M,p,r,s,q,_,hp,_,_,hq,hpr,hrs,hsq,ha,hb⟩ := h
  exact ⟨A,S,M,⟨p,r,q,hp,hq,hpr,hrs.trans hsq⟩,ha,hb⟩

/-- Distinct values are necessary before supplying the native cuts.
This uses the literal unique-critical-point clause of every cut. -/
theorem native_cut_family_injective_height {D : BoundaryData Z} {S : MorseState D}
    (cut : ∀ p : Crit S, NativeCutR2 S p) : InjOn S.f (Crit S) := by
  intro x hx y hy hxy
  let p : Crit S := ⟨x,hx⟩
  let J := cut p
  have hcut : S.f y ∈ Icc J.below J.above := by
    rw [← hxy]
    exact ⟨J.levels.2.1.le,J.levels.2.2.1.le⟩
  exact (J.onlyCritical y hy hcut).symm

end Poincare4D.H2F
