import SmoothSheetsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u v w z
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type w} [TopologicalSpace V] [ChartedSpace H V]

/-- The real extensions themselves, tied to the original sheet and endpoints. -/
structure SmoothSheetNetwork (Idx : Type z) (f : C(SphereTwo,V)) (e : Idx ⊕ Idx → V) where
  extension : Idx → ℝ → V
  smooth : ∀ i, ContMDiff 𝓘(ℝ,ℝ) J ∞ (extension i)
  regular : ∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) J (extension i) t)
  injective : ∀ i, Injective (extension i)
  zero : ∀ i, extension i 0=e (Sum.inl i)
  one : ∀ i, extension i 1=e (Sum.inr i)
  in_sheet : ∀ i t, extension i t∈range f
  disjoint : Pairwise (fun i j => Disjoint (range (extension i)) (range (extension j)))

namespace SmoothSheetNetwork
variable {Idx : Type z} {f : C(SphereTwo,V)} {e : Idx ⊕ Idx → V}
def arc (N : SmoothSheetNetwork (J := J) Idx f e) (i : Idx) : C(unitInterval,V) :=
  ⟨fun t => N.extension i (t:ℝ),(N.smooth i).continuous.comp continuous_subtype_val⟩

theorem arc_injective (N : SmoothSheetNetwork (J := J) Idx f e) (i : Idx) :
    Injective (N.arc i) := (N.injective i).comp Subtype.val_injective
theorem arc_zero (N : SmoothSheetNetwork (J := J) Idx f e) (i : Idx) :
    N.arc i 0=e (Sum.inl i) := N.zero i
theorem arc_one (N : SmoothSheetNetwork (J := J) Idx f e) (i : Idx) :
    N.arc i 1=e (Sum.inr i) := N.one i
theorem arc_in_sheet (N : SmoothSheetNetwork (J := J) Idx f e) (i : Idx) (t : unitInterval) :
    N.arc i t∈range f := N.in_sheet i t
theorem arc_disjoint (N : SmoothSheetNetwork (J := J) Idx f e) :
    Pairwise (fun i j => Disjoint (range (N.arc i)) (range (N.arc j))) := by
  intro i j hij
  apply (N.disjoint hij).mono
  · rintro x ⟨t,rfl⟩
    exact mem_range_self (t:ℝ)
  · rintro x ⟨t,rfl⟩
    exact mem_range_self (t:ℝ)
end SmoothSheetNetwork

/-- Smooth regular networks on the ORIGINAL smooth injective immersion. -/
theorem exists_smooth_sheet_network {Idx : Type z} [Fintype Idx]
    (f : C(SphereTwo,V)) (hf : Injective f) (hfs : ContMDiff (𝓡 2) J ∞ f)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) J f x))
    (e : Idx ⊕ Idx → V) (he : Injective e) (hx : ∀ z, e z∈range f) :
    Nonempty (SmoothSheetNetwork (J := J) Idx f e) := by
  classical
  let a : Idx ⊕ Idx → SphereTwo := fun z => (hx z).choose
  have ha : ∀ z, f (a z)=e z := fun z => (hx z).choose_spec
  have hai : Injective a := by
    intro z w hzw
    apply he
    exact (ha z).symm.trans ((congrArg f hzw).trans (ha w))
  obtain ⟨δ,hδsm,hδreg,hδinj,hδ0,hδ1,hδdisj⟩ := smooth_sphere_network a hai
  refine ⟨⟨(fun i => f ∘ δ i),(fun i => hfs.comp (hδsm i)),?_,
    (fun i => hf.comp (hδinj i)),?_,?_,(fun i t => ⟨δ i t,rfl⟩),?_⟩⟩
  · intro i t
    rw [mfderiv_comp t (hfs.contMDiffAt.mdifferentiableAt (by norm_num))
      ((hδsm i).contMDiffAt.mdifferentiableAt (by norm_num))]
    exact (hfr (δ i t)).comp (hδreg i t)
  · intro i
    change f (δ i 0)=e (Sum.inl i)
    rw [hδ0,ha]
  · intro i
    change f (δ i 1)=e (Sum.inr i)
    rw [hδ1,ha]
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨s,hs⟩ ⟨t,ht⟩
    have hh := hf (hs.trans ht.symm)
    exact (disjoint_left.mp (hδdisj hij)) (mem_range_self s) ⟨t,hh.symm⟩

end Poincare4D.SmoothDisjointSphereArcs
