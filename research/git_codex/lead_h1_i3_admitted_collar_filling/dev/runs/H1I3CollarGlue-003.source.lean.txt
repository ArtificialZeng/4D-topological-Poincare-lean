import H1I3CollarAnnulus

noncomputable section
open Set Function Metric Topology
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I3Collar
open I3DiskSource
variable {T : Type*} [TopologicalSpace T] {r u v : ℝ}
variable (D : C(ClosedDisk,T)) (A : C(CollarAnnulus r,T))
variable (hu : 0 < u) (huv : u < v) (hrv : r ≤ v) (hv : v ≤ 1)

/-- Pointwise pasting of the rescaled disk and the two reads of the same collar. -/
def annularGlueFun (z : ClosedDisk) : T :=
  if hi : diskRadius z ≤ u then D (innerPoint hu z hi)
  else if hm : diskRadius z ≤ v then
    A (middlePoint hu huv hrv hv z ⟨le_of_lt (not_le.mp hi),hm⟩)
  else A (diskInAnnulus z (hrv.trans (not_le.mp hm).le))

variable (hContact : ∀ (z : ClosedDisk) (h : diskRadius z = 1),
  D z = A (diskInAnnulus z ((hrv.trans hv).trans h.ge)))

theorem annularGlueFun_inner (z : ClosedDisk) (hz : z ∈ innerRegion u) :
    annularGlueFun D A hu huv hrv hv z = D (innerPoint hu z hz) := by
  rw [annularGlueFun,dite_eq_left (show diskRadius z ≤ u from hz)]

include hContact in
theorem annularGlueFun_middle (z : ClosedDisk) (hz : z ∈ middleRegion u v) :
    annularGlueFun D A hu huv hrv hv z = A (middlePoint hu huv hrv hv z hz) := by
  by_cases hi : diskRadius z ≤ u
  · have hEq : diskRadius z = u := le_antisymm hi hz.1
    rw [annularGlueFun_inner D A hu huv hrv hv z hi,
      hContact _ (radius_innerPoint_at_wall hu z hEq)]
    exact congrArg A (middlePoint_inner_wall hu huv hrv hv z hEq).symm
  · rw [annularGlueFun,dite_eq_right hi,dite_eq_left hz.2]

theorem annularGlueFun_outer (z : ClosedDisk) (hz : z ∈ outerRegion v) :
    annularGlueFun D A hu huv hrv hv z = A (diskInAnnulus z (hrv.trans hz)) := by
  have hi : ¬ diskRadius z ≤ u := fun h => (not_le_of_gt huv) (hz.trans h)
  by_cases hm : diskRadius z ≤ v
  · have hEq : diskRadius z = v := le_antisymm hm hz
    rw [annularGlueFun,dite_eq_right hi,dite_eq_left hm]
    exact congrArg A (middlePoint_outer_wall hu huv hrv hv z hEq)
  · rw [annularGlueFun,dite_eq_right hi,dite_eq_right hm]

include hContact in
/-- The two closed walls agree before invoking closed-set gluing. -/
theorem annularGlueFun_continuous : Continuous (annularGlueFun D A hu huv hrv hv) := by
  let f := annularGlueFun D A hu huv hrv hv
  have hi : ContinuousOn f (innerRegion u) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (innerRegion u).domRestrict f =
        fun z : innerRegion u => D (innerPoint hu z.val z.property) :=
      funext (fun z => annularGlueFun_inner D A hu huv hrv hv z.val z.property)
    rw [he]
    exact D.continuous.comp (innerPoint_continuous hu)
  have hm : ContinuousOn f (middleRegion u v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (middleRegion u v).domRestrict f =
        fun z : middleRegion u v => A (middlePoint hu huv hrv hv z.val z.property) :=
      funext (fun z => annularGlueFun_middle D A hu huv hrv hv hContact z.val z.property)
    rw [he]
    exact A.continuous.comp (middlePoint_continuous hu huv hrv hv)
  have ho : ContinuousOn f (outerRegion v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (outerRegion v).domRestrict f =
        fun z : outerRegion v => A (diskInAnnulus z.val (hrv.trans z.property)) :=
      funext (fun z => annularGlueFun_outer D A hu huv hrv hv z.val z.property)
    rw [he]
    apply A.continuous.comp
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (Subtype.val : ClosedDisk → ℂ)).comp
      (continuous_subtype_val : Continuous (Subtype.val : outerRegion v → ClosedDisk))
  have hcover : innerRegion u ∪ middleRegion u v ∪ outerRegion v = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hi : diskRadius z ≤ u
    · exact Or.inl (Or.inl hi)
    by_cases hm : diskRadius z ≤ v
    · exact Or.inl (Or.inr ⟨(not_le.mp hi).le,hm⟩)
    · exact Or.inr (not_le.mp hm).le
  have hcm := hi.union_of_isClosed hm (innerRegion_closed u) (middleRegion_closed u v)
  have hc := hcm.union_of_isClosed ho ((innerRegion_closed u).union (middleRegion_closed u v))
    (outerRegion_closed v)
  rwa [hcover,continuousOn_univ] at hc

def annularGlue : C(ClosedDisk,T) :=
  ⟨annularGlueFun D A hu huv hrv hv,
    annularGlueFun_continuous D A hu huv hrv hv hContact⟩

theorem annularGlue_inner (z : ClosedDisk) (hz : z ∈ innerRegion u) :
    annularGlue D A hu huv hrv hv hContact z = D (innerPoint hu z hz) :=
  annularGlueFun_inner D A hu huv hrv hv z hz

theorem annularGlue_middle (z : ClosedDisk) (hz : z ∈ middleRegion u v) :
    annularGlue D A hu huv hrv hv hContact z = A (middlePoint hu huv hrv hv z hz) :=
  annularGlueFun_middle D A hu huv hrv hv hContact z hz

theorem annularGlue_outer (z : ClosedDisk) (hz : z ∈ outerRegion v) :
    annularGlue D A hu huv hrv hv hContact z = A (diskInAnnulus z (hrv.trans hz)) :=
  annularGlueFun_outer D A hu huv hrv hv z hz

theorem annularGlue_mem (B : Set T) (hD : ∀ z, D z ∈ B) (hA : ∀ z, A z ∈ B) (z : ClosedDisk) :
    annularGlue D A hu huv hrv hv hContact z ∈ B := by
  by_cases hi : z ∈ innerRegion u
  · rw [annularGlue_inner D A hu huv hrv hv hContact z hi]
    exact hD _
  by_cases hm : diskRadius z ≤ v
  · rw [annularGlue_middle D A hu huv hrv hv hContact z ⟨(not_le.mp hi).le,hm⟩]
    exact hA _
  · rw [annularGlue_outer D A hu huv hrv hv hContact z (not_le.mp hm).le]
    exact hA _

end Poincare4D.H1.Handle.I3Collar
