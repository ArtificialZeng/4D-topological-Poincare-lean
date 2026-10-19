import LiftedCover

noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The pullback point property as an equality. -/
theorem pullback_property {B : Type*} [TopologicalSpace B] {T : Type*} [TopologicalSpace T]
    {ξ : Microbundle E B T} {A : Type*} [TopologicalSpace A] {sub : C(A, B)}
    (x : PullbackTotal ξ sub) : sub x.val.1 = ξ.projection x.val.2 := by
  simpa only [PullbackTotal, Set.mem_setOf_eq] using x.property

/-- Reindex a bundle-map representative along a map into its base. -/
def reindexBMR {W : TopologicalSpace.Opens M}
    (ξ : Microbundle E ((P × unitInterval) × W) (FamilyTotal (E := E) (P × unitInterval) M W))
    (η : Microbundle E Q (Q × Q))
    {A : Type*} [TopologicalSpace A] (sub : C(A, (P × unitInterval) × W))
    {f : C((P × unitInterval) × W, Q)}
    (R : BundleMapRepresentative ξ η f) :
    BundleMapRepresentative (pullback ξ sub) η (f.comp sub) where
  source := {z : PullbackTotal ξ sub | z.val.2 ∈ R.source}
  open_source := R.open_source.preimage (continuous_snd.comp continuous_subtype_val)
  section_mem_source := fun a => by
    show ((pullback ξ sub).sectionMap a).val.2 ∈ R.source
    rw [pullback_section]
    exact R.section_mem_source (sub a)
  toFun := fun z => R.toFun z.val.2
  continuousOn_toFun := by
    apply R.continuousOn_toFun.comp (continuous_snd.comp continuous_subtype_val).continuousOn
    intro z hz
    exact hz
  map_section := fun a => by
    show R.toFun ((pullback ξ sub).sectionMap a).val.2 = η.sectionMap ((f.comp sub) a)
    rw [pullback_section]
    exact R.map_section (sub a)
  projection_eq := fun z hz => by
    show η.projection (R.toFun z.val.2) = (f.comp sub) ((pullback ξ sub).projection z)
    have h := R.projection_eq z.val.2 hz
    show η.projection (R.toFun z.val.2) = f (sub ((pullback ξ sub).projection z))
    rw [show (pullback ξ sub).projection z = z.val.1 from rfl, z.property]
    exact h
  fibre_injective := fun a x hx y hy heq => by
    obtain ⟨hxsrc, hxfib⟩ := hx
    obtain ⟨hysrc, hyfib⟩ := hy
    have hx1 : x.val.1 = a := hxfib
    have hy1 : y.val.1 = a := hyfib
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact hx1.trans hy1.symm
    · have hxm : ξ.projection x.val.2 = sub a := by
        have h := pullback_property x
        rw [hx1] at h
        exact h.symm
      have hym : ξ.projection y.val.2 = sub a := by
        have h := pullback_property y
        rw [hy1] at h
        exact h.symm
      exact R.fibre_injective (sub a) ⟨hxsrc, by simpa using hxm⟩
        ⟨hysrc, by simpa using hym⟩ heq

end DS028
