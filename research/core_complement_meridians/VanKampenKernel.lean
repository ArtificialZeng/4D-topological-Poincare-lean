import DifferentialGeometry.Topology.VanKampen.Based
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The actual kernel calculation needed when adding a normal crossing
chart to a surface complement. The normal-closure conclusion is derived
from van Kampen, not included in a presentation structure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace Poincare4D.ComplementMeridians
universe u

/-- Factor a homomorphism across a surjection using the ACTUAL quotient
by its kernel. -/
def descendSurjective {A B G : Type u} [Group A] [Group B] [Group G]
    (g : A →* B) (hg : Function.Surjective g) (f : A →* G) (hker : g.ker ≤ f.ker) : B →* G :=
  (QuotientGroup.lift g.ker f hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective g hg).symm.toMonoidHom

theorem descendSurjective_apply {A B G : Type u} [Group A] [Group B] [Group G]
    (g : A →* B) (hg : Function.Surjective g) (f : A →* G) (hker : g.ker ≤ f.ker) (a : A) :
    descendSurjective g hg f hker (g a) = f a := by
  have he : (QuotientGroup.quotientKerEquivOfSurjective g hg).symm (g a) =
      (QuotientGroup.mk' g.ker) a := by
    apply (QuotientGroup.quotientKerEquivOfSurjective g hg).injective
    rw [MulEquiv.apply_symm_apply]
    exact (QuotientGroup.kerLift_mk g a).symm
  simp only [descendSurjective,MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,he]
  exact QuotientGroup.lift_mk' _ _ _

theorem pushout_surjective_and_kernel
    {A G H P : GrpCat.{u}} (f : A ⟶ G) (g : A ⟶ H) (j : G ⟶ P) (k : H ⟶ P)
    (h : IsPushout f g j k) (hg : Function.Surjective g) :
    Function.Surjective j ∧
      j.hom.ker = Subgroup.normalClosure (f '' (g.hom.ker : Set A)) := by
  let N : Subgroup G := Subgroup.normalClosure (f '' (g.hom.ker : Set A))
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hN : N ≤ j.hom.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,ha,rfl⟩
    change j (f a) = 1
    have hc := congrArg (fun l : A ⟶ P => l a) h.w
    simpa only [GrpCat.hom_comp,MonoidHom.comp_apply,GrpCat.hom_ofHom,
      MonoidHom.mem_ker.mp ha,map_one] using hc
  have hqf : g.hom.ker ≤ (q.comp f.hom).ker := by
    intro a ha
    change q (f a) = 1
    exact (QuotientGroup.eq_one_iff (f a)).mpr (Subgroup.subset_normalClosure ⟨a,ha,rfl⟩)
  let d : H →* G ⧸ N := descendSurjective g.hom hg (q.comp f.hom) hqf
  have hw : f ≫ GrpCat.ofHom q = g ≫ GrpCat.ofHom d := by
    apply GrpCat.ext
    intro a
    exact (descendSurjective_apply g.hom hg (q.comp f.hom) hqf a).symm
  let r : P ⟶ GrpCat.of (G ⧸ N) := h.desc (GrpCat.ofHom q) (GrpCat.ofHom d) hw
  have hjr : j ≫ r = GrpCat.ofHom q := h.inl_desc _ _ _
  have hker : j.hom.ker ≤ N := by
    intro a ha
    apply (QuotientGroup.eq_one_iff a).mp
    have he := congrArg (fun l : G ⟶ GrpCat.of (G ⧸ N) => l a) hjr
    change r (j a) = q a at he
    rw [MonoidHom.mem_ker.mp ha,map_one] at he
    exact he.symm
  have : Epi g := (GrpCat.epi_iff_surjective g).mpr hg
  have : Epi j := h.epi_inl_of_epi
  exact ⟨(GrpCat.epi_iff_surjective j).mp inferInstance,le_antisymm hker hN⟩

/-- A genuine open-cover van Kampen computation: if the intersection
surjects on the right patch, the complement-side map is onto and its whole
kernel is precisely the indicated normal closure. -/
theorem openCover_surjective_and_kernel
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
    (hg : Function.Surjective
      (DifferentialGeometry.Topology.VanKampen.fundamentalGroupInterToRight U V x hx)) :
    Function.Surjective
      (DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbient U x hx.1) ∧
    (DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbient U x hx.1).hom.ker =
      Subgroup.normalClosure
        ((DifferentialGeometry.Topology.VanKampen.fundamentalGroupInterToLeft U V x hx) ''
          ((DifferentialGeometry.Topology.VanKampen.fundamentalGroupInterToRight U V x hx).hom.ker :
            Set (FundamentalGroup (↑(U ∩ V))
              (DifferentialGeometry.Topology.VanKampen.overlapBasepoint U V x hx)))) := by
  exact pushout_surjective_and_kernel _ _ _ _
    (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout U V hU hV hcover x hx) hg

/-- If the right chart is simply connected and every overlap loop is
killed in the left side, its ACTUAL inclusion is an isomorphism. This is
only the algebraic consumer; geometric inputs must prove the overlap kill. -/
theorem pushout_bijective_of_subsingleton_right
    {A G H P : GrpCat.{u}} [Subsingleton H]
    (f : A ⟶ G) (g : A ⟶ H) (j : G ⟶ P) (k : H ⟶ P)
    (h : IsPushout f g j k) (hf : ∀ a, f a = 1) : Function.Bijective j := by
  have hg : Function.Surjective g := fun b => ⟨1,Subsingleton.elim _ _⟩
  obtain ⟨hj,hker⟩ := pushout_surjective_and_kernel f g j k h hg
  refine ⟨?_,hj⟩
  apply (MonoidHom.ker_eq_bot_iff j.hom).mp
  rw [hker]
  apply le_antisymm _ bot_le
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a,ha,rfl⟩
  exact (Subgroup.mem_bot).mpr (hf a)

end Poincare4D.ComplementMeridians
