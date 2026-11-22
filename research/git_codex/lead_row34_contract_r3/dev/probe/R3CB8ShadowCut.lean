import R3CB8RaySeparation
import R3CB8TopStage
import R3CB8ShadowConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle BlockPin EmbeddedShadowAnnulus EmbeddedShadowCollar)
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Row34R3 (last_torus_physicalBoundary nodeBlock_same_depth_vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open Row4Design (theorem41Strong embeddedShadowStrong)

/-- The remaining boundary cut of the fixed ray cylinder. The final condition
identifies the upper connected interval of its complement. -/
structure ShadowCut {Q T : LevelTree} (I : InternalTower Q 3 T 3) (a : PortIndex Q 3) where
  height : C(AnnulusCircle Q a,unitInterval)
  height_pos : ∀ z, 0 < (height z : ℝ)
  height_lt : ∀ z, (height z : ℝ) < 1
  bottom_mem : ∀ z, shadowRay Q a (z,height z) ∈ I.into '' physicalBoundary T 3
  outside : ∀ z (t : unitInterval), (height z : ℝ) < (t : ℝ) →
    shadowRay Q a (z,t) ∉ range I.into

namespace ShadowCut

variable {Q T : LevelTree} {I : InternalTower Q 3 T 3} {a : PortIndex Q 3}
  (L : ShadowCut I a)

private def time (z : AnnulusCircle Q a) (t : unitInterval) : unitInterval :=
  ⟨(L.height z : ℝ) + (1 - (L.height z : ℝ)) * (t : ℝ),by
    constructor
    · exact add_nonneg (L.height z).property.1 (mul_nonneg
        (sub_nonneg.mpr (L.height z).property.2) t.property.1)
    · calc
        _ ≤ (L.height z : ℝ) + (1 - (L.height z : ℝ)) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.2
            (sub_nonneg.mpr (L.height z).property.2))
        _ = 1 := by ring⟩

private theorem time_pos (z : AnnulusCircle Q a) (t : unitInterval) :
    0 < (L.time z t : ℝ) := by
  change 0 < (L.height z : ℝ) + (1 - (L.height z : ℝ)) * (t : ℝ)
  exact add_pos_of_pos_of_nonneg (L.height_pos z) (mul_nonneg
    (sub_nonneg.mpr (L.height z).property.2) t.property.1)

@[simp] private theorem time_zero (z : AnnulusCircle Q a) : L.time z 0 = L.height z := by
  apply Subtype.ext
  change (L.height z : ℝ) + (1 - (L.height z : ℝ)) * 0 = _
  ring
@[simp] private theorem time_one (z : AnnulusCircle Q a) : L.time z 1 = 1 := by
  apply Subtype.ext
  change (L.height z : ℝ) + (1 - (L.height z : ℝ)) * 1 = 1
  ring

private theorem time_lt_one (z : AnnulusCircle Q a) (t : unitInterval) (ht : (t : ℝ) < 1) :
    (L.time z t : ℝ) < 1 := by
  change (L.height z : ℝ) + (1 - (L.height z : ℝ)) * (t : ℝ) < 1
  calc
    _ < (L.height z : ℝ) + (1 - (L.height z : ℝ)) * 1 :=
      add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ht (sub_pos.mpr (L.height_lt z)))
    _ = 1 := by ring

private theorem time_injective (z : AnnulusCircle Q a) : Function.Injective (L.time z) := by
  intro s t h
  apply Subtype.ext
  have hc := congrArg Subtype.val h
  change (L.height z : ℝ) + (1 - (L.height z : ℝ)) * (s : ℝ) =
    (L.height z : ℝ) + (1 - (L.height z : ℝ)) * (t : ℝ) at hc
  exact mul_left_cancel₀ (sub_pos.mpr (L.height_lt z)).ne' (add_left_cancel hc)

def annulus : C(AnnulusCircle Q a × unitInterval,Stage Q 3) :=
  (shadowRay Q a).comp ⟨fun p => (p.1,L.time p.1 p.2),by
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    have hh : Continuous fun p : AnnulusCircle Q a × unitInterval => (L.height p.1 : ℝ) :=
      (continuous_subtype_val.comp L.height.continuous).comp continuous_fst
    exact hh.add ((continuous_const.sub hh).mul (continuous_subtype_val.comp continuous_snd))⟩

theorem annulus_injective : Function.Injective L.annulus := by
  rintro ⟨z,s⟩ ⟨w,t⟩ h
  have e := shadowRay_injective_positive (L.time_pos z s) h
  have hz : z = w := congrArg Prod.fst e
  subst w
  exact Prod.ext rfl (L.time_injective z (congrArg Prod.snd e))

private theorem annulus_top (z : AnnulusCircle Q a) : L.annulus (z,1) = shadowRay Q a (z,1) := by
  change shadowRay Q a (z,L.time z 1) = _
  rw [time_one]

theorem annulus_contact {b : PortIndex Q 3} (p : AnnulusCircle Q a × unitInterval)
    (q : S1 × S1) (h : L.annulus p = distinguishedTorus Q 3 3 le_rfl b.1 b.2 q) : p.2 = 1 := by
  apply Subtype.ext
  by_contra hne
  have hlt := lt_of_le_of_ne p.2.property.2 hne
  have hb : L.annulus p ∈ physicalBoundary Q 3 := by
    rw [h]
    exact last_torus_physicalBoundary Q 3 b q
  exact shadowRay_off_boundary Q a (p.1,L.time p.1 p.2) (L.time_lt_one _ _ hlt) hb

def toShadow (H : ShadowTopRead Q a) : EmbeddedShadowAnnulus I 3 le_rfl a where
  annulus := L.annulus
  injective := L.annulus_injective
  top_eq z := by
    have h₁ : L.annulus (z,1) = shadowRay Q a (z,1) := L.annulus_top z
    rw [h₁,shadowRay_top]
  bottom_mem z := by
    change shadowRay Q a (z,L.time z 0) ∈ _
    rw [time_zero]
    exact L.bottom_mem z
  collar z t ht := by
    apply L.outside z (L.time z t)
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (L.height_lt z)) ht)
  meet := H.meet
  clean := by
    rintro ⟨z,t⟩ q
    constructor
    · intro h
      have ht : t = (1 : unitInterval) := L.annulus_contact _ _ h
      subst t
      obtain ⟨hz,hq⟩ := (H.own z q).mp ((shadowRay_top Q a z).symm.trans ((L.annulus_top z).symm.trans h))
      exact ⟨Prod.ext hz rfl,hq⟩
    · rintro ⟨h,hq⟩
      have hz := congrArg Prod.fst h
      have ht : t = (1 : unitInterval) := congrArg Prod.snd h
      subst t
      rw [L.annulus_top z,shadowRay_top]
      exact (H.own z q).2 ⟨hz,hq⟩

end ShadowCut

def shadowCollarOfCuts {Q T : LevelTree} {I : InternalTower Q 3 T 3}
    (cuts : ∀ a, ShadowCut I a) (top : ∀ a, ShadowTopRead Q a) :
    EmbeddedShadowCollar I 3 le_rfl where
  annuli a := (cuts a).toShadow (top a)
  disjoint := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp⟩ ⟨q,hq⟩
    exact hab (shadowRay_distinct_ports ((cuts a).time_pos p.1 p.2) (hp.trans hq.symm))
  other_torus := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨⟨z,t⟩,hp⟩ ⟨q,hq⟩
    have h := hp.trans hq.symm
    have ht : t = (1 : unitInterval) := (cuts a).annulus_contact (z,t) q h
    subst t
    exact (top a).other b hab z q ((shadowRay_top Q a z).symm.trans (((cuts a).annulus_top z).symm.trans h))

/-- The lower cut is required only for the placement used by R3.1. -/
def actualShadowCutsTarget (h41 : theorem41Strong) : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 3),
    Nonempty (ShadowCut (actualGraft h41 G pin).I a)

theorem actualShadowTarget_of_cuts (h41 : theorem41Strong)
    (hcut : actualShadowCutsTarget h41) : actualShadowTarget h41 :=
  fun Q G pin => ⟨shadowCollarOfCuts (fun a => (hcut Q G pin a).some) (actualShadowTopRead Q)⟩

end Poincare4D.Row34R31
