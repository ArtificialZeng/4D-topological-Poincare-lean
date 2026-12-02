import B7ParentTieActual

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BlockSpineConstruction (localCoordinates localRun)
open B7CylinderRim
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7RetainedScale B7IdentityScale SmoothStageLead
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)

variable {Q : LevelTree} {J : Rooms Q} {W : OuterRooms J} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E) (G : GeometricTower Q 3)

def parameterWindow (τ d scale : ℝ) : Set (baseWindow A τ × unitInterval) :=
  (Subtype.val ⁻¹' ball (center k τ) d) ×ˢ (Subtype.val ⁻¹' Ioo (scale*(1-d)) scale)

def timePatch (τ d scale : ℝ) : Set (RootBlock Q) :=
  overlapBlock A G τ '' parameterWindow A τ d scale

theorem parameterWindow_one (τ d : ℝ) :
    parameterWindow A τ d 1 = interiorWindow A τ d := by
  simp [parameterWindow,interiorWindow]

theorem mem_parameterWindow_rescaled (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1)
    (b : baseWindow A τ) (t : unitInterval) (h : (b,t) ∈ interiorWindow A τ d) :
    (b,constTime c hc.le hc'.le t) ∈ parameterWindow A τ d c := by
  exact ⟨h.1,mul_lt_mul_of_pos_left h.2.1 hc,mul_lt_of_lt_one_right hc h.2.2⟩

theorem parameterWindow_unscale (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1)
    (p : baseWindow A τ × unitInterval) (hp : p ∈ parameterWindow A τ d c) :
    ∃ t : unitInterval, (p.1,t) ∈ interiorWindow A τ d ∧ constTime c hc.le hc'.le t = p.2 := by
  have hi : p.2.val ∈ Ioo (c*(1-d)) c := hp.2
  let t : unitInterval := ⟨p.2.val/c,div_nonneg p.2.property.1 hc.le,
    div_le_one_of_le₀ hi.2.le hc.le⟩
  refine ⟨t,⟨hp.1,?_,?_⟩,Subtype.ext ?_⟩
  · exact (lt_div_iff₀ hc).2 (by simpa [mul_comm] using hi.1)
  · exact (div_lt_iff₀ hc).2 (by simpa using hi.2)
  · change c*(p.2.val/c) = p.2.val
    rw [mul_comm,div_mul_cancel₀ _ hc.ne']

private theorem positive_rep_ne_core {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (f : C(P,X)) (p : P × unitInterval) (hp : p.2 ≠ 0) (x : X) :
    mappingCylinderProduct f p ≠ mappingCylinderOriginal f x := by
  let test : MappingCylinder f → Prop := Quot.lift
    (fun z : (P × unitInterval) ⊕ X => z = Sum.inl p) (by
      rintro a b ⟨u, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
      all_goals
        have he : (u,(0 : unitInterval)) ≠ p := fun h => hp (congrArg Prod.snd h).symm
        simp [he])
  intro he
  have hf : ((Sum.inl p : (P × unitInterval) ⊕ X) = Sum.inl p) =
      ((Sum.inr x : (P × unitInterval) ⊕ X) = Sum.inl p) := congrArg test he
  have hbad : (Sum.inr x : (P × unitInterval) ⊕ X) = Sum.inl p := Eq.mp hf rfl
  cases hbad

private theorem open_product_cylinder {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (f : C(P,X)) (S : Set (P × unitInterval)) (hS : IsOpen S) (hp : ∀ p ∈ S, p.2 ≠ 0) :
    IsOpen (mappingCylinderProduct f '' S) := by
  let q := adjunctionMk (fun a : P => (a,(0 : unitInterval))) f
  rw [← (isQuotientMap_adjunctionMk (fun a : P => (a,(0 : unitInterval))) f).isOpen_preimage]
  have he : q ⁻¹' (mappingCylinderProduct f '' S) = Sum.inl '' S := by
    ext x
    constructor
    · rintro ⟨p,hm,he⟩
      cases x with
      | inl u =>
        have eq : mappingCylinderProduct f p = mappingCylinderProduct f u := he
        have hu := product_eq_of_nonzero f (hp p hm) eq
        exact ⟨p,hm,congrArg Sum.inl hu⟩
      | inr x => exact (positive_rep_ne_core f p (hp p hm) x he).elim
    · rintro ⟨p,hm,rfl⟩
      exact ⟨p,hm,rfl⟩
  change IsOpen (q ⁻¹' (mappingCylinderProduct f '' S))
  rw [he]
  exact isOpenMap_inl _ hS

theorem timePatch_open (τ d scale : ℝ) (hd : d ≤ windowSize A) (hscale : 0 < scale) :
    IsOpen (timePatch A G τ d scale) := by
  let D := pointOf A τ '' (Subtype.val ⁻¹' ball (center k τ) d : Set (baseWindow A τ))
  let Jt : Set unitInterval := Subtype.val ⁻¹' Ioo (scale*(1-d)) scale
  let S := rootSpine G
  have hS : IsOpen (D ×ˢ Jt) :=
    (base_image_open A τ d hd).prod (isOpen_Ioo.preimage continuous_subtype_val)
  have hd' : d ≤ 1/8 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzero (p : RootPositive Q × unitInterval) (hp : p ∈ D ×ˢ Jt) : p.2 ≠ 0 := by
    have hpos : 0 < p.2.val := (mul_pos hscale (by linarith : 0 < 1-d)).trans hp.2.1
    exact fun he => hpos.ne' (congrArg Subtype.val he)
  have he : timePatch A G τ d scale = S.cylinder '' (mappingCylinderProduct S.collapse '' (D ×ˢ Jt)) := by
    ext x
    constructor
    · rintro ⟨⟨b,t⟩,hbt,rfl⟩
      exact ⟨_,⟨(pointOf A τ b,t),⟨⟨b,hbt.1,rfl⟩,hbt.2⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨⟨p,t⟩,⟨⟨b,hb,rfl⟩,ht⟩,rfl⟩,rfl⟩
      exact ⟨(b,t),⟨hb,ht⟩,rfl⟩
  rw [he]
  exact S.cylinder.isOpenMap _
    (open_product_cylinder S.collapse _ hS hzero)

theorem timePatch_is_patched_image (τ d c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    rootIn Q '' timePatch A G τ d c =
      rootMap A hc hc' G '' (overlapBlock A G τ '' interiorWindow A τ d) := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨b,s⟩,hs,rfl⟩,rfl⟩
    obtain ⟨t,ht,he⟩ := parameterWindow_unscale A τ d c hc hc' (b,s) hs
    refine ⟨_,⟨(b,t),ht,rfl⟩,?_⟩
    change rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) = _
    rw [native_formula,he]
    rfl
  · rintro ⟨_,⟨⟨b,t⟩,ht,rfl⟩,rfl⟩
    refine ⟨_,⟨(b,constTime c hc.le hc'.le t),mem_parameterWindow_rescaled A τ d c hc hc' b t ht,rfl⟩,?_⟩
    exact (native_formula A G τ b t hc hc').symm

/-- The actual interior plumbing coordinates contain a full open
neighborhood of each tie point at time strictly between zero and one. -/
def smallCross : Set Ambient := {z | ‖z.1‖ < N ∧ ‖z.2‖ < N}

theorem smallCross_open : IsOpen smallCross :=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)

def smallLocal (s : Bool) (z : smallCross) : GlobalSelfPlumbing.LocalPatch s :=
  (localCoordinates s).symm ⟨z.val, Or.inl
    ⟨z.property.1.le.trans (by norm_num [N,normalRadius,portRadius]),z.property.2.le⟩⟩

theorem smallLocal_coordinates (s : Bool) (z : smallCross) :
    (localCoordinates s (smallLocal s z) : Ambient) = z.val :=
  congrArg Subtype.val ((localCoordinates s).apply_symm_apply _)

theorem smallLocal_continuous (s : Bool) : Continuous (smallLocal s) :=
  (localCoordinates s).symm.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem eventually_local_in_open (U : Set (RootBlock Q)) (hU : IsOpen U)
    (u : GlobalSelfPlumbing.LocalPatch (RootSign Q k))
    (hz : (localCoordinates (RootSign Q k) u : Ambient) ∈ smallCross)
    (hu : FiniteKinkPlumbing.localInclusion (RootSign Q) k u ∈ U) :
    ∀ᶠ z in 𝓝 (localCoordinates (RootSign Q k) u : Ambient),
      z ∈ smallCross ∧ ∃ p : GlobalSelfPlumbing.LocalPatch (RootSign Q k),
        (localCoordinates (RootSign Q k) p : Ambient) = z ∧
        FiniteKinkPlumbing.localInclusion (RootSign Q) k p ∈ U := by
  let F := FiniteKinkPlumbing.localInclusion (RootSign Q) k ∘ smallLocal (RootSign Q k)
  let z : smallCross := ⟨_,hz⟩
  have hF : Continuous F := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (RootSign Q) k).continuous.comp
    (smallLocal_continuous _)
  let V := F ⁻¹' U
  have hV : IsOpen V := hU.preimage hF
  have hV' : IsOpen (Subtype.val '' V : Set Ambient) :=
    smallCross_open.isOpenMap_subtype_val _ hV
  have he : smallLocal (RootSign Q k) z = u := by
    apply (localCoordinates (RootSign Q k)).injective
    apply Subtype.ext
    exact smallLocal_coordinates _ z
  have hv : z.val ∈ Subtype.val '' V := ⟨z,show F z ∈ U by
    change FiniteKinkPlumbing.localInclusion (RootSign Q) k (smallLocal (RootSign Q k) z) ∈ U
    rw [he]; exact hu,rfl⟩
  filter_upwards [hV'.mem_nhds hv] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨w.property,smallLocal _ w,smallLocal_coordinates _ w,hw⟩

end Poincare4D.B7ParentTie
