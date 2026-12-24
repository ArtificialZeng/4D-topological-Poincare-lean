import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RadialFixedExterior
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleSlabIdentityExtension
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander
import Mathlib.Topology.UnitInterval

noncomputable section

/-!+# The actual full-dimensional compactification on a closed handle slab

The input is the bounded whole-space extension of the relative torus lift.
The output is constructed by the existing 2/3--radial--3/2 operator, followed
by the existing Alexander rescaling and literal restriction to the slab.
No slab homeomorphism or deformation is an input. This is the final operator
in Edwards--Kirby p.69; the original-embedding torus lift remains upstream.
-/

noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace EdwardsKirbyPeriodization.SlabCompactification

abbrev Space := Fin 4 → ℝ
def slab (i : Fin 4) : Set Space := {x | |x i| ≤ 1}

/-- The entire closed slab, with its native subtype topology, is retained.
Both source and image norm bounds are kept in the central agreement clause. -/
theorem exists_supported_slab_family
    {P : Type*} [TopologicalSpace P]
    (f : P → Space ≃ₜ Space)
    (hf : Continuous (fun q : P × Space => f q.1 q.2))
    (hfi : Continuous (fun q : P × Space => (f q.1).symm q.2))
    {C : ℝ} (hb : ∀ p x, ‖f p x - x‖ ≤ C)
    (i : Fin 4) (hfix : ∀ p, EqOn (f p) id {x | 1 ≤ |x i|}) :
    ∃ A : P → unitInterval → slab i ≃ₜ slab i,
      Continuous (fun q : P × unitInterval × slab i => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : P × unitInterval × slab i => (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl (slab i)) ∧
      (∀ p t x, |x.val i| = 1 → A p t x = x) ∧
      (∀ p t x, 3 ≤ ‖x.val‖ → A p t x = x ∧ (A p t).symm x = x) ∧
      (∀ p x, ‖x.val‖ ≤ 3 / 2 → ‖f p x.val‖ ≤ 3 / 2 →
        (A p 1 x).val = f p x.val) ∧
      (∀ p, f p = Homeomorph.refl Space → ∀ t, A p t = Homeomorph.refl (slab i)) := by
  let g := fun p => (f p).rescale (2 / 3 : ℝ)
  let hb' : ∀ p x, ‖g p x - x‖ ≤ |(2 / 3 : ℝ)| * C :=
    fun p x => (f p).norm_rescale_sub_le (hb p) (2 / 3) x
  let G := fun p => ((g p).radialCompactification (hb' p)).rescale (3 / 2 : ℝ)
  obtain ⟨hG, hGi, hGid, hGout, hGcentral⟩ :=
    Homeomorph.parametric_radialCompactification_scale_three_halves_spec f hf hfi hb
  have hside : ∀ (p : P) (t : unitInterval),
      EqOn ((G p).rescale t) id {x | 1 ≤ |x i|} := by
    intro p t
    exact ((f p).scaled_radial_alexander_coordinate_exterior (hb p) i 1
      (hfix p)).2.2 t t.property |>.1
  have hmaps (p : P) (t : unitInterval) :
      MapsTo ((G p).rescale t) (slab i) (slab i) ∧
      MapsTo ((G p).rescale t).symm (slab i) (slab i) :=
    ((G p).rescale t).mapsTo_closed_coordinate_slab_of_fixed_exterior i 1 (hside p t)
  let A : P → unitInterval → slab i ≃ₜ slab i := fun p t =>
    { toFun := fun x => ⟨(G p).rescale t x.val, (hmaps p t).1 x.property⟩
      invFun := fun x => ⟨((G p).rescale t).symm x.val, (hmaps p t).2 x.property⟩
      left_inv := fun x => Subtype.ext (((G p).rescale t).symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (((G p).rescale t).apply_symm_apply x.val)
      continuous_toFun := (((G p).rescale t).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (((G p).rescale t).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hbound : ∀ p x, ‖G p x - x‖ ≤ 2 * 3 :=
    fun p => (G p).norm_sub_le_of_fixed_outside_ball (by norm_num) (hGout p).1
  have hc := Homeomorph.continuous_parametric_rescale G hG hbound
  have hci := Homeomorph.continuous_parametric_rescale_symm G hGi hbound
  have hinput : Continuous (fun q : P × unitInterval × slab i =>
      (q.1, (q.2.1.val, q.2.2.val))) :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hc.comp hinput).subtype_mk _
  · exact (hci.comp hinput).subtype_mk _
  · intro p
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change ((G p).rescale (0 : ℝ) x.val) = x.val
    simp
  · intro p t x hx
    apply Subtype.ext
    exact hside p t (by change 1 ≤ |x.val i|; rw [hx])
  · intro p t x hx
    have hout := (G p).rescale_fixed_outside_ball_of_mem_Icc
      (by norm_num : (0 : ℝ) ≤ 3) (hGout p).1 t.property
    have hx' : x.val ∈ (ball (0 : Space) 3)ᶜ := by
      simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
    exact ⟨Subtype.ext (hout.1 hx'), Subtype.ext (hout.2 hx')⟩
  · intro p x hx hfx
    change (G p).rescale (1 : ℝ) x.val = f p x.val
    rw [Homeomorph.rescale_one]
    exact hGcentral p x.val hx hfx
  · intro p hp t
    have hid : G p = Homeomorph.refl Space := hGid p hp
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (G p).rescale (t : ℝ) x.val = x.val
    rw [hid, Homeomorph.rescale_refl]
    rfl

end EdwardsKirbyPeriodization.SlabCompactification

namespace HandleSlabIdentityExtension

/-- The actual bounded `Side × R3` family supplies its own whole-space
extension. Compactification and restriction then return a family on that
same product, fixing both attaching faces at every time. -/
theorem exists_supported_side_family
    {P : Type*} [TopologicalSpace P]
    (h : P → (Side × R3) ≃ₜ (Side × R3))
    (hh : Continuous (fun q : P × (Side × R3) => h q.1 q.2))
    (hhi : Continuous (fun q : P × (Side × R3) => (h q.1).symm q.2))
    (hfix : ∀ p z, |z.1.1| = 1 → h p z = z) {C : ℝ}
    (hbound : ∀ p z, dist (h p z) z ≤ C) :
    ∃ B : P → unitInterval → (Side × R3) ≃ₜ (Side × R3),
      Continuous (fun q : P × unitInterval × (Side × R3) => B q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : P × unitInterval × (Side × R3) => (B q.1 q.2.1).symm q.2.2) ∧
      (∀ p, B p 0 = Homeomorph.refl (Side × R3)) ∧
      (∀ p t z, |z.1.1| = 1 → B p t z = z) ∧
      (∀ p t z, 3 ≤ ‖coordinateImage z‖ → B p t z = z ∧ (B p t).symm z = z) ∧
      (∀ p z, ‖coordinateImage z‖ ≤ 3 / 2 →
        ‖coordinateImage (h p z)‖ ≤ 3 / 2 → B p 1 z = h p z) ∧
      (∀ p, h p = Homeomorph.refl (Side × R3) →
        ∀ t, B p t = Homeomorph.refl (Side × R3)) := by
  obtain ⟨H, hH, hHi, hHeq, hHfix, hHbound, hHid⟩ :=
    exists_sideSlab_identityExtension h hh hhi hfix hbound
  obtain ⟨A, hA, hAi, hA0, hAside, hAout, hAcentral, hAid⟩ :=
    EdwardsKirbyPeriodization.SlabCompactification.exists_supported_slab_family
      H hH hHi (fun p x => (hHbound p x).1) 0 (fun p => (hHfix p).1)
  let e := slabCoordinates
  let B := fun p t => (e.trans (A p t)).trans e.symm
  have hinput : Continuous (fun q : P × unitInterval × (Side × R3) =>
      (q.1, (q.2.1, e q.2.2))) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (e.continuous.comp (continuous_snd.comp continuous_snd)))
  refine ⟨B, e.symm.continuous.comp (hA.comp hinput), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.continuous.comp (hAi.comp hinput)
  · intro p
    apply Homeomorph.ext
    intro z
    change e.symm (A p 0 (e z)) = z
    rw [hA0]
    exact e.symm_apply_apply z
  · intro p t z hz
    change e.symm (A p t (e z)) = z
    rw [hAside p t (e z) hz, e.symm_apply_apply]
  · intro p t z hz
    have ho := hAout p t (e z) hz
    constructor
    · change e.symm (A p t (e z)) = z
      rw [ho.1, e.symm_apply_apply]
    · change e.symm ((A p t).symm (e z)) = z
      rw [ho.2, e.symm_apply_apply]
  · intro p z hz hhz
    have hnorm : ‖H p (e z).val‖ ≤ 3 / 2 := by
      change ‖H p (coordinateImage z)‖ ≤ 3 / 2
      rw [(hHeq p z).1]
      exact hhz
    have hval := hAcentral p (e z) hz hnorm
    have heq : A p 1 (e z) = e (h p z) := by
      apply Subtype.ext
      exact hval.trans (hHeq p z).1
    change e.symm (A p 1 (e z)) = h p z
    rw [heq, e.symm_apply_apply]
  · intro p hp t
    apply Homeomorph.ext
    intro z
    change e.symm (A p t (e z)) = z
    rw [hAid p (hHid p hp) t]
    exact e.symm_apply_apply z

end HandleSlabIdentityExtension
