import DifferentialGeometry.Topology.Homeomorph.Alexander
import DifferentialGeometry.Topology.Homeomorph.PlanarExtension
import DifferentialGeometry.Topology.PlanarJordan.CrosscutExtension
import ActualBoundaryPsiPlanar

/-!
# E2.2: disk moves are isotopies, also through an open planar chart

Same task (CL-ACTUAL-BOUNDARY-PSI). The window map of E2 needs explicit isotopies of the model surface. Every local
move used there is a plane homeomorphism `e` that is the identity off an open disk `φ '' ball 0 1`, where
`φ : Plane ≃ₜ Plane` is an ambient straightening of the closed disk (for instance the library Jordan–Schoenflies or the
convex-body homeomorphism). This file proves, with library tools only:

* `exists_isotopy_supported_image_ball`: such an `e` is the end of an isotopy `H : ℝ → Plane ≃ₜ Plane` from the
  identity, with `H t` the identity off the same open disk for every `t`, jointly continuous together with its inverse.
  It is the Alexander rescaling (`Homeomorph.alexander_trick`) conjugated by `φ`.
* `chartIsotopy`: such a planar isotopy, supported in a compact subset of the target of an open chart
  `κ : V ≃ₜ W` (`V ⊆ X` open, `W ⊆ Plane` open), extends by the identity to a jointly continuous isotopy of the whole
  space `X`.

These are the 3D-free building blocks: an isotopy `M` of the surface gives the level-preserving homeomorphism
`(x, t) ↦ (M t x, t)` of the product with the interval, so no further extension is needed.

Not claimed: any specific move of the window, the window map, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open Schoenflies

/-! ### Disk-supported plane homeomorphisms are isotopic to the identity -/

/-- **A plane homeomorphism supported in a straightened open disk is isotopic to the identity**, through
homeomorphisms supported in the same disk. -/
theorem exists_isotopy_supported_image_ball (φ e : Plane ≃ₜ Plane) (he : EqOn e id (φ '' ball (0 : Plane) 1)ᶜ) :
    ∃ H : ℝ → Plane ≃ₜ Plane,
      Continuous (fun q : ℝ × Plane => H q.1 q.2) ∧
      Continuous (fun q : ℝ × Plane => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl Plane ∧ H 1 = e ∧
      ∀ t, EqOn (H t) id (φ '' ball (0 : Plane) 1)ᶜ := by
  let f : Plane ≃ₜ Plane := (φ.trans e).trans φ.symm
  have hf : EqOn f id (ball (0 : Plane) 1)ᶜ := by
    intro x hx
    have hφx : φ x ∈ (φ '' ball (0 : Plane) 1)ᶜ := by
      intro hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact hx (φ.injective hyx ▸ hy)
    change φ.symm (e (φ x)) = x
    rw [he hφx]
    exact φ.symm_apply_apply x
  obtain ⟨H', hc, hci, h0, h1, hsupp, -, -⟩ := Homeomorph.alexander_trick f zero_le_one hf
  refine ⟨fun t => (φ.symm.trans (H' t)).trans φ, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun q : ℝ × Plane => φ (H' q.1 (φ.symm q.2)))
    exact φ.continuous.comp (hc.comp (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)))
  · change Continuous (fun q : ℝ × Plane => φ ((H' q.1).symm (φ.symm q.2)))
    exact φ.continuous.comp (hci.comp (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)))
  · apply Homeomorph.ext; intro x
    change φ (H' 0 (φ.symm x)) = x
    rw [h0]
    exact φ.apply_symm_apply x
  · apply Homeomorph.ext; intro x
    change φ (H' 1 (φ.symm x)) = e x
    rw [h1]
    change φ (φ.symm (e (φ (φ.symm x)))) = e x
    rw [φ.apply_symm_apply, φ.apply_symm_apply]
  · intro t x hx
    have hx' : φ.symm x ∈ (ball (0 : Plane) 1)ᶜ := by
      intro hm
      exact hx ⟨φ.symm x, hm, φ.apply_symm_apply x⟩
    change φ (H' t (φ.symm x)) = x
    rw [(hsupp t).1 hx']
    exact φ.apply_symm_apply x

/-- The inside of a curve is carried to the inside of its image by a plane homeomorphism. (Same statement and proof
as the library `Schoenflies.image_inside_homeomorph` in `PlanarJordan/Homeomorph`, which is not in the compiled
library build used here.) -/
theorem image_inside_homeo (F : Plane ≃ₜ Plane) (C : Set Plane) : F '' inside C = inside (F '' C) := by
  have hmap (G : Plane ≃ₜ Plane) (A : Set Plane) : MapsTo G (inside A) (inside (G '' A)) := by
    intro x hx
    refine ⟨fun hg => hx.1 (G.injective.mem_set_image.mp hg), ?_⟩
    have he := G.image_connectedComponentIn (show x ∈ Aᶜ from hx.1)
    rw [G.image_compl] at he
    rw [← he]
    exact ((hx.2.isCompact_closure.image G.continuous).isBounded).subset
      (image_mono subset_closure)
  apply Subset.antisymm (hmap F C).image_subset
  intro y hy
  have hs := hmap F.symm (F '' C) hy
  simp only [image_image, F.symm_apply_apply, image_id'] at hs
  exact ⟨F.symm y, hs, F.apply_symm_apply y⟩

/-- **Jordan bridge**: a plane homeomorphism that is the identity off the inside of a Jordan curve is isotopic to the
identity through homeomorphisms that are the identity off the inside (Jordan–Schoenflies straightening, then
`exists_isotopy_supported_image_ball`). -/
theorem exists_isotopy_of_eqOn_compl_inside {C : Set Plane} (hC : IsJordanCurve C) (e : Plane ≃ₜ Plane)
    (he : EqOn e id (inside C)ᶜ) :
    ∃ H : ℝ → Plane ≃ₜ Plane,
      Continuous (fun q : ℝ × Plane => H q.1 q.2) ∧
      Continuous (fun q : ℝ × Plane => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl Plane ∧ H 1 = e ∧
      ∀ t, EqOn (H t) id (inside C)ᶜ := by
  have hS : IsJordanCurve (sphere (0 : Plane) 1) := PlanarStraighten.isJordanCurve_sphere 0 one_pos
  obtain ⟨e₀⟩ := Schoenflies.IsJordanCurve.homeomorph hS hC
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph hS hC e₀
  have himg : F '' sphere (0 : Plane) 1 = C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hF ⟨w, hw⟩]; exact (e₀ ⟨w, hw⟩).2
    · intro hz
      refine ⟨(e₀.symm ⟨z, hz⟩ : Plane), (e₀.symm ⟨z, hz⟩).2, ?_⟩
      rw [hF (e₀.symm ⟨z, hz⟩), Homeomorph.apply_symm_apply]
  have hin : inside C = F '' ball (0 : Plane) 1 := by
    rw [← himg, ← image_inside_homeo,
      PlanarStraighten.inside_sphere 0 one_pos]
  rw [hin] at he ⊢
  exact exists_isotopy_supported_image_ball F e he

/-! ### Transport through an open planar chart -/

section Chart

variable {X : Type*} [TopologicalSpace X]

/-- An isotopy of the plane, jointly continuous with its inverse, supported in a compact set `K`. -/
structure SupportedIsotopy (K : Set Plane) where
  H : ℝ → Plane ≃ₜ Plane
  cont : Continuous (fun q : ℝ × Plane => H q.1 q.2)
  cont_symm : Continuous (fun q : ℝ × Plane => (H q.1).symm q.2)
  supp : ∀ t, EqOn (H t) id Kᶜ

namespace SupportedIsotopy

variable {K : Set Plane} (I : SupportedIsotopy K)

theorem symm_supp (t : ℝ) : EqOn (I.H t).symm id Kᶜ := by
  intro x hx
  change (I.H t).symm x = x
  rw [Homeomorph.symm_apply_eq]
  exact (I.supp t hx).symm

theorem mapsTo (t : ℝ) {W : Set Plane} (hK : K ⊆ W) : MapsTo (I.H t) W W := by
  intro x hx
  by_cases hxK : x ∈ K
  · by_contra hn
    have : (I.H t).symm (I.H t x) = I.H t x := I.symm_supp t (fun h => hn (hK h))
    rw [Homeomorph.symm_apply_apply] at this
    exact hn (this ▸ hx)
  · rw [I.supp t hxK]; exact hx

theorem symm_mapsTo (t : ℝ) {W : Set Plane} (hK : K ⊆ W) : MapsTo (I.H t).symm W W := by
  intro x hx
  by_cases hxK : x ∈ K
  · by_contra hn
    have : I.H t ((I.H t).symm x) = (I.H t).symm x := I.supp t (fun h => hn (hK h))
    rw [Homeomorph.apply_symm_apply] at this
    exact hn (by rw [← this]; exact hx)
  · rw [I.symm_supp t hxK]; exact hx

/-- Enlarging the support. -/
def mono {L : Set Plane} (hKL : K ⊆ L) : SupportedIsotopy L where
  H := I.H
  cont := I.cont
  cont_symm := I.cont_symm
  supp t _ hx := I.supp t (fun h => hx (hKL h))

/-- Composition at every time (first `I`, then `J`), supported in the union. -/
def comp {L : Set Plane} (J : SupportedIsotopy L) : SupportedIsotopy (K ∪ L) where
  H t := (I.H t).trans (J.H t)
  cont := J.cont.comp (continuous_fst.prodMk I.cont)
  cont_symm := I.cont_symm.comp (continuous_fst.prodMk J.cont_symm)
  supp t x hx := by
    change J.H t (I.H t x) = x
    rw [I.supp t (fun h => hx (Or.inl h))]
    exact J.supp t (fun h => hx (Or.inr h))

theorem comp_H {L : Set Plane} (J : SupportedIsotopy L) (t : ℝ) (x : Plane) :
    (I.comp J).H t x = J.H t (I.H t x) := rfl

end SupportedIsotopy

/-- **A move supported inside a Jordan curve gives a compactly supported isotopy** from the identity to the move, with
support the closed Jordan disk. -/
theorem exists_supportedIsotopy_of_jordan {C : Set Plane} (hC : IsJordanCurve C) (e : Plane ≃ₜ Plane)
    (he : EqOn e id (inside C)ᶜ) :
    IsCompact (closure (inside C)) ∧
      ∃ I : SupportedIsotopy (closure (inside C)), I.H 0 = Homeomorph.refl Plane ∧ I.H 1 = e := by
  have hS : IsJordanCurve (sphere (0 : Plane) 1) := PlanarStraighten.isJordanCurve_sphere 0 one_pos
  obtain ⟨e₀⟩ := Schoenflies.IsJordanCurve.homeomorph hS hC
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph hS hC e₀
  have himg : F '' sphere (0 : Plane) 1 = C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hF ⟨w, hw⟩]; exact (e₀ ⟨w, hw⟩).2
    · intro hz
      refine ⟨(e₀.symm ⟨z, hz⟩ : Plane), (e₀.symm ⟨z, hz⟩).2, ?_⟩
      rw [hF (e₀.symm ⟨z, hz⟩), Homeomorph.apply_symm_apply]
  have hin : inside C = F '' ball (0 : Plane) 1 := by
    rw [← himg, ← image_inside_homeo, PlanarStraighten.inside_sphere 0 one_pos]
  have hcl : closure (inside C) = F '' closedBall (0 : Plane) 1 := by
    rw [hin, ← F.image_closure, closure_ball (0 : Plane) one_ne_zero]
  refine ⟨hcl ▸ (isCompact_closedBall (0 : Plane) 1).image F.continuous, ?_⟩
  obtain ⟨H, hc, hcs, h0, h1, hsupp⟩ := exists_isotopy_of_eqOn_compl_inside hC e he
  exact ⟨⟨H, hc, hcs, fun t x hx => hsupp t (fun h => hx (subset_closure h))⟩, h0, h1⟩

variable {V : Set X} {W : Set Plane} (hV : IsOpen V) (κ : V ≃ₜ W) {K : Set Plane} (hKc : IsCompact K) (hKW : K ⊆ W)
  (I : SupportedIsotopy K)

/-- The chart transport of a planar isotopy: the conjugate on the chart domain, the identity elsewhere. -/
def chartMove (t : ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ V then ((κ.symm ⟨I.H t (κ ⟨x, hx⟩), I.mapsTo t hKW (κ ⟨x, hx⟩).2⟩ : V) : X) else x

/-- The inverse chart transport. -/
def chartMoveInv (t : ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ V then ((κ.symm ⟨(I.H t).symm (κ ⟨x, hx⟩), I.symm_mapsTo t hKW (κ ⟨x, hx⟩).2⟩ : V) : X)
    else x

theorem chartMove_mem (t : ℝ) {x : X} (hx : x ∈ V) : chartMove κ hKW I t x ∈ V := by
  unfold chartMove; simp only [hx, ↓reduceDIte]; exact Subtype.property _

theorem chartMove_of_mem (t : ℝ) {x : X} (hx : x ∈ V) :
    chartMove κ hKW I t x = ((κ.symm ⟨I.H t (κ ⟨x, hx⟩), I.mapsTo t hKW (κ ⟨x, hx⟩).2⟩ : V) : X) := by
  unfold chartMove; simp only [hx, ↓reduceDIte]

theorem chartMoveInv_of_mem (t : ℝ) {x : X} (hx : x ∈ V) :
    chartMoveInv κ hKW I t x =
      ((κ.symm ⟨(I.H t).symm (κ ⟨x, hx⟩), I.symm_mapsTo t hKW (κ ⟨x, hx⟩).2⟩ : V) : X) := by
  unfold chartMoveInv; simp only [hx, ↓reduceDIte]

theorem chartMove_of_not_mem (t : ℝ) {x : X} (hx : x ∉ V) : chartMove κ hKW I t x = x := by
  unfold chartMove; simp only [hx, ↓reduceDIte]

theorem chartMoveInv_of_not_mem (t : ℝ) {x : X} (hx : x ∉ V) : chartMoveInv κ hKW I t x = x := by
  unfold chartMoveInv; simp only [hx, ↓reduceDIte]

/-- Off the chart preimage of the support the move is the identity. -/
theorem chartMove_eq_self (t : ℝ) {x : X} (hx : ∀ hxV : x ∈ V, (κ ⟨x, hxV⟩ : Plane) ∉ K) :
    chartMove κ hKW I t x = x := by
  by_cases hxV : x ∈ V
  · rw [chartMove_of_mem κ hKW I t hxV]
    have h1 : I.H t (κ ⟨x, hxV⟩) = κ ⟨x, hxV⟩ := I.supp t (hx hxV)
    have h2 : (⟨I.H t (κ ⟨x, hxV⟩), I.mapsTo t hKW (κ ⟨x, hxV⟩).2⟩ : W) = κ ⟨x, hxV⟩ := Subtype.ext h1
    rw [h2, Homeomorph.symm_apply_apply]
  · exact chartMove_of_not_mem κ hKW I t hxV

theorem chartMoveInv_eq_self (t : ℝ) {x : X} (hx : ∀ hxV : x ∈ V, (κ ⟨x, hxV⟩ : Plane) ∉ K) :
    chartMoveInv κ hKW I t x = x := by
  by_cases hxV : x ∈ V
  · rw [chartMoveInv_of_mem κ hKW I t hxV]
    have h1 : (I.H t).symm (κ ⟨x, hxV⟩) = κ ⟨x, hxV⟩ := I.symm_supp t (hx hxV)
    have h2 : (⟨(I.H t).symm (κ ⟨x, hxV⟩), I.symm_mapsTo t hKW (κ ⟨x, hxV⟩).2⟩ : W) = κ ⟨x, hxV⟩ :=
      Subtype.ext h1
    rw [h2, Homeomorph.symm_apply_apply]
  · exact chartMoveInv_of_not_mem κ hKW I t hxV

theorem chartMoveInv_chartMove (t : ℝ) (x : X) : chartMoveInv κ hKW I t (chartMove κ hKW I t x) = x := by
  by_cases hxV : x ∈ V
  · have hm := chartMove_mem κ hKW I t hxV
    rw [chartMoveInv_of_mem κ hKW I t hm]
    have hk : (κ ⟨chartMove κ hKW I t x, hm⟩ : Plane) = I.H t (κ ⟨x, hxV⟩) := by
      have : (⟨chartMove κ hKW I t x, hm⟩ : V) =
          κ.symm ⟨I.H t (κ ⟨x, hxV⟩), I.mapsTo t hKW (κ ⟨x, hxV⟩).2⟩ :=
        Subtype.ext (chartMove_of_mem κ hKW I t hxV)
      rw [this, Homeomorph.apply_symm_apply]
    have h2 : (⟨(I.H t).symm (κ ⟨chartMove κ hKW I t x, hm⟩),
        I.symm_mapsTo t hKW (κ ⟨chartMove κ hKW I t x, hm⟩).2⟩ : W) = κ ⟨x, hxV⟩ := by
      apply Subtype.ext
      change (I.H t).symm (κ ⟨chartMove κ hKW I t x, hm⟩ : Plane) = _
      rw [hk, Homeomorph.symm_apply_apply]
    rw [h2, Homeomorph.symm_apply_apply]
  · rw [chartMove_of_not_mem κ hKW I t hxV, chartMoveInv_of_not_mem κ hKW I t hxV]

theorem chartMove_chartMoveInv (t : ℝ) (x : X) : chartMove κ hKW I t (chartMoveInv κ hKW I t x) = x := by
  by_cases hxV : x ∈ V
  · have hm : chartMoveInv κ hKW I t x ∈ V := by
      rw [chartMoveInv_of_mem κ hKW I t hxV]; exact Subtype.property _
    rw [chartMove_of_mem κ hKW I t hm]
    have hk : (κ ⟨chartMoveInv κ hKW I t x, hm⟩ : Plane) = (I.H t).symm (κ ⟨x, hxV⟩) := by
      have : (⟨chartMoveInv κ hKW I t x, hm⟩ : V) =
          κ.symm ⟨(I.H t).symm (κ ⟨x, hxV⟩), I.symm_mapsTo t hKW (κ ⟨x, hxV⟩).2⟩ :=
        Subtype.ext (chartMoveInv_of_mem κ hKW I t hxV)
      rw [this, Homeomorph.apply_symm_apply]
    have h2 : (⟨I.H t (κ ⟨chartMoveInv κ hKW I t x, hm⟩),
        I.mapsTo t hKW (κ ⟨chartMoveInv κ hKW I t x, hm⟩).2⟩ : W) = κ ⟨x, hxV⟩ := by
      apply Subtype.ext
      change I.H t (κ ⟨chartMoveInv κ hKW I t x, hm⟩ : Plane) = _
      rw [hk, Homeomorph.apply_symm_apply]
    rw [h2, Homeomorph.symm_apply_apply]
  · rw [chartMoveInv_of_not_mem κ hKW I t hxV, chartMove_of_not_mem κ hKW I t hxV]

include hV hKc hKW in
/-- Joint continuity of a chart transport, from the plane formula on the chart domain and the identity off the
compact support. -/
theorem continuous_chartTransport [T2Space X] (G : ℝ → Plane ≃ₜ Plane) (hG : Continuous (fun q : ℝ × Plane => G q.1 q.2))
    (hGs : ∀ t, EqOn (G t) id Kᶜ) (hGm : ∀ t, MapsTo (G t) W W) :
    Continuous (fun q : ℝ × X => (by
      classical
      exact if hx : q.2 ∈ V then ((κ.symm ⟨G q.1 (κ ⟨q.2, hx⟩), hGm q.1 (κ ⟨q.2, hx⟩).2⟩ : V) : X) else q.2)) := by
  classical
  set F : ℝ × X → X := fun q => if hx : q.2 ∈ V then ((κ.symm ⟨G q.1 (κ ⟨q.2, hx⟩), hGm q.1 (κ ⟨q.2, hx⟩).2⟩ : V) : X)
    else q.2 with hF
  -- the compact chart preimage of the support
  have hKimg : IsCompact (((↑) : V → X) '' (κ.symm '' ((↑) ⁻¹' K : Set W))) := by
    have hcW : IsCompact ((↑) ⁻¹' K : Set W) :=
      (Topology.IsEmbedding.subtypeVal).isCompact_preimage_iff (by
        rw [Subtype.range_coe]; exact hKW) |>.mpr hKc
    exact (hcW.image κ.symm.continuous).image continuous_subtype_val
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hxV : x ∈ V
  · -- on the open chart domain
    have hVopen : IsOpen (Prod.snd ⁻¹' V : Set (ℝ × X)) := hV.preimage continuous_snd
    have hloc : ContinuousOn F (Prod.snd ⁻¹' V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : ∀ q : (Prod.snd ⁻¹' V : Set (ℝ × X)),
          F q = ((κ.symm ⟨G (q : ℝ × X).1 (κ ⟨(q : ℝ × X).2, q.2⟩),
            hGm (q : ℝ × X).1 (κ ⟨(q : ℝ × X).2, q.2⟩).2⟩ : V) : X) := by
        intro q
        have hq : (q : ℝ × X).2 ∈ V := q.2
        simp only [hF, hq, ↓reduceDIte]
      have hcont : Continuous (fun q : (Prod.snd ⁻¹' V : Set (ℝ × X)) =>
          ((κ.symm ⟨G (q : ℝ × X).1 (κ ⟨(q : ℝ × X).2, q.2⟩),
            hGm (q : ℝ × X).1 (κ ⟨(q : ℝ × X).2, q.2⟩).2⟩ : V) : X)) := by
        have h1 : Continuous (fun q : (Prod.snd ⁻¹' V : Set (ℝ × X)) => (⟨(q : ℝ × X).2, q.2⟩ : V)) :=
          (continuous_snd.comp continuous_subtype_val).subtype_mk _
        have h2 : Continuous (fun q : (Prod.snd ⁻¹' V : Set (ℝ × X)) =>
            G (q : ℝ × X).1 (κ ⟨(q : ℝ × X).2, q.2⟩ : Plane)) :=
          hG.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp (κ.continuous.comp h1)))
        exact continuous_subtype_val.comp (κ.symm.continuous.comp (h2.subtype_mk _))
      exact hcont.congr (fun q => (hval q).symm)
    exact hloc.continuousAt (hVopen.mem_nhds hxV)
  · -- off the chart domain, hence off the compact support: the identity near `x`
    have hxK : x ∉ ((↑) : V → X) '' (κ.symm '' ((↑) ⁻¹' K : Set W)) := by
      rintro ⟨y, -, hy⟩; exact hxV (hy ▸ y.2)
    have hopen : IsOpen (Prod.snd ⁻¹' (((↑) : V → X) '' (κ.symm '' ((↑) ⁻¹' K : Set W)))ᶜ : Set (ℝ × X)) :=
      hKimg.isClosed.isOpen_compl.preimage continuous_snd
    have hid : ∀ q ∈ (Prod.snd ⁻¹' (((↑) : V → X) '' (κ.symm '' ((↑) ⁻¹' K : Set W)))ᶜ : Set (ℝ × X)),
        F q = q.2 := by
      intro q hq
      by_cases hqV : q.2 ∈ V
      · simp only [hF, hqV, ↓reduceDIte]
        have hnK : (κ ⟨q.2, hqV⟩ : Plane) ∉ K := by
          intro hk
          exact hq ⟨⟨q.2, hqV⟩, ⟨κ ⟨q.2, hqV⟩, hk, κ.symm_apply_apply _⟩, rfl⟩
        have : (⟨G q.1 (κ ⟨q.2, hqV⟩), hGm q.1 (κ ⟨q.2, hqV⟩).2⟩ : W) = κ ⟨q.2, hqV⟩ :=
          Subtype.ext (hGs q.1 hnK)
        rw [this, Homeomorph.symm_apply_apply]
      · simp only [hF, hqV, ↓reduceDIte]
    exact (continuous_snd.continuousAt).congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hxK)
      (fun q hq => (hid q hq).symm))

include hV hKc in
theorem continuous_chartMove [T2Space X] : Continuous (fun q : ℝ × X => chartMove κ hKW I q.1 q.2) :=
  continuous_chartTransport hV κ hKc hKW I.H I.cont I.supp (fun t => I.mapsTo t hKW)

include hV hKc in
theorem continuous_chartMoveInv [T2Space X] : Continuous (fun q : ℝ × X => chartMoveInv κ hKW I q.1 q.2) := by
  have hcs : Continuous (fun q : ℝ × Plane => (I.H q.1).symm q.2) := I.cont_symm
  have := continuous_chartTransport hV κ hKc hKW (fun t => (I.H t).symm) hcs (fun t => I.symm_supp t)
    (fun t => I.symm_mapsTo t hKW)
  exact this

include hV hKc in
/-- **The chart transport of a supported planar isotopy**: a homeomorphism of `X` at every time, jointly continuous
with its inverse, the identity off the chart preimage of the support. -/
def chartIsotopy [T2Space X] (t : ℝ) : X ≃ₜ X where
  toFun := chartMove κ hKW I t
  invFun := chartMoveInv κ hKW I t
  left_inv := chartMoveInv_chartMove κ hKW I t
  right_inv := chartMove_chartMoveInv κ hKW I t
  continuous_toFun := (continuous_chartMove hV κ hKc hKW I).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_chartMoveInv hV κ hKc hKW I).comp (continuous_const.prodMk continuous_id)

end Chart

end Poincare4D.ActualBoundaryPsi
