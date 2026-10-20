import ActualBoundaryPsiTwistBand

/-!
# E2.9e: page isotopies carried to the torus by the full chart, rel the corner disk

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation.

* **`IsoRel.ofSurf`**: an isotopy of `torSurf` fixing the corner circle at every time gives an isotopy of the torus
  rel the closed corner disk between the extensions.
* `Achart_symm_val`: `A⁻¹ = AfullHomeo ∘ W⁻¹`.
* **`Achart_symm_corner`**: `A⁻¹` sends the corner circle to outer page points. These are outside points and not chart
  points: on the corner circle `W⁻¹` is the rigid shift to `c₀`, and `gK (c₀ + (5q)⁻¹)` is the outer marking
  (receipt 74).
* So every page isotopy that fixes the outer page points, conjugated by `A`, fixes the corner circle.
  * `isoRel_str`: the stretch isotopy (receipt 80) gives `IsoRel id (ext (A P₁ A⁻¹))`.
  * `isoRel_tw`: the profile isotopy (receipt 83) gives `IsoRel (ext (A τ A⁻¹)) (ext (A τ_a A⁻¹))`.

Not claimed: `A τ_a A⁻¹` in torus coordinates, the torus chain, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open TorusCore (π Tor torSurf TorIso)

/-! ### Model-surface isotopies give isotopies rel the corner disk -/

/-- **An isotopy of the model surface fixing the corner circle gives an isotopy of the torus rel the corner disk.** -/
theorem IsoRel.ofSurf (B : Iso torSurf) (hB : ∀ t, CircFix (B.H t)) :
    IsoRel (extS (B.H 0) (hB 0)) (extS (B.H 1) (hB 1)) := by
  let τc : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one t
  have hτc : Continuous τc := continuous_projIcc
  have h0 : τc 0 = 0 := Subtype.ext (by simp [τc])
  have h1 : τc 1 = 1 := Subtype.ext (by simp [τc])
  -- joint continuity by pasting over the model surface and the corner disk
  have paste : ∀ {F : unitInterval → torSurf ≃ₜ torSurf}
      (hF : Continuous (fun q : unitInterval × torSurf => F q.1 q.2)) (hFix : ∀ t, CircFix (F t)),
      Continuous (fun q : ℝ × Tor => extFun (F (τc q.1)) q.2) := by
    intro F hF hFix
    have hS1 : ContinuousOn (fun q : ℝ × Tor => extFun (F (τc q.1)) q.2) (univ ×ˢ torSurf) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (univ ×ˢ torSurf).domRestrict (fun q : ℝ × Tor => extFun (F (τc q.1)) q.2) =
          fun q : ↥((univ : Set ℝ) ×ˢ torSurf) => ((F (τc (q : ℝ × Tor).1) ⟨(q : ℝ × Tor).2, q.prop.2⟩ : torSurf) : Tor) := by
        funext q; exact extFun_of_mem _ q.prop.2
      rw [heq]
      have hq : Continuous (fun q : ↥((univ : Set ℝ) ×ˢ torSurf) =>
          ((τc (q : ℝ × Tor).1, ⟨(q : ℝ × Tor).2, q.prop.2⟩) : unitInterval × torSurf)) :=
        (hτc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact continuous_subtype_val.comp (hF.comp hq)
    have hS2 : ContinuousOn (fun q : ℝ × Tor => extFun (F (τc q.1)) q.2) (univ ×ˢ closedCorner) :=
      continuous_snd.continuousOn.congr (fun q hq => extFun_of_corner (hFix _) hq.2)
    have h := hS1.union_of_isClosed hS2 (isClosed_univ.prod isClosed_torSurf) (isClosed_univ.prod isClosed_closedCorner)
    rw [← prod_union, torSurf_union_closedCorner, univ_prod_univ] at h
    exact continuousOn_univ.mp h
  let K : ℝ → Tor ≃ₜ Tor := fun t => extS (B.H (τc t)) (hB _)
  have hK : Continuous (fun q : ℝ × Tor => K q.1 q.2) := paste B.cont hB
  have hK' : Continuous (fun q : ℝ × Tor => (K q.1).symm q.2) :=
    paste (F := fun t => (B.H t).symm) B.cont_symm (fun t => (hB t).symm)
  refine ⟨⟨K, hK, hK'⟩, ?_, ?_, fun t x hx => extS_fixC (B.H (τc t)) (hB _) x hx⟩
  · apply Homeomorph.ext; intro x
    show extFun (B.H (τc 0)) x = extFun (B.H 0) x
    rw [h0]
  · apply Homeomorph.ext; intro x
    show extFun (B.H (τc 1)) x = extFun (B.H 1) x
    rw [h1]

theorem extS_refl_of {φ : torSurf ≃ₜ torSurf} (hφ : CircFix φ) (hid : ∀ x, φ x = x) :
    extS φ hφ = Homeomorph.refl Tor := by
  apply Homeomorph.ext; intro x
  by_cases h : x ∈ torSurf
  · rw [extS_apply_mem φ hφ h, hid]; rfl
  · exact extFun_of_not_mem φ h

theorem extS_trans {φ ψ : torSurf ≃ₜ torSurf} (hφ : CircFix φ) (hψ : CircFix ψ) (hφψ : CircFix (φ.trans ψ)) :
    extS (φ.trans ψ) hφψ = (extS φ hφ).trans (extS ψ hψ) := by
  apply Homeomorph.ext; intro x
  by_cases h : x ∈ torSurf
  · show extFun (φ.trans ψ) x = extFun ψ (extFun φ x)
    rw [extFun_of_mem _ h, extFun_of_mem φ h, extFun_of_mem ψ (φ ⟨x, h⟩).2]; rfl
  · show extFun (φ.trans ψ) x = extFun ψ (extFun φ x)
    rw [extFun_of_not_mem _ h, extFun_of_not_mem φ h, extFun_of_not_mem ψ h]

theorem extS_symm {φ : torSurf ≃ₜ torSurf} (hφ : CircFix φ) : extS φ.symm hφ.symm = (extS φ hφ).symm := rfl

variable (s : Bool) (kW : ℤ) (h : HRegion s)

/-! ### `A⁻¹` on the corner circle -/

theorem Wsh_symm_mem (y : torSurf) : (Wsh s kW).symm y ∈ π '' Kfull := by
  have hy : (y : Tor) ∈ (Wsh s kW) '' (π '' Kfull) := by rw [Wsh_image_Kfull s kW]; exact y.2
  obtain ⟨z, hz, hze⟩ := hy
  rw [← hze, Homeomorph.symm_apply_apply]; exact hz

theorem Achart_symm_val (y : torSurf) :
    (Achart s kW h).symm y = AfullHomeo s h ⟨(Wsh s kW).symm y, Wsh_symm_mem s kW y⟩ := by
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [Achart_eq s kW h (x := ⟨(Wsh s kW).symm y, Wsh_symm_mem s kW y⟩)
    (p := AfullHomeo s h ⟨(Wsh s kW).symm y, Wsh_symm_mem s kW y⟩) (AfullHomeo_apply s h _).symm]
  exact ((Wsh s kW).apply_symm_apply y).symm

/-- **`A⁻¹` sends the corner circle to outer page points**: outside points that are not chart points. -/
theorem Achart_symm_corner {x : Tor} (hx : x ∈ torSurf) (hc : x ∈ closedCorner) :
    (Achart s kW h).symm ⟨x, hx⟩ ∈ outPart s ∧ (Achart s kW h).symm ⟨x, hx⟩ ∉ range (pageChart s) := by
  obtain ⟨v, hv, rfl⟩ := hc
  rw [mem_closedBall_zero_iff] at hv
  have hv' : ‖v‖ = 1 / 40 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hv hne
    have hx' := hx
    rw [TorusCore.torSurf_eq] at hx'
    exact hx' ⟨v, mem_ball_zero_iff.mpr hlt, rfl⟩
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv'; norm_num at hv'
  set q : ℂ := (5 * v)⁻¹ with hqdef
  have hq8 : ‖q‖ = 8 := by rw [hqdef, norm_inv, norm_mul, hv']; norm_num
  have hvq : v = (5 * q)⁻¹ := by
    rw [hqdef, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (5 : ℂ) ≠ 0), one_mul]
  have hre : |v.re| ≤ 1 / 40 := (Complex.abs_re_le_norm v).trans hv'.le
  have hW : (Wsh s kW).symm (π v) = π (OutsideCells.Target.c0 + (5 * q)⁻¹) := by
    rw [Wsh_symm_π, Gsh_corner s kW (by linarith [abs_le.mp hre]) (by linarith [abs_le.mp hre])]
    apply TorusCore.π_eq_π_iff.mpr
    refine ⟨0, -1, ?_⟩
    rw [← hvq]
    apply Complex.ext
    · simp [OutsideCells.Target.c0]
    · simp [OutsideCells.Target.c0]; ring
  have hK : OutsideCells.Target.c0 + (5 * q)⁻¹ ∈ Kpage := Or.inr (corner_mem_Oreg hq8)
  have hA : (Achart s kW h).symm ⟨π v, hx⟩ = pageStr s thF (gK s h (OutsideCells.Target.c0 + (5 * q)⁻¹)) := by
    rw [Achart_symm_val]
    have he : (⟨(Wsh s kW).symm (π v), Wsh_symm_mem s kW ⟨π v, hx⟩⟩ : π '' Kfull) =
        ⟨π (OutsideCells.Target.c0 + (5 * q)⁻¹), _, Or.inl hK, rfl⟩ := Subtype.ext hW
    rw [he, AfullHomeo_kept s h hK]
  have hg := gK_corner s h hq8
  have hn : gK s h (OutsideCells.Target.c0 + (5 * q)⁻¹) ∉ range (pageChart s) :=
    outerPage_not_mem_range s hq8 _ hg
  rw [hA, pageStr_of_not_mem s thF hn]
  refine ⟨?_, hn⟩
  show ((gK s h (OutsideCells.Target.c0 + (5 * q)⁻¹) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s) ∈ range (GlobalSelfPlumbing.outsideInclusion s)
  rw [hg]
  exact ⟨_, rfl⟩

/-! ### The two page isotopies on the torus -/

theorem circFix_conj {P : Page s ≃ₜ Page s} (hP : ∀ p, p ∈ outPart s → p ∉ range (pageChart s) → P p = p) :
    CircFix (((Achart s kW h).symm.trans P).trans (Achart s kW h)) := by
  intro x hx hc
  obtain ⟨h1, h2⟩ := Achart_symm_corner s kW h hx hc
  show ((Achart s kW h) (P ((Achart s kW h).symm ⟨x, hx⟩)) : Tor) = x
  rw [hP _ h1 h2, Homeomorph.apply_symm_apply]

/-- The stretch isotopy, carried to the model surface. -/
def strSurf : Iso torSurf := (strIso s).conj (Achart s kW h)

theorem strSurf_fix (t : unitInterval) : CircFix ((strSurf s kW h).H t) :=
  circFix_conj s kW h (P := (strIso s).H t) (fun p _ hp => strIso_of_not_mem_support s t
    (fun hm => hp (by obtain ⟨y, -, rfl⟩ := hm; exact ⟨y, rfl⟩)))

/-- **The stretch isotopy rel the corner disk**: `id ≃ ext (A (pageStr θC ∘ pageStr θF⁻¹) A⁻¹)`. -/
theorem isoRel_str : IsoRel (Homeomorph.refl Tor) (extS ((strSurf s kW h).H 1) (strSurf_fix s kW h 1)) := by
  have h0 := IsoRel.ofSurf (strSurf s kW h) (strSurf_fix s kW h)
  rwa [extS_refl_of (strSurf_fix s kW h 0) (fun x => by
    show (Achart s kW h) ((strIso s).H 0 ((Achart s kW h).symm x)) = x
    rw [strIso_zero, Homeomorph.apply_symm_apply])] at h0

/-- The profile isotopy, carried to the model surface. -/
def twSurf : Iso torSurf := (twIso s).conj (Achart s kW h)

theorem twSurf_fix (t : unitInterval) : CircFix ((twSurf s kW h).H t) :=
  circFix_conj s kW h (P := (twIso s).H t) (fun _ hp _ => twIso_outPart s t hp)

/-- **The profile isotopy rel the corner disk**: `ext (A τ A⁻¹) ≃ ext (A τ_a A⁻¹)`. -/
theorem isoRel_tw : IsoRel (extS ((twSurf s kW h).H 0) (twSurf_fix s kW h 0))
    (extS ((twSurf s kW h).H 1) (twSurf_fix s kW h 1)) :=
  IsoRel.ofSurf (twSurf s kW h) (twSurf_fix s kW h)

end Poincare4D.ActualBoundaryPsi
