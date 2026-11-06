import NativeWhitneyCollarFillingInsertionLiteral
import DiskRadialMaps

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyCollarFillingInsertion
open ManifoldRelativeImmersion (JFour)
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper)
open ActualWhitneyCircle (ClosedDisk)
open CollarFillingInsertion

private theorem inner_radial_fixed_of_max_eq_one (a : ℝ) (ha : 0 < a) (z : ClosedDisk)
    (h : max a ‖z.val‖ = 1) : innerRadial a ha z = z := by
  apply Subtype.ext
  change (max a ‖z.val‖)⁻¹ • z.val = z.val
  rw [h, inv_one, one_smul]

private theorem outer_radial_fixed_on_boundary (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : ClosedDisk) (hz : ‖z.val‖ = 1) : outerRadial a ha z = z := by
  apply Subtype.ext
  change radialScale a ‖z.val‖ • (innerRadial a ha z).val = z.val
  have hmax : max a ‖z.val‖ = 1 := by rw [hz, max_eq_right ha1]
  have hscale : radialScale a ‖z.val‖ = 1 := by
    rw [hz]
    exact min_eq_left (le_max_left _ _)
  rw [hscale, inner_radial_fixed_of_max_eq_one a ha z hmax, one_smul]

private theorem outer_radial_at_seam_closed (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : ClosedDisk) (hz : ‖z.val‖ = a) : outerRadial a ha z = innerRadial a ha z := by
  apply Subtype.ext
  change radialScale a ‖z.val‖ • (innerRadial a ha z).val = (innerRadial a ha z).val
  have hscale : radialScale a ‖z.val‖ = 1 := by
    simp [radialScale, hz, max_eq_right ha1]
  rw [hscale, one_smul]

private theorem outer_radial_annulus_closed (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (z : ClosedDisk) (hz : a ≤ ‖z.val‖) : (1 + a) / 2 ≤ ‖(outerRadial a ha z).val‖ := by
  change (1 + a) / 2 ≤ ‖radialScale a ‖z.val‖ • (innerRadial a ha z).val‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialScale_nonneg a z),
    innerRadial_norm a ha z hz, mul_one]
  apply le_min (by linarith)
  by_cases h : (1 + a) / 2 ≤ ‖z.val‖
  · exact h.trans (le_max_left _ _)
  · exact (show (1 + a) / 2 ≤ 1 + a - ‖z.val‖ by linarith).trans (le_max_right _ _)

/-- A jointly continuous version of the existing two radial reads.
At time zero the inner piece is the whole disk. -/
private theorem disk_insert_homotopy
    (Y : Type) [TopologicalSpace Y] (D : C(ClosedDisk,Y))
    (U : Set ClosedDisk) (K : ClosedDisk → Y)
    (hU : IsOpen U) (hK : ContinuousOn K U)
    (hboundary : ∀ z : ClosedDisk, ‖z.val‖ = 1 → z ∈ U)
    (hagree : ∀ z : ClosedDisk, ‖z.val‖ = 1 → K z = D z) :
    ∃ (b : ℝ) (G : C(unitInterval × ClosedDisk,Y)), 0 < b ∧ b < 1 ∧
      (∀ z : ClosedDisk, G (0,z) = D z) ∧
      (∀ (t : unitInterval) (z : ClosedDisk), ‖z.val‖ = 1 → G (t,z) = D z) ∧
      ∀ z : ClosedDisk, b ≤ ‖z.val‖ → z ∈ U ∧ G (1,z) = K z := by
  classical
  obtain ⟨a₀,ha₀,ha₀1,hannulus⟩ := exists_disk_annulus U hU hboundary
  let a : unitInterval → ℝ := fun t => 1 - (1 - a₀) * t.val
  have haOpen (t : unitInterval) : a₀ ≤ a t := by
    have h := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr ha₀1.le)
    dsimp [a]
    linarith
  have haPos (t : unitInterval) : 0 < a t := ha₀.trans_le (haOpen t)
  have haLe (t : unitInterval) : a t ≤ 1 :=
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha₀1.le) t.property.1)
  have haZero : a 0 = 1 := by simp [a]
  have haOne : a 1 = a₀ := by simp [a]
  have haContinuous : Continuous a := continuous_const.sub (continuous_const.mul continuous_subtype_val)
  let W := unitInterval × ClosedDisk
  let inner : W → ClosedDisk := fun p => innerRadial (a p.1) (haPos p.1) p.2
  let outer : W → ClosedDisk := fun p => outerRadial (a p.1) (haPos p.1) p.2
  have hVal : Continuous (fun p : W => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hNorm : Continuous (fun p : W => ‖p.2.val‖) := hVal.norm
  have hA : Continuous (fun p : W => a p.1) := haContinuous.comp continuous_fst
  have hInner : Continuous inner := by
    apply Continuous.subtype_mk
    change Continuous (fun p : W => (max (a p.1) ‖p.2.val‖)⁻¹ • p.2.val)
    exact ((hA.max hNorm).inv₀ (fun p => (haPos p.1).trans_le (le_max_left _ _) |>.ne')).smul hVal
  have hOuter : Continuous outer := by
    apply Continuous.subtype_mk
    change Continuous (fun p : W => radialScale (a p.1) ‖p.2.val‖ • (inner p).val)
    have hScale : Continuous (fun p : W => radialScale (a p.1) ‖p.2.val‖) := by
      unfold radialScale
      exact continuous_const.min (hNorm.max ((continuous_const.add hA).sub hNorm))
    exact hScale.smul (continuous_subtype_val.comp hInner)
  let L : Set W := {p | ‖p.2.val‖ ≤ a p.1}
  have hL : IsClosed L := isClosed_le hNorm hA
  have hClosedOuter : closure Lᶜ ⊆ {p : W | a p.1 ≤ ‖p.2.val‖} := by
    apply closure_minimal
    · intro p hp
      change ¬ ‖p.2.val‖ ≤ a p.1 at hp
      exact (lt_of_not_ge hp).le
    · exact isClosed_le hA hNorm
  have hOuterK : ContinuousOn (fun p => K (outer p)) {p : W | a p.1 ≤ ‖p.2.val‖} := by
    apply hK.comp hOuter.continuousOn
    intro p hp
    apply hannulus
    change a₀ ≤ ‖(outerRadial (a p.1) (haPos p.1) p.2).val‖
    have hn := outer_radial_annulus_closed (a p.1) (haPos p.1) (haLe p.1) p.2 hp
    have ha := haOpen p.1
    linarith [haLe p.1]
  have hGlue : Continuous (fun p : W => if p ∈ L then D (inner p) else K (outer p)) := by
    apply continuous_if
    · intro p hp
      have hle : ‖p.2.val‖ ≤ a p.1 := by
        have h : p ∈ closure L := hp.1
        change p ∈ L
        rwa [←hL.closure_eq]
      have hcl : p ∈ closure Lᶜ := by rw [closure_compl]; exact hp.2
      have hge : a p.1 ≤ ‖p.2.val‖ := hClosedOuter hcl
      change D (innerRadial (a p.1) (haPos p.1) p.2) =
        K (outerRadial (a p.1) (haPos p.1) p.2)
      rw [outer_radial_at_seam_closed (a p.1) (haPos p.1) (haLe p.1) p.2
        (le_antisymm hle hge)]
      exact (hagree _ (innerRadial_norm _ _ _ hge)).symm
    · exact (D.continuous.comp hInner).continuousOn
    · exact hOuterK.mono hClosedOuter
  let G : C(unitInterval × ClosedDisk,Y) := ⟨_,hGlue⟩
  let b := (1 + a₀) / 2
  have hb₀ : a₀ < b := by dsimp [b]; linarith
  have hb : 0 < b := ha₀.trans hb₀
  have hb₁ : b < 1 := by dsimp [b]; linarith
  refine ⟨b,G,hb,hb₁,?_,?_,?_⟩
  · intro z
    have hz : ((0 : unitInterval),z) ∈ L := by
      change ‖z.val‖ ≤ a 0
      rw [haZero]
      exact disk_norm_le z
    change (if ((0 : unitInterval),z) ∈ L then D (inner (0,z)) else K (outer (0,z))) = D z
    rw [ite_eq_left hz]
    apply congrArg D
    change innerRadial (a 0) (haPos 0) z = z
    apply inner_radial_fixed_of_max_eq_one
    rw [haZero, max_eq_left (disk_norm_le z)]
  · intro t z hz
    have hMax : max (a t) ‖z.val‖ = 1 := by rw [hz, max_eq_right (haLe t)]
    change (if (t,z) ∈ L then D (inner (t,z)) else K (outer (t,z))) = D z
    by_cases hp : (t,z) ∈ L
    · rw [ite_eq_left hp]
      exact congrArg D (inner_radial_fixed_of_max_eq_one _ _ _ hMax)
    · rw [ite_eq_right hp]
      change K (outerRadial (a t) (haPos t) z) = D z
      rw [outer_radial_fixed_on_boundary _ _ (haLe t) _ hz]
      exact hagree z hz
  · intro z hz
    refine ⟨hannulus z (hb₀.le.trans hz),?_⟩
    have hp : ((1 : unitInterval),z) ∉ L := by
      change ¬ ‖z.val‖ ≤ a 1
      rw [haOne]
      exact not_le_of_gt (hb₀.trans_le hz)
    change (if ((1 : unitInterval),z) ∈ L then D (inner (1,z)) else K (outer (1,z))) = K z
    rw [ite_eq_right hp]
    change K (outerRadial (a 1) (haPos 1) z) = K z
    have hlt : a 1 < 1 := by rw [haOne]; exact ha₀1
    have hRadius : (1 + a 1) / 2 ≤ ‖z.val‖ := by rw [haOne]; exact hz
    rw [outerRadial_eq_self _ _ hlt _ hRadius]

theorem nativeWhitneyCollarFillingInsertionTarget_holds :
    nativeWhitneyCollarFillingInsertionTarget := by
  classical
  intro X _ _ _ _ F U C hU hFront hC hFin hagree
  obtain ⟨E,hE,hSquare⟩ := comparison_with_square
  let Int : Set X := {x | JFour.IsInteriorPoint x}
  let Y := ↥Int
  let V := U ∩ C ⁻¹' Int
  have hInt : IsOpen Int := JFour.isOpen_interior (n:=∞) (by simp)
  have hV : IsOpen V := hC.isOpen_inter_preimage hU hInt
  have hFrontV : frontier lens ⊆ V := by
    intro p hp
    let z : Lens := ⟨p,isClosed_lens.closure_eq ▸ hp.1⟩
    refine ⟨hFront hp,?_⟩
    change JFour.IsInteriorPoint (C z.val)
    rw [hagree z hp]
    exact hFin z
  let readLens : ClosedDisk → Plane := fun z => (E.symm z).val
  have hRead : Continuous readLens := continuous_subtype_val.comp E.symm.continuous
  let Vdisk := readLens ⁻¹' V
  have hVdisk : IsOpen Vdisk := hV.preimage hRead
  let D : C(ClosedDisk,Y) := ⟨fun z => ⟨F (E.symm z), hFin (E.symm z)⟩,
    (F.continuous.comp E.symm.continuous).subtype_mk _⟩
  let K : ClosedDisk → Y := fun z =>
    if h : C (readLens z) ∈ Int then ⟨C (readLens z),h⟩ else D z
  have hKread (z : ClosedDisk) (hz : z ∈ Vdisk) : (K z).val = C (readLens z) := by
    have hi : C (readLens z) ∈ Int := hz.2
    simp only [K, dite_eq_left hi]
  have hK : ContinuousOn K Vdisk := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (hC.comp hRead.continuousOn (fun _ hz => hz.1)).congr hKread
  have hBdry (z : ClosedDisk) (hz : ‖z.val‖ = 1) : z ∈ Vdisk :=
    hFrontV (comparison_boundary_inverse E hSquare z hz)
  have hBdryEq (z : ClosedDisk) (hz : ‖z.val‖ = 1) : K z = D z := by
    apply Subtype.ext
    exact (hKread z (hBdry z hz)).trans (hagree _ (comparison_boundary_inverse E hSquare z hz))
  obtain ⟨b,G,_hb,hb₁,hStart,hFixed,hOuter⟩ :=
    disk_insert_homotopy Y D Vdisk K hVdisk hK hBdry hBdryEq
  let H : C(unitInterval × Lens,X) := ⟨fun p => (G (p.1,E p.2)).val,
    continuous_subtype_val.comp (G.continuous.comp
      (continuous_fst.prodMk (E.continuous.comp continuous_snd)))⟩
  let F' : C(Lens,X) := H.comp ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
  have hH0 (z : Lens) : H (0,z) = F z := by
    change (G (0,E z)).val = F z
    rw [hStart]
    change F (E.symm (E z)) = F z
    rw [E.symm_apply_apply]
  have hHfixed (t : unitInterval) (z : Lens) (hz : z.val ∈ frontier lens) : H (t,z) = F z := by
    change (G (t,E z)).val = F z
    rw [hFixed t _ (comparison_frontier_norm E hE z hz)]
    change F (E.symm (E z)) = F z
    rw [E.symm_apply_apply]
  let O : Set Lens := {z | b < ‖(E z).val‖}
  have hO : IsOpen O := isOpen_lt continuous_const ((continuous_subtype_val.comp E.continuous).norm)
  obtain ⟨N₀,hN₀,hN₀eq⟩ := isOpen_induced_iff.mp hO
  let N := N₀ ∩ V
  have hFrontN : frontier lens ⊆ N := by
    intro p hp
    let z : Lens := ⟨p,isClosed_lens.closure_eq ▸ hp.1⟩
    have hzO : z ∈ O := by
      change b < ‖(E z).val‖
      rwa [comparison_frontier_norm E hE z hp]
    refine ⟨?_,hFrontV hp⟩
    change z ∈ Subtype.val ⁻¹' N₀
    rwa [hN₀eq]
  have hAgreement (z : Lens) (hz : z.val ∈ N) : F' z = C z.val := by
    have hzO : z ∈ O := by rw [←hN₀eq]; exact hz.1
    have hnorm : b ≤ ‖(E z).val‖ := (show b < ‖(E z).val‖ from hzO).le
    obtain ⟨hInside,hOuterEq⟩ := hOuter (E z) hnorm
    change (G (1,E z)).val = C z.val
    rw [hOuterEq, hKread _ hInside]
    change C (E.symm (E z)).val = C z.val
    rw [E.symm_apply_apply]
  have hBoundary (z : Lens) (hz : z.val ∈ frontier lens) : F' z = F z :=
    hHfixed 1 z hz
  refine ⟨F',N,hN₀.inter hV, hFrontN, fun _ hp => hp.2.1,
    fun _ hp => hp.2.2, fun z => (G (1,E z)).property,
    hAgreement,hBoundary,?_,?_,H,fun z => ⟨hH0 z,rfl⟩,
    fun p => (G (p.1,E p.2)).property,hHfixed⟩
  · intro t
    exact hBoundary _ ((lens_frontier_iff _).mpr (Or.inl rfl))
  · intro t
    exact hBoundary _ ((lens_frontier_iff _).mpr (Or.inr rfl))

end Poincare4D.ActualNativeWhitneyCollarFillingInsertion
#print axioms Poincare4D.ActualNativeWhitneyCollarFillingInsertion.nativeWhitneyCollarFillingInsertionTarget_holds
