import B2SDiskReparam
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S

theorem radiusReparam_of_source_shifts (H : FiniteSourceShiftInput)
    {D : DiskInput E4} (N : EuclideanNormalDisk D) : Nonempty (RadiusReparam N) := by
  classical
  let S : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 ∧ p.1 ≠ p.2 ∧ N.F p.1 = N.F p.2}
  have hS : S.Finite := N.doubles.subset (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1,h.2.2.2⟩)
  let : Fintype S := hS.fintype
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let p : Fin n → ℂ := fun i => (e i).val.1
  let q : Fin n → ℂ := fun i => (e i).val.2
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (e i).property.1
  have hq : ∀ i, ‖q i‖ < 1 := fun i => (e i).property.2.1
  have hne : ∀ i, p i ≠ q i := fun i => (e i).property.2.2.1
  obtain ⟨δ,hδ,hshift⟩ := H n p q hp hq
  obtain ⟨b,hb,hsep⟩ := exists_small_separating_center n p q hne hδ
  obtain ⟨ψ,K,_,_,_,hdisk,hboundary,hpoints⟩ := hshift b hb
  have hborder (z : ℂ) : ‖ψ z‖ = 1 ↔ ‖z‖ = 1 := by
    constructor
    · intro hz
      let zz : Circle := ⟨ψ z,by simpa [Metric.mem_sphere,dist_zero_right] using hz⟩
      have he := ψ.injective (hboundary zz)
      change ψ z = z at he
      simpa [he] using hz
    · intro hz
      let zz : Circle := ⟨z,by simpa [Metric.mem_sphere,dist_zero_right] using hz⟩
      have he : ψ z = z := hboundary zz
      rw [he]
      exact hz
  refine ⟨{ ψ := ψ, disk := hdisk, boundary := hboundary, separates := ?_ }⟩
  intro z w hz hw hzw hF
  by_cases hzlt : ‖z‖ < 1
  · by_cases hwlt : ‖w‖ < 1
    · let s : S := ⟨(z,w),hzlt,hwlt,hzw,hF⟩
      let i := e.symm s
      have hei : e i = s := e.apply_symm_apply s
      have hpi : p i = z := by change (e i).val.1 = z; rw [hei]
      have hqi : q i = w := by change (e i).val.2 = w; rw [hei]
      have hh := hsep i
      rw [← (hpoints i).1,← (hpoints i).2] at hh
      simpa [hpi,hqi] using hh
    · have hw1 : ‖w‖ = 1 := by linarith
      intro he
      have hz1 := (hborder z).mp (he.trans ((hborder w).mpr hw1))
      linarith
  · have hz1 : ‖z‖ = 1 := by linarith
    by_cases hwlt : ‖w‖ < 1
    · intro he
      have hw1 := (hborder w).mp (he.symm.trans ((hborder z).mpr hz1))
      linarith
    · have hw1 : ‖w‖ = 1 := by linarith
      let zc : Circle := ⟨z,by simpa [Metric.mem_sphere,dist_zero_right] using hz1⟩
      let wc : Circle := ⟨w,by simpa [Metric.mem_sphere,dist_zero_right] using hw1⟩
      have hh : D.F z = D.F w := by rw [← N.boundary zc,← N.boundary wc]; exact hF
      have he := D.boundary_embedding.injective (show D.F zc.val = D.F wc.val from hh)
      exact False.elim (hzw (congrArg Subtype.val he))

/-- Euclidean radius separation is reduced to TWO precisely stated suppliers:
a normal relative filling, and a supported planar source shift. -/
theorem euclidean_radial_of_suppliers (hGP : EuclideanNormalFillingInput)
    (hSource : FiniteSourceShiftInput) (D : DiskInput E4) : Nonempty (RadialDisk D) := by
  obtain ⟨N⟩ := hGP D
  obtain ⟨T⟩ := radiusReparam_of_source_shifts hSource N
  exact ⟨radialDiskOfReparam N T⟩
end Poincare4D.B2S
