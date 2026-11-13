import H6CAssemble
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (sphereDisk)

/-- Radius-times-direction presentation of the three-disk. -/
def diskRadial (p : S2 × unitInterval) : Disk 3 :=
  ⟨(p.2 : ℝ) • p.1.val,by
    change dist _ 0 ≤ 1
    have hs : ‖p.1.val‖ = 1 := by
      have h := p.1.property
      change dist p.1.val 0 = 1 at h
      rwa [dist_zero_right] at h
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.1,hs,mul_one]
    exact p.2.property.2⟩

theorem diskRadial_norm (p : S2 × unitInterval) : ‖(diskRadial p).val‖ = (p.2 : ℝ) := by
  have hs : ‖p.1.val‖ = 1 := by
    have h := p.1.property
    change dist p.1.val 0 = 1 at h
    rwa [dist_zero_right] at h
  change ‖(p.2 : ℝ) • p.1.val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.1,hs,mul_one]

theorem diskRadial_continuous : Continuous diskRadial :=
  ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem diskRadial_surjective (s₀ : S2) : Surjective diskRadial := by
  intro x
  by_cases hx : x.val = 0
  · exact ⟨(s₀,0),Subtype.ext (by simpa [diskRadial] using hx.symm)⟩
  · have hn : 0 < ‖x.val‖ := norm_pos_iff.2 hx
    have hn0 : ‖x.val‖ ≠ 0 := ne_of_gt hn
    let s : S2 := ⟨‖x.val‖⁻¹ • x.val,by
      change dist _ 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hn),inv_mul_cancel₀ hn0]⟩
    have hle : ‖x.val‖ ≤ 1 := by
      have h := x.property
      change dist x.val 0 ≤ 1 at h
      rwa [dist_zero_right] at h
    refine ⟨(s,⟨‖x.val‖,le_of_lt hn,hle⟩),?_⟩
    apply Subtype.ext
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul,mul_inv_cancel₀ hn0,one_smul]

theorem diskRadial_kernel (p q : S2 × unitInterval) :
    diskRadial p = diskRadial q ↔ p.2 = q.2 ∧ (p.2 = 0 ∨ p.1 = q.1) := by
  constructor
  · intro h
    have hr : p.2 = q.2 := Subtype.ext (by
      have hh := congrArg (fun x : Disk 3 => ‖x.val‖) h
      simpa only [diskRadial_norm] using hh)
    refine ⟨hr,?_⟩
    by_cases hz : (p.2 : ℝ) = 0
    · exact Or.inl (Subtype.ext hz)
    · right
      have hh := congrArg (fun x : Disk 3 => (p.2 : ℝ)⁻¹ • x.val) h
      change (p.2 : ℝ)⁻¹ • ((p.2 : ℝ) • p.1.val) =
        (p.2 : ℝ)⁻¹ • ((q.2 : ℝ) • q.1.val) at hh
      rw [← hr] at hh
      apply Subtype.ext
      simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using hh
  · rintro ⟨hr,hz | hs⟩
    · apply Subtype.ext
      change (p.2 : ℝ) • p.1.val = (q.2 : ℝ) • q.1.val
      rw [← hr,hz]
      simp
    · exact congrArg diskRadial (Prod.ext hs hr)

/-- Cone a sphere homeomorphism to the three-disk; no Schoenflies theorem. -/
def coneSphereHomeomorph (h : S2 ≃ₜ S2) (s₀ : S2) : Disk 3 ≃ₜ Disk 3 := by
  let f : S2 × unitInterval → Disk 3 := fun p => diskRadial (h p.1,p.2)
  have hc : Continuous f := diskRadial_continuous.comp ((h.continuous.comp continuous_fst).prodMk continuous_snd)
  have hsurj : Surjective f := by
    intro x
    obtain ⟨p,hp⟩ := diskRadial_surjective s₀ x
    exact ⟨(h.symm p.1,p.2),by simpa [f] using hp⟩
  have hk : ∀ p q, diskRadial p = diskRadial q ↔ f p = f q := by
    intro p q
    simp only [f,diskRadial_kernel,h.injective.eq_iff]
  exact gluedHomeomorph diskRadial f
    (diskRadial_continuous.isClosedMap.isQuotientMap diskRadial_continuous (diskRadial_surjective s₀))
    hc hsurj hk

theorem coneSphereHomeomorph_radial (h : S2 ≃ₜ S2) (s₀ : S2) (p : S2 × unitInterval) :
    coneSphereHomeomorph h s₀ (diskRadial p) = diskRadial (h p.1,p.2) :=
  compactDescend_comp diskRadial (fun q => diskRadial (h q.1,q.2)) (diskRadial_surjective s₀)
    (fun x y heq => by
      rw [diskRadial_kernel] at heq ⊢
      exact ⟨heq.1,heq.2.imp id (congrArg h)⟩) p

theorem coneSphereHomeomorph_boundary (h : S2 ≃ₜ S2) (s₀ s : S2) :
    coneSphereHomeomorph h s₀ (sphereDisk s) = sphereDisk (h s) := by
  have hp : diskRadial (s,1) = sphereDisk s := Subtype.ext (one_smul ℝ s.val)
  rw [← hp,coneSphereHomeomorph_radial]
  exact Subtype.ext (one_smul ℝ (h s).val)

theorem coneSphereHomeomorph_norm (h : S2 ≃ₜ S2) (s₀ : S2) (x : Disk 3) :
    ‖(coneSphereHomeomorph h s₀ x).val‖ = ‖x.val‖ := by
  obtain ⟨p,rfl⟩ := diskRadial_surjective s₀ x
  rw [coneSphereHomeomorph_radial,diskRadial_norm,diskRadial_norm]
end Poincare4D.Section10H6
