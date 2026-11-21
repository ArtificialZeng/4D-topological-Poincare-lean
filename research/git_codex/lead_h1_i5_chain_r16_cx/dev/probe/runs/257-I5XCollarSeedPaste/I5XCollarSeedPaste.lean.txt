import I5XCollarPolar
import I5XCollarNullTransfer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The null-homotopy therefore supplies the continuous filling of the
annular read with its entire specified shell fixed. -/
theorem paste_seed_inside_radial_read {V : Set (W U)} {a : Disk 2 → W U}
    (ha : ContinuousOn a ({0} : Set (Disk 2))ᶜ)
    (hV : MapsTo a ({0} : Set (Disk 2))ᶜ V)
    (f : C(CollarSphere,V)) (hf : ∀ q : CollarSphere, (f q).val = a q.val)
    {p : V} (H : f.Homotopy (ContinuousMap.const CollarSphere p))
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ seed : Disk 2 → W U,
      ContinuousOn seed (closedBall 0 1) ∧ MapsTo seed (closedBall 0 1) V ∧
      EqOn seed a (DGP.shell (Disk 2) r) ∧ EqOn seed a {z | r < ‖z‖} := by
  classical
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * r + t
  have hrad (t : unitInterval) : 0 < rad t := by
    have hh := mul_le_mul_of_nonneg_right (le_of_lt hr₁) t.property.1
    change 0 < (1 - (t : ℝ)) * r + t
    nlinarith
  let v : unitInterval × CollarSphere → Disk 2 := fun z => rad z.1 • z.2.val
  have hv : Continuous v :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)
  have hv₀ (z : unitInterval × CollarSphere) : v z ≠ 0 :=
    smul_ne_zero (hrad z.1).ne' (by
      intro hz
      have hn := mem_sphere_zero_iff_norm.mp z.2.property
      simp [hz] at hn)
  let J : C(unitInterval × CollarSphere,V) :=
    ⟨fun z => ⟨a (v z),hV (hv₀ z)⟩,
      (ha.comp_continuous hv (fun z => hv₀ z)).subtype_mk _⟩
  let f₀ : C(CollarSphere,V) := J.comp ⟨fun q => (0,q),continuous_const.prodMk continuous_id⟩
  let L : f₀.Homotopy f := {
    toFun := J
    continuous_toFun := J.continuous
    map_zero_left := fun _ => rfl
    map_one_left := by
      intro q
      apply Subtype.ext
      change a (rad 1 • q.val) = (f q).val
      rw [hf]
      simp [rad] }
  obtain ⟨F,hF⟩ := fill_collar_sphere_of_homotopy (L.trans H)
  let K := closedBall (0 : Disk 2) r
  let scale : K → DGP.DiskDomain (Disk 2) := fun z =>
    ⟨r⁻¹ • z.val,by
      have hn := mem_closedBall_zero_iff.mp z.property
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      simpa [inv_mul_cancel₀ hr.ne'] using mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le)⟩
  have hscont : Continuous (fun z : K => r⁻¹ • z.val) :=
    (continuous_const : Continuous (fun _ : K => (r⁻¹ : ℝ))).smul
      (continuous_subtype_val : Continuous (fun x : K => x.val))
  have hscale : Continuous scale := hscont.subtype_mk _
  let g : Disk 2 → W U := fun z => if hz : z ∈ K then (F (scale ⟨z,hz⟩)).val else a z
  have hg (z : Disk 2) (hz : z ∈ K) : g z = (F (scale ⟨z,hz⟩)).val := dif_pos hz
  have hgC : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuous_subtype_val.comp F.continuous).comp hscale).congr
      (fun z => (hg z.val z.property).symm)
  have hseam (z : Disk 2) (hz : z ∈ sphere 0 r) : g z = a z := by
    have hn := mem_sphere_zero_iff_norm.mp hz
    let q : CollarSphere := ⟨r⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hn,inv_mul_cancel₀ hr.ne'])⟩
    have hscaleq : scale ⟨z,sphere_subset_closedBall hz⟩ =
        (⟨q.val,sphere_subset_closedBall q.property⟩ : DGP.DiskDomain (Disk 2)) := rfl
    rw [hg z (sphere_subset_closedBall hz),hscaleq,hF]
    change a (rad 0 • (r⁻¹ • z)) = a z
    rw [show rad 0 = r by simp [rad],smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let seed := K.piecewise g a
  have hK : IsClosed K := isClosed_closedBall
  have hExterior : closure Kᶜ ⊆ (ball (0 : Disk 2) r)ᶜ :=
    closure_minimal (compl_subset_compl.mpr ball_subset_closedBall) isOpen_ball.isClosed_compl
  refine ⟨seed,?_,?_,?_,?_⟩
  · apply ContinuousOn.piecewise
    · intro z hz
      apply hseam
      rw [frontier_closedBall _ hr.ne'] at hz
      exact hz.2
    · rw [hK.closure_eq]
      exact hgC.mono inter_subset_right
    · exact ha.mono (fun z hz hz₀ => hExterior hz.2 (by
        have he : z = 0 := hz₀
        rw [he]
        exact mem_ball_self hr))
  · intro z hz
    by_cases hzK : z ∈ K
    · change K.piecewise g a z ∈ V
      rw [piecewise_eq_of_mem K _ _ hzK,hg z hzK]
      exact (F (scale ⟨z,hzK⟩)).property
    · change K.piecewise g a z ∈ V
      rw [piecewise_eq_of_notMem K _ _ hzK]
      exact hV (fun e => hzK (by rw [show z = 0 from e]; exact mem_closedBall_self hr.le))
  · intro z hz
    change K.piecewise g a z = _
    by_cases hzK : z ∈ K
    · rw [piecewise_eq_of_mem K _ _ hzK]
      exact hseam z (mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp hzK) hz.2))
    · exact piecewise_eq_of_notMem K _ _ hzK
  · intro z hz
    exact piecewise_eq_of_notMem K _ _
      (fun h => (not_le.mpr hz) (mem_closedBall_zero_iff.mp h))

end Poincare4D.H1.Handle.I5X
