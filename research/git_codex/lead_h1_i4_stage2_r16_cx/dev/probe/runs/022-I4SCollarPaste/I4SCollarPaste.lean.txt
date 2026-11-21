import I4SCollarFilling
import I4SInteriorPush
import I5XCollarShellStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem sphere_ne_zero {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) : z ≠ 0 := by
  intro h
  have hnorm := mem_sphere_zero_iff_norm.mp hz
  simp [h] at hnorm

theorem inward_clock_lt {r : ℝ} (hr : 0 < r) {z : Disk 2} (hz : ‖z‖ < 1) :
    collarClock r z < 0 := by
  unfold collarClock
  have hn := norm_nonneg z
  exact mul_neg_of_pos_of_neg hr (div_neg_of_neg_of_pos (by nlinarith) (by positivity))

theorem inward_clock_le {r : ℝ} (hr : 0 < r) {z : Disk 2} (hz : ‖z‖ ≤ 1) :
    collarClock r z ≤ 0 := by
  rcases hz.lt_or_eq with h | h
  · exact (inward_clock_lt hr h).le
  · simp [collarClock, h]

/-- Keep the full annular read outside the chosen inner radius. The inner
filling takes values strictly in the tail and agrees at the seam. -/
theorem paste_closed_inner_disk {X O : Set (W U)} {a : Disk 2 → W U} {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (ha : ContinuousOn a ({0} : Set (Disk 2))ᶜ)
    (haO : ∀ z ≠ 0, a z ∈ O)
    (haX : ∀ z ≠ 0, ‖z‖ < 1 → a z ∈ interior X)
    (F : C(UnitDisk,↥(O ∩ interior X)))
    (hF : ∀ q : CollarSphere, (F (sphereIntoDisk q)).val = a (r • q.val)) :
    ∃ seed : Disk 2 → W U, Continuous seed ∧
      MapsTo seed (closedBall 0 1) O ∧ MapsTo seed (ball 0 1) (interior X) ∧
      EqOn seed a {z | r < ‖z‖} := by
  classical
  let K := closedBall (0 : Disk 2) r
  let scale : K → UnitDisk := fun z => ⟨r⁻¹ • z.val, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    simpa [inv_mul_cancel₀ hr.ne'] using
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.property) (inv_nonneg.mpr hr.le)⟩
  have scale_cont : Continuous (fun z : K => r⁻¹ • z.val) :=
    (continuous_const : Continuous (fun _ : K => r⁻¹)).smul
      (continuous_subtype_val : Continuous (fun z : K => z.val))
  have hscale : Continuous scale := scale_cont.subtype_mk _
  let g : Disk 2 → W U := fun z => if hz : z ∈ K then (F (scale ⟨z,hz⟩)).val else a z
  have hg (z : Disk 2) (hz : z ∈ K) : g z = (F (scale ⟨z,hz⟩)).val := dif_pos hz
  have hgc : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuous_subtype_val.comp F.continuous).comp hscale).congr
      (fun z => (hg z.val z.property).symm)
  have hseam (z : Disk 2) (hz : z ∈ sphere 0 r) : g z = a z := by
    let q : CollarSphere := ⟨r⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),
        mem_sphere_zero_iff_norm.mp hz,inv_mul_cancel₀ hr.ne'])⟩
    have he : scale ⟨z,sphere_subset_closedBall hz⟩ = sphereIntoDisk q := rfl
    rw [hg z (sphere_subset_closedBall hz), he, hF]
    change a (r • (r⁻¹ • z)) = a z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hK : IsClosed K := isClosed_closedBall
  have hout : closure Kᶜ ⊆ (ball (0 : Disk 2) r)ᶜ :=
    closure_minimal (compl_subset_compl.mpr ball_subset_closedBall) isOpen_ball.isClosed_compl
  have hwout {z : Disk 2} (hz : z ∉ K) : z ≠ 0 := fun h =>
    hz (h ▸ mem_closedBall_self hr.le)
  refine ⟨K.piecewise g a, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_univ.mp
    apply ContinuousOn.piecewise
    · intro z hz
      apply hseam
      rw [frontier_closedBall _ hr.ne'] at hz
      exact hz.2
    · rw [hK.closure_eq]
      exact hgc.mono inter_subset_right
    · exact ha.mono fun z hz he => hout hz.2 (he ▸ mem_ball_self hr)
  · intro z _
    by_cases hz : z ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hz,hg z hz]
      exact (F (scale ⟨z,hz⟩)).property.1
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact haO z (hwout hz)
  · intro z hz
    by_cases hzK : z ∈ K
    · rw [piecewise_eq_of_mem _ _ _ hzK,hg z hzK]
      exact (F (scale ⟨z,hzK⟩)).property.2
    · rw [piecewise_eq_of_notMem _ _ _ hzK]
      exact haX z (hwout hzK) (mem_ball_zero_iff.mp hz)
  · intro z hz
    exact piecewise_eq_of_notMem _ _ _ (fun h => (not_le.mpr hz) (mem_closedBall_zero_iff.mp h))

/-- Extend the inner circle by first following the radial read, then using
the given filling. Push off the frontier while fixing the inner circle. -/
theorem fill_inward_radius {X O : Set (W U)} (N : NeatFrontier U X) (hO : IsOpen O)
    {a : Disk 2 → W U} {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hr₁ : r < 1)
    (ha : ContinuousOn a ({0} : Set (Disk 2))ᶜ) (haO : ∀ z ≠ 0, a z ∈ O)
    (haLevel : ∀ z ≠ 0, N.ρ (a z) = N.c - collarClock d z)
    (F : C(UnitDisk,↥(O ∩ X))) (hF : ∀ q : CollarSphere, (F (sphereIntoDisk q)).val = a q.val) :
    ∃ G : C(UnitDisk,↥(O ∩ interior X)),
      ∀ q : CollarSphere, (G (sphereIntoDisk q)).val = a (r • q.val) := by
  let radius : unitInterval → ℝ := fun t => (1 - t.val) * r + t.val
  have hradius (t : unitInterval) : 0 < radius t ∧ radius t ≤ 1 := by
    have h₀ := t.property.1
    have h₁ := t.property.2
    have h := mul_le_mul_of_nonneg_right hr₁.le h₀
    have h' := mul_le_mul_of_nonneg_left hr₁.le (sub_nonneg.mpr h₁)
    change 0 < (1 - t.val) * r + t.val ∧ (1 - t.val) * r + t.val ≤ 1
    constructor <;> nlinarith
  let v : unitInterval × CollarSphere → Disk 2 := fun z => radius z.1 • z.2.val
  have hv : Continuous v := by
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)
  have hvn (z : unitInterval × CollarSphere) : ‖v z‖ = radius z.1 := by
    simp [v, norm_smul, abs_of_pos (hradius z.1).1, mem_sphere_zero_iff_norm.mp z.2.property]
  have hv₀ (z : unitInterval × CollarSphere) : v z ≠ 0 := by
    intro h
    have := hvn z
    rw [h, norm_zero] at this
    linarith [(hradius z.1).1]
  let J : C(unitInterval × CollarSphere,↥(O ∩ X)) :=
    ⟨fun z => ⟨a (v z), haO _ (hv₀ z), by
        rw [N.eq]
        change N.c ≤ N.ρ (a (v z))
        rw [haLevel _ (hv₀ z)]
        have hh := inward_clock_le hd (show ‖v z‖ ≤ 1 from (hvn z).trans_le (hradius z.1).2)
        linarith⟩, (ha.comp_continuous hv (fun z => hv₀ z)).subtype_mk _⟩
  let f₀ := J.comp (⟨fun q => (0,q),continuous_const.prodMk continuous_id⟩ :
    C(CollarSphere,unitInterval × CollarSphere))
  let H : f₀.Homotopy (F.comp sphereIntoDisk) := {
    toFun := J
    continuous_toFun := J.continuous
    map_zero_left := fun _ => rfl
    map_one_left := fun q => Subtype.ext (by
      change a (radius 1 • q.val) = (F (sphereIntoDisk q)).val
      rw [hF]
      simp [radius]) }
  obtain ⟨G₀,hG₀⟩ := fill_collar_sphere_of_homotopy
    (H.trans (diskBoundaryContraction F I5C.circleBase))
  have hmatch (q : CollarSphere) : (G₀ (sphereIntoDisk q)).val = a (r • q.val) := by
    have h : G₀ (sphereIntoDisk q) = f₀ q := hG₀ q
    rw [h]
    change a (radius 0 • q.val) = _
    simp [radius]
  let K := range (fun z : UnitDisk => (G₀ z).val)
  have hK : IsCompact K := isCompact_range (continuous_subtype_val.comp G₀.continuous)
  have hKO : K ⊆ O := by
    rintro _ ⟨z,rfl⟩
    exact (G₀ z).property.1
  have hKX : K ⊆ X := by
    rintro _ ⟨z,rfl⟩
    exact (G₀ z).property.2
  let margin : ℝ := - (d * ((r ^ 2 - 1) / (r ^ 2 + 1)))
  have hm (q : CollarSphere) : N.ρ (a (r • q.val)) = N.c + margin := by
    have hn : ‖r • q.val‖ = r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp q.property,mul_one]
    rw [haLevel _ (smul_ne_zero hr.ne' (sphere_ne_zero q.property))]
    simp [collarClock,hn,margin,sub_eq_add_neg]
  have hpos : 0 < margin := by
    dsimp [margin]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hd
      (div_neg_of_neg_of_pos (by nlinarith) (by positivity)))
  obtain ⟨push,hpush,hfix⟩ := compact_push_into_interior N hO hK hKX hKO hpos
  let qK : C(UnitDisk,K) :=
    ⟨fun z => ⟨(G₀ z).val, mem_range_self z⟩,
      (continuous_subtype_val.comp G₀.continuous).subtype_mk _⟩
  refine ⟨⟨fun z => ⟨push (qK z), hpush (qK z)⟩,
    (push.continuous.comp qK.continuous).subtype_mk _⟩, ?_⟩
  intro q
  change push (qK (sphereIntoDisk q)) = _
  rw [hfix]
  · exact hmatch q
  · change N.c + margin ≤ N.ρ ((G₀ (sphereIntoDisk q)).val)
    rw [hmatch,hm]

end Poincare4D.H1.Handle.I4S
