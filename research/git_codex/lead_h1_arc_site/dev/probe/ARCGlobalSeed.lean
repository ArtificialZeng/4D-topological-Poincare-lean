import ARCSeedAxis
import ARCTransportStatements
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def coord : Disk 1 →L[ℝ] ℝ := EuclideanSpace.proj 0

private theorem coord_inj : Injective coord := by
  intro x y h
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

private theorem coord_left : coord left = -1 := by simp [coord, left]
private theorem coord_right : coord right = 1 := by simp [coord, right]

private theorem nonmixed_disk {X : Set (W U)} (A : ArcRequest X) :
    coreDom A.placement 1 = closedBall 0 1 ∧ attachArc A.placement 1 = sphere 0 1 := by
  cases h : A.placement with
  | interior => exact ⟨rfl, rfl⟩
  | half _ => exact ⟨rfl, rfl⟩
  | mixed s => exact (A.not_mixed s h).elim

private theorem unit_sphere : (sphere (0 : Disk 1) 1) = {left, right} := by
  ext x
  have hx : x = EuclideanSpace.single 0 (coord x) := by
    apply coord_inj
    simp [coord]
  have hn : ‖x‖ = |coord x| := by
    conv_lhs => rw [hx]
    rw [show (EuclideanSpace.single 0 (coord x) : Disk 1) =
      PiLp.single 2 0 (coord x) from rfl, PiLp.norm_single, Real.norm_eq_abs]
  rw [mem_sphere, dist_zero_right, hn, abs_eq (by norm_num : (0:ℝ) ≤ 1)]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr (coord_inj (h.trans coord_right.symm))
    · exact Or.inl (coord_inj (h.trans coord_left.symm))
  · rintro (rfl | rfl)
    · exact Or.inr coord_left
    · exact Or.inl coord_right

/-- Extend the actual negative collar axis to all of Disk 1. Its parameter is
speed(x₀+1) on a neighbourhood of the closed disk, including both endpoints. -/
theorem global_seed_of_request {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) : Nonempty (Seed N A) := by
  obtain ⟨R,hR,hends,ε,hε,⟨C⟩⟩ := request_endpoint_collars N A
  have hw : A.source ∈ R := hends (by simp)
  obtain ⟨γ,hγ0,hγs,hγlevel,hγinj,hγout,hγside⟩ :=
    collar_axis N C A.source hw (request_source_height N A)
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hsourceSt : A.source ∈ arcStratum U A.placement :=
    A.in_stratum ⟨0,A.path.source⟩
  have hsourceSup : A.source ∈ A.support := A.in_support ⟨0,A.path.source⟩
  have hγst : ∀ t ∈ Ioo (-ε) ε, γ t ∈ arcStratum U A.placement := by
    intro t ht
    cases hp : A.placement with
    | interior =>
      change γ t ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
      rw [hp] at hsourceSt
      change A.source ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P)) at hsourceSt
      rintro (hb | ht')
      · exact hsourceSt (Or.inl ((hγside t ht .bottom).mp hb))
      · exact hsourceSt (Or.inr ((hγside t ht .top).mp ht'))
    | half s =>
      rw [hp] at hsourceSt
      exact (hγside t ht s).mpr hsourceSt
    | mixed s => exact (A.not_mixed s hp).elim
  have hI : Ioo (-ε) ε ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds h0
  have hγc := (hγs.contMDiffAt hI).continuousAt
  have hsup : γ ⁻¹' A.support ∈ 𝓝 (0:ℝ) :=
    hγc.preimage_mem_nhds (A.open_support.mem_nhds (hγ0.symm ▸ hsourceSup))
  obtain ⟨δ,hδ,hδmap⟩ := Metric.mem_nhds_iff.mp (inter_mem hI hsup)
  let speed : ℝ := δ / 5
  have hspeed : 0 < speed := by dsimp [speed]; positivity
  let ψ : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let τ : Disk 1 → ℝ := fun x => speed * (ψ (coord x) * (coord x + 1))
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.mul ((ψ.contDiff.comp coord.contDiff).mul (coord.contDiff.add contDiff_const))
  have hτball (x : Disk 1) : τ x ∈ ball (0:ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero]
    by_cases hx : (3:ℝ) ≤ |coord x|
    · have hz : ψ (coord x) = 0 := ψ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
      simp [τ,hz,hδ]
    · have habs : |coord x + 1| ≤ 4 := by
        have h := abs_le.mp (le_of_lt (lt_of_not_ge hx))
        apply abs_le.mpr
        constructor <;> linarith [h.1,h.2]
      have hb : |ψ (coord x) * (coord x + 1)| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg ψ.nonneg]
        calc
          _ ≤ 1 * 4 := mul_le_mul ψ.le_one habs (abs_nonneg _) zero_le_one
          _ = 4 := one_mul _
      change |speed * (ψ (coord x) * (coord x + 1))| < δ
      rw [abs_mul,abs_of_pos hspeed]
      exact (mul_le_mul_of_nonneg_left hb hspeed.le).trans_lt (by dsimp [speed]; linarith)
  have hτI (x : Disk 1) : τ x ∈ Ioo (-ε) ε := (hδmap (hτball x)).1
  let f : Disk 1 → St A := fun x => ⟨γ (τ x),hγst _ (hτI x)⟩
  have hfs : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient f) := by
    intro x
    exact (hγs.contMDiffAt (isOpen_Ioo.mem_nhds (hτI x))).comp x hτs.contMDiff.contMDiffAt
  have haff (x : Disk 1) (hx : |coord x| ≤ 2) : τ x = speed * (coord x + 1) := by
    have hp : ψ (coord x) = 1 :=
      ψ.one_of_mem_closedBall (by simpa [mem_closedBall,Real.dist_eq] using hx)
    simp [τ,hp]
  obtain ⟨hdom,hatt⟩ := nonmixed_disk A
  have hcoord (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : |coord x| ≤ 1 := by
    have hn := mem_closedBall_zero_iff.mp (hdom ▸ hx)
    exact (show |coord x| ≤ ‖x‖ from PiLp.norm_apply_le x 0).trans hn
  have hleftdom : left ∈ coreDom A.placement 1 := by
    rw [hdom]
    exact sphere_subset_closedBall (unit_sphere ▸ (by simp : left ∈ ({left,right} : Set (Disk 1))))
  have hrightdom : right ∈ coreDom A.placement 1 := by
    rw [hdom]
    exact sphere_subset_closedBall (unit_sphere ▸ (by simp : right ∈ ({left,right} : Set (Disk 1))))
  have htleft : τ left = 0 := by
    rw [haff left ((hcoord left hleftdom).trans (by norm_num)),coord_left]
    ring
  have htright : τ right = 2*speed := by
    rw [haff right ((hcoord right hrightdom).trans (by norm_num)),coord_right]
    ring
  have hstart : (f left).val = A.source := by
    change γ (τ left) = _
    rw [htleft,hγ0]
  have hd (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      fderiv ℝ (N.ρ ∘ ambient f) x = (-speed) • coord := by
    let G : Disk 1 → ℝ := fun y => (N.c - speed) + (-speed) * coord y
    have hnb : coord ⁻¹' ball (0:ℝ) 2 ∈ 𝓝 x :=
      coord.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          simpa [mem_ball,Real.dist_eq] using (hcoord x hx).trans_lt (by norm_num : (1:ℝ)<2)))
    have he : (N.ρ ∘ ambient f) =ᶠ[𝓝 x] G := by
      filter_upwards [hnb] with y hy
      have hy' : |coord y| ≤ 2 := le_of_lt (by simpa [mem_ball,Real.dist_eq] using hy)
      change N.ρ (γ (τ y)) = G y
      rw [hγlevel _ (hτI y),haff y hy']
      dsimp [G]
      ring
    have hG : HasFDerivAt G ((-speed) • coord) x := by
      convert (coord.hasFDerivAt.const_smul (-speed)).const_add (N.c-speed) using 1
    exact he.fderiv_eq.trans hG.fderiv
  have hout (x : Disk 1) (hx : x ∈ coreDom A.placement 1) (hn : x ≠ left) :
      (f x).val ∉ X := by
    apply hγout
    refine ⟨?_,(hτI x).2⟩
    rw [haff x ((hcoord x hx).trans (by norm_num))]
    have hh : -1 < coord x := lt_of_le_of_ne (abs_le.mp (hcoord x hx)).1
      (fun he => hn (coord_inj (he.symm.trans coord_left.symm)))
    exact mul_pos hspeed (by linarith)
  have hsupp (x : Disk 1) : (f x).val ∈ A.support := (hδmap (hτball x)).2
  refine ⟨⟨f,hfs,?_,?_,hstart,?_,hout,?_,?_,?_⟩⟩
  · intro x hx y hy he
    have ht := hγinj (hτI x) (hτI y) (congrArg Subtype.val he)
    rw [haff x ((hcoord x hx).trans (by norm_num)),haff y ((hcoord y hy).trans (by norm_num))] at ht
    apply coord_inj
    nlinarith
  · intro x hx a b he
    have hchain := mfderiv_comp (I := 𝓘(ℝ,Disk 1)) (I' := nativeModel) (I'' := 𝓘(ℝ))
      x (N.smooth.contMDiffAt.mdifferentiableAt (by simp))
        (hfs.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,hd x hx] at hchain
    have hab := congrArg (mfderiv nativeModel 𝓘(ℝ) N.ρ (ambient f x)) he
    have ha' := DFunLike.congr_fun hchain a
    have hb' := DFunLike.congr_fun hchain b
    change (-speed) * coord a = _ at ha'
    change (-speed) * coord b = _ at hb'
    have h := ha'.trans (hab.trans hb'.symm)
    apply coord_inj
    nlinarith
  · rw [hatt,unit_sphere]
    ext w
    simp [ambient,hstart]
  · rintro _ ⟨x,hx,rfl⟩
    exact hsupp x
  · change 0 < fderiv ℝ (N.ρ ∘ ambient f) left left
    rw [hd left hleftdom,smul_apply,coord_left]
    simpa using hspeed
  · refine ⟨hsupp right,hout right hrightdom ?_⟩
    intro he
    have h := congrArg coord he
    rw [coord_right,coord_left] at h
    norm_num at h
end Poincare4D.H1.Handle.H1I2.ARCTransport
