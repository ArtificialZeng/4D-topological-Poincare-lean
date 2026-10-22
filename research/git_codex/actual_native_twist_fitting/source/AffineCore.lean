import FittingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistFitting
open ActualBoundaryTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist

def offset (τ : ℝ) : Four := ![τ,0,0,0]
@[simp] theorem affine_zero (τ : ℝ) (x : Four) : affine τ 0 x=ActualNativeTwistRoom.center := by ext i; fin_cases i <;> simp [affine,ActualNativeTwistRoom.center]
theorem affine_eq (τ ε : ℝ) (x : Four) :
    affine τ ε x=ActualNativeTwistRoom.center+ε • (x-offset τ) := by
  ext i; fin_cases i <;> simp [affine,ActualNativeTwistRoom.center,offset,Matrix.vecHead,Matrix.vecTail]
@[fun_prop] theorem affine_smooth (τ ε : ℝ) : ContDiff ℝ ∞ (affine τ ε) := by
  rw [show affine τ ε=(fun x=>ActualNativeTwistRoom.center+ε • (x-offset τ)) by funext x; exact affine_eq τ ε x]
  fun_prop
@[fun_prop] theorem baseline_smooth : ContDiff ℝ ∞ straightBaseline := by
  apply contDiff_pi.mpr
  intro i; fin_cases i <;> simp [straightBaseline] <;> fun_prop
@[fun_prop] theorem patch_smooth (sg : Bool) : ContDiff ℝ ∞ (patch sg) := by
  cases sg <;> simp only [patch,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem affine_injective {τ ε : ℝ} (he : 0<ε) : Injective (affine τ ε) := by
  intro x y h
  rw [affine_eq,affine_eq] at h
  have hh : ε • (x-offset τ)=ε • (y-offset τ) := add_left_cancel h
  have hs : x-offset τ=y-offset τ := (smul_right_injective Four he.ne') hh
  exact sub_left_injective hs

def affineMap (τ ε : ℝ) : Four →ᵃ[ℝ] Four where
  toFun := affine τ ε
  linear := ε • LinearMap.id
  map_vadd' := by
    intro p v
    ext i; fin_cases i <;> simp [affine,smul_eq_mul] <;> ring

theorem affine_surjective {τ ε : ℝ} (he : 0<ε) : Surjective (affine τ ε) := by
  intro y
  refine ⟨offset τ+ε⁻¹ • (y-ActualNativeTwistRoom.center),?_⟩
  rw [affine_eq]
  simp [he.ne']
def affineEquiv (τ ε : ℝ) (he : 0<ε) : Four ≃ᵃ[ℝ] Four :=
  AffineEquiv.ofBijective (φ:=affineMap τ ε) ⟨affine_injective he,affine_surjective he⟩
@[simp] theorem affineEquiv_apply (τ ε : ℝ) (he : 0<ε) (x : Four) : affineEquiv τ ε he x=affine τ ε x := rfl

theorem affine_sheet {τ ε : ℝ} (he : 0<ε) (x : Four) : affine τ ε x∈sheet ↔ x∈sheet := by
  simp [affine,sheet,he.ne']
@[simp] theorem affine_baseline (τ ε : ℝ) (q : Plane) :
    affine τ ε (straightBaseline q)=![time τ ε q,0,ε*q.2,0] := by
  ext i; fin_cases i <;> simp [affine,straightBaseline,time]

theorem common_compact_fitting (τ : ℝ) (H : Set Four) (hH : IsOpen H)
    (hc : ActualNativeTwistRoom.center∈H) :
    ∃ ε : ℝ, 0<ε ∧ ∃ V : Set Plane, IsOpen V ∧ rectangle⊆V ∧
      ∀ q∈V, affine τ ε (straightBaseline q)∈H ∧ ∀ sg, affine τ ε (patch sg q)∈H := by
  have hk : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  let K : Set Four := straightBaseline '' rectangle ∪ patch false '' rectangle ∪ patch true '' rectangle
  have hK : IsCompact K := ((hk.image baseline_smooth.continuous).union
    (hk.image (patch_smooth false).continuous)).union (hk.image (patch_smooth true).continuous)
  have hD : Continuous (fun x : Four=>x-offset τ) := by fun_prop
  obtain ⟨M,hM⟩ := (hK.image hD).isBounded.subset_ball (0:Four)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hH.mem_nhds hc)
  let ε := d/(2*(|M|+1))
  have he : 0<ε := by dsimp [ε]; positivity
  have heq : ε*(|M|+1)=d/2 := by dsimp [ε]; field_simp <;> ring
  have hfit : ∀ x∈K, affine τ ε x∈H := by
    intro x hx
    have hxM := hM (mem_image_of_mem (fun x : Four=>x-offset τ) hx)
    have hn : ‖x-offset τ‖ < |M|+1 := by
      have : ‖x-offset τ‖<M := by simpa [Metric.mem_ball,dist_eq_norm] using hxM
      linarith [le_abs_self M]
    apply hball
    rw [Metric.mem_ball,affine_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have := mul_lt_mul_of_pos_left hn he
    linarith
  let V : Set Plane := (affine τ ε ∘ straightBaseline) ⁻¹' H ∩
    (affine τ ε ∘ patch false) ⁻¹' H ∩ (affine τ ε ∘ patch true) ⁻¹' H
  have hV : IsOpen V := ((hH.preimage ((affine_smooth τ ε).continuous.comp baseline_smooth.continuous)).inter
    (hH.preimage ((affine_smooth τ ε).continuous.comp (patch_smooth false).continuous))).inter
    (hH.preimage ((affine_smooth τ ε).continuous.comp (patch_smooth true).continuous))
  refine ⟨ε,he,V,hV,?_,?_⟩
  · intro q hq
    exact ⟨⟨hfit _ (Or.inl (Or.inl (mem_image_of_mem _ hq))),
      hfit _ (Or.inl (Or.inr (mem_image_of_mem _ hq)))⟩,
      hfit _ (Or.inr (mem_image_of_mem _ hq))⟩
  · intro q hq; refine ⟨hq.1.1,?_⟩; intro sg; cases sg; exact hq.1.2; exact hq.2
end Poincare4D.ActualNativeTwistFitting
