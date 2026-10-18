import Poincare4D.Freedman.Casson.FiniteCancellation.ActualNormalNeighborhood

/-! Actual two-dimensional normal coordinates, independent of longitude.
They will read the ENTIRE shrunken marked solid torus in the disk chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

private def mobiusPlane (z : Plane) : Plane := outerMobius z.re z.im
private theorem continuous_mobiusPlane : Continuous mobiusPlane :=
  continuous_outerMobius.comp (Complex.continuous_re.prodMk Complex.continuous_im)
private def parameterRegion (r : ℝ) : Set Plane := {z | |z.re|<1/16 ∧ z.im∈normalTimeRegion r}
private theorem isOpen_parameterRegion (r : ℝ) : IsOpen (parameterRegion r) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_normalTimeRegion r).preimage Complex.continuous_im)
private theorem zero_mem_parameterRegion {r : ℝ} (hr : 0<r) : (0:Plane)∈parameterRegion r := by
  change |(0:ℝ)|<1/16 ∧ |(0:ℝ)|<1/2 ∧ |2*Real.arctan 0|<r/2
  simp only [Real.arctan_zero,mul_zero,abs_zero]
  exact ⟨by norm_num,by norm_num,half_pos hr⟩
private theorem injOn_mobiusPlane (r : ℝ) : InjOn mobiusPlane (parameterRegion r) := by
  intro z hz w hw he
  have ha : |z.im|<1 := hz.2.1.trans (by norm_num)
  have hb : |w.im|<1 := hw.2.1.trans (by norm_num)
  have hh:=outerMobius_injective ha hb he
  exact Complex.ext hh.1 hh.2

/-- The inverse normal-coordinate map is CONSTRUCTED on a whole closed
normal disk. Both coordinates depend only on w, not on longitude. -/
theorem exists_outerNormalCoordinates_in {r : ℝ} (hr : 0<r) (V : Set Plane)
    (hV : IsOpen V) (h0V : (0:Plane)∈V) :
    ∃(k:ℝ), 0<k ∧ k≤1 ∧ ∃C : C(closedBall (0:Plane) normalRadius,Plane),
      Function.Injective C ∧ C ⟨0,by norm_num [normalRadius]⟩=0 ∧
      (∀w,C w∈V) ∧ ∀w, |(C w).re|<1/16 ∧ (C w).im∈normalTimeRegion r ∧
        outerMobius (C w).re (C w).im=(k/normalRadius) • (w:Plane) := by
  obtain ⟨b,hb,hbU⟩:=Metric.isOpen_iff.mp ((isOpen_parameterRegion r).inter hV) 0 ⟨zero_mem_parameterRegion hr,h0V⟩
  have hbhalf : 0<b/2 := half_pos hb
  have hclosedV : closedBall (0:Plane) (b/2)⊆parameterRegion r∩V := by
    intro z hz
    apply hbU
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))
  have hclosed : closedBall (0:Plane) (b/2)⊆parameterRegion r := fun _ h=>(hclosedV h).1
  let F : C(closedBall (0:Plane) (b/2),Plane) :=
    ⟨fun z=>mobiusPlane z,(continuous_mobiusPlane.comp continuous_subtype_val)⟩
  have hF : IsClosedEmbedding F := F.continuous.isClosedEmbedding (by
    intro z w he
    exact Subtype.ext (injOn_mobiusPlane r (hclosed z.property) (hclosed w.property) he))
  let V := mobiusPlane '' ball (0:Plane) (b/2)
  have hV : IsOpen V := invariance_of_domain_isOpen_image isOpen_ball
    continuous_mobiusPlane.continuousOn ((injOn_mobiusPlane r).mono (ball_subset_closedBall.trans hclosed))
  have h0V : (0:Plane)∈V := ⟨0,mem_ball_self hbhalf,by simp [mobiusPlane,outerMobius]⟩
  have hVF : V⊆range F := by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨⟨x,ball_subset_closedBall hx⟩,rfl⟩
  obtain ⟨e,he,heV⟩:=Metric.isOpen_iff.mp hV 0 h0V
  have hρ : 0<e/2 := half_pos he
  have hρF : closedBall (0:Plane) (e/2)⊆range F := by
    intro z hz
    exact hVF (heV (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith))))
  let E := hF.isEmbedding.toHomeomorph
  let inv : C(closedBall (0:Plane) (e/2),closedBall (0:Plane) (b/2)) :=
    ⟨fun z=>E.symm ⟨z,hρF z.property⟩,E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hinv (z : closedBall (0:Plane) (e/2)) : mobiusPlane (inv z)=z := by
    exact congrArg Subtype.val (E.apply_symm_apply ⟨z,hρF z.property⟩)
  let k := min (1/2:ℝ) (e/4)
  have hk : 0<k := lt_min (by norm_num) (by linarith)
  have hk1 : k≤1 := (min_le_left _ _).trans (by norm_num)
  have hkρ : k≤e/2 := (min_le_right _ _).trans (by linarith)
  have hr0 : 0<normalRadius := by norm_num [normalRadius]
  let Q : C(closedBall (0:Plane) normalRadius,closedBall (0:Plane) (e/2)) :=
    ⟨fun w=>⟨(k/normalRadius) • (w:Plane),mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (div_pos hk hr0).le]
      calc
        k/normalRadius*‖(w:Plane)‖≤k/normalRadius*normalRadius :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property) (div_pos hk hr0).le
        _ = k := div_mul_cancel₀ _ hr0.ne'
        _ ≤ e/2 := hkρ)⟩,
      ((continuous_subtype_val.const_smul (k/normalRadius)).subtype_mk _)⟩
  let C : C(closedBall (0:Plane) normalRadius,Plane) :=
    ⟨fun w=>(inv (Q w):Plane),continuous_subtype_val.comp (inv.continuous.comp Q.continuous)⟩
  have hC (w : closedBall (0:Plane) normalRadius) :
      C w∈parameterRegion r ∧ mobiusPlane (C w)=(k/normalRadius) • (w:Plane) :=
    ⟨hclosed (inv (Q w)).property,hinv (Q w)⟩
  refine ⟨k,hk,hk1,C,?_,?_,(fun w=>(hclosedV (inv (Q w)).property).2),?_⟩
  · intro z w heq
    apply Subtype.ext
    apply smul_right_injective Plane (div_pos hk hr0).ne'
    change (k/normalRadius) • (z:Plane)=(k/normalRadius) • (w:Plane)
    rw [←(hC z).2,←(hC w).2,heq]
  · apply injOn_mobiusPlane r (hC _).1 (zero_mem_parameterRegion hr)
    have h0 : mobiusPlane 0=0 := by simp [mobiusPlane,outerMobius]
    rw [h0]
    simpa only [smul_zero] using (hC ⟨0,by norm_num [normalRadius]⟩).2
  · intro w
    exact ⟨(hC w).1.1,(hC w).1.2,(hC w).2⟩

/-- The unrestricted choice is the special case V = univ. -/
theorem exists_outerNormalCoordinates {r : ℝ} (hr : 0<r) :
    ∃(k:ℝ), 0<k ∧ k≤1 ∧ ∃C : C(closedBall (0:Plane) normalRadius,Plane),
      Function.Injective C ∧ C ⟨0,by norm_num [normalRadius]⟩=0 ∧
      ∀w, |(C w).re|<1/16 ∧ (C w).im∈normalTimeRegion r ∧
        outerMobius (C w).re (C w).im=(k/normalRadius) • (w:Plane) := by
  obtain ⟨k,hk,hk1,C,hi,h0,_,hC⟩:=exists_outerNormalCoordinates_in hr univ isOpen_univ (mem_univ 0)
  exact ⟨k,hk,hk1,C,hi,h0,hC⟩

end Poincare4D.CassonNormalProduct
