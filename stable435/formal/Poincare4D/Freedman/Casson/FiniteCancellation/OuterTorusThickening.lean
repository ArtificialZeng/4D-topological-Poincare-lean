import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteOuterDiskRead
import Poincare4D.Freedman.Casson.FiniteCancellation.OuterBoundaryHalfPlane

/-! Enlarge the entire actual retained solid torus in the SAME cancelled
S3. Beyond its original normal rim, turn into the actual outer collar's
lateral boundary. This supplies room for a relative ambient compression. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonOuterShrink
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingCollar
open GlobalPlumbingBoundaryDefs Round7ActualUncutBoundary Round7FiniteOuterDiskRead
open Round7PageChartFromCoordinates

abbrev ThickNormal := closedBall (0 : Plane) (2*normalRadius)
abbrev ThickTorus := sphere (0 : Plane) 3 × ThickNormal

def radialBound (w : Plane) : ℝ := max normalRadius ‖w‖

private theorem radialBound_pos (w : Plane) : 0<radialBound w :=
  lt_of_lt_of_le (by norm_num [normalRadius]) (le_max_left _ _)

def foldedNormal (w : ThickNormal) : closedBall (0 : Plane) normalRadius :=
  ⟨(normalRadius/radialBound w) • (w:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num [normalRadius]) (radialBound_pos w).le)]
    exact (mul_le_mul_of_nonneg_left (le_max_right normalRadius ‖(w:Plane)‖)
      (div_nonneg (by norm_num [normalRadius]) (radialBound_pos w).le)).trans_eq
      (div_mul_cancel₀ _ (radialBound_pos w).ne'))⟩

def collarTime (w : ThickNormal) : unitInterval :=
  ⟨radialBound w-normalRadius,sub_nonneg.mpr (le_max_left _ _),by
    have hw := mem_closedBall_zero_iff.mp w.property
    have hm : radialBound w≤2*normalRadius := max_le (by norm_num [normalRadius]) hw
    norm_num [normalRadius] at hm ⊢
    linarith⟩

def thickParameters (p : ThickTorus) : OuterTorus × unitInterval :=
  ((p.1,foldedNormal p.2),collarTime p.2)

theorem continuous_thickParameters : Continuous thickParameters := by
  have hm : Continuous (fun p : ThickTorus=>radialBound p.2) :=
    continuous_const.max (continuous_subtype_val.comp continuous_snd).norm
  have hn : Continuous (fun p : ThickTorus=>foldedNormal p.2) :=
    ((continuous_const.div hm (fun p=>(radialBound_pos p.2).ne')).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact (continuous_fst.prodMk hn).prodMk ((hm.sub continuous_const).subtype_mk _)

theorem injective_thickParameters : Function.Injective thickParameters := by
  intro p q h
  have hz : p.1=q.1 := congrArg (fun a : OuterTorus × unitInterval=>a.1.1) h
  have ht := congrArg (fun a : OuterTorus × unitInterval=>(a.2:ℝ)) h
  change radialBound p.2-normalRadius=radialBound q.2-normalRadius at ht
  have hm : radialBound p.2=radialBound q.2 := by linarith
  have hw := congrArg (fun a : OuterTorus × unitInterval=>(a.1.2:Plane)) h
  change (normalRadius/radialBound p.2) • (p.2:Plane)=
    (normalRadius/radialBound q.2) • (q.2:Plane) at hw
  rw [hm] at hw
  exact Prod.ext hz (Subtype.ext ((smul_right_injective Plane
    (div_ne_zero (by norm_num [normalRadius]) (radialBound_pos q.2).ne')) hw))

private theorem thick_boundary (negative : Bool) (p : ThickTorus) :
    collar negative (thickParameters p)∈boundarySet negative := by
  apply (outsideInclusion_mem_iff negative _).mpr
  intro hg
  change ‖collarBase p.1 (collarTime p.2)‖<3 ∧ ‖(foldedNormal p.2:Plane)‖<normalRadius at hg
  by_cases hw : ‖(p.2:Plane)‖≤normalRadius
  · have ht : (collarTime p.2:ℝ)=0 := by
      change max normalRadius ‖(p.2:Plane)‖-normalRadius=0
      rw [max_eq_left hw,sub_self]
    rw [norm_collarBase,ht,sub_zero] at hg
    exact (lt_irrefl (3:ℝ)) hg.1
  · have hn : ‖(foldedNormal p.2:Plane)‖=normalRadius := by
      change ‖(normalRadius/radialBound p.2) • (p.2:Plane)‖=normalRadius
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num [normalRadius])
        (radialBound_pos p.2).le),radialBound,max_eq_right (le_of_not_ge hw)]
      exact div_mul_cancel₀ _ (ne_of_gt ((by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans (lt_of_not_ge hw)))
    have hh := hg.2
    rw [hn] at hh
    exact (lt_irrefl normalRadius) hh

def thickBoundary (negative : Bool) : C(ThickTorus,BoundarySpace negative) :=
  ⟨fun p=>⟨collar negative (thickParameters p),thick_boundary negative p⟩,
    ((isClosedEmbedding_collar negative).continuous.comp continuous_thickParameters).subtype_mk _⟩

private theorem thick_uncut (sign : Fin 1→Bool) (p : ThickTorus) :
    thickBoundary (sign 0) p∉range (closedTube (sign 0) (radius_protected sign)) := by
  rintro ⟨q,hq⟩
  apply ExplicitProtectedTube.tube_avoids_collar (sign 0)
    (q.1,Set.inclusion (closedBall_subset_closedBall (radius_protected sign).le) q.2)
  have he := congrArg (fun x : BoundarySpace (sign 0)=>(x:Space (sign 0))) hq
  exact ⟨thickParameters p,he.symm⟩

def thickUncut (sign : Fin 1→Bool) : C(ThickTorus,Uncut (sign 0) (radius_protected sign)) :=
  ⟨fun p=>⟨thickBoundary (sign 0) p,thick_uncut sign p⟩,
    (thickBoundary (sign 0)).continuous.subtype_mk _⟩

def thickOuter (sign : Fin 1→Bool) : C(ThickTorus,S3) :=
  (sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp (thickUncut sign)

theorem isClosedEmbedding_thickOuter (sign : Fin 1→Bool) : IsClosedEmbedding (thickOuter sign) := by
  apply (thickOuter sign).continuous.isClosedEmbedding
  intro p q h
  have he := (isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).injective h
  have hc := congrArg (fun x : Uncut (sign 0) (radius_protected sign)=>(x.val:Space (sign 0))) he
  exact injective_thickParameters ((isClosedEmbedding_collar (sign 0)).injective hc)

def originalInclusion (p : OuterTorus) : ThickTorus :=
  (p.1,Set.inclusion (closedBall_subset_closedBall (by norm_num [normalRadius])) p.2)

/-- Every parameter of the original CLOSED normal disk is retained. -/
theorem thickOuter_original (sign : Fin 1→Bool) (p : OuterTorus) :
    thickOuter sign (originalInclusion p)=finiteOuter sign p := by
  apply congrArg (sphereParent (sign 0) (radius_protected sign) (radius_pos sign))
  apply Subtype.ext
  apply Subtype.ext
  have hw := mem_closedBall_zero_iff.mp p.2.property
  have he : thickParameters (originalInclusion p)=(p,0) := by
    apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change (normalRadius/max normalRadius ‖(p.2:Plane)‖) • (p.2:Plane)=(p.2:Plane)
      rw [max_eq_left hw,div_self (by norm_num [normalRadius]),one_smul]
    · apply Subtype.ext
      change max normalRadius ‖(p.2:Plane)‖-normalRadius=0
      rw [max_eq_left hw,sub_self]
  change collar (sign 0) (thickParameters (originalInclusion p))=outerMark (sign 0) p
  rw [he,collar_zero]

end Poincare4D.CassonOuterShrink
