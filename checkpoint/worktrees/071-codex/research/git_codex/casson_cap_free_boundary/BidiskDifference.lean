import Poincare4D.Freedman.Casson.FiniteCancellation.StandardMarkedBall
import ConeProductCoordinates
import DifferentialGeometry.Topology.LocalDegree.Product
import DifferentialGeometry.Topology.LocalDegree.SphereSuspension.RadialExtension
import Poincare4D.CircleDegreeWinding
import DifferentialGeometry.Topology.ClosedBall.NullhomotopyExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree

abbrev UnitDisk := closedBall (0 : ℂ) 1
abbrev BidiskBoundary := {p : UnitDisk × UnitDisk |
  ‖(p.1 : ℂ)‖ = 1 ∨ ‖(p.2 : ℂ)‖ = 1}

def bidiskBoundaryInclusion : C(BidiskBoundary,UnitDisk × UnitDisk) :=
  ⟨Subtype.val,continuous_subtype_val⟩

private def pairValue (p : UnitDisk × UnitDisk) : ℂ × ℂ := (p.1,p.2)

private theorem continuous_pairValue : Continuous pairValue :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The literal difference map of the two original disks. -/
def diskDifference (F G : C(UnitDisk,UnitDisk × UnitDisk)) :
    C(UnitDisk × UnitDisk,ℂ × ℂ) :=
  ⟨fun p => pairValue (F p.1) - pairValue (G p.2),
    (continuous_pairValue.comp (F.continuous.comp continuous_fst)).sub
      (continuous_pairValue.comp (G.continuous.comp continuous_snd))⟩

theorem diskDifference_ne_zero (F G : C(UnitDisk,UnitDisk × UnitDisk))
    (hd : Disjoint (range F) (range G)) (p : UnitDisk × UnitDisk) :
    diskDifference F G p ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  have hfg : F p.1 = G p.2 :=
    Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  exact disjoint_left.mp hd ⟨p.1,rfl⟩ ⟨p.2,hfg.symm⟩

/-- Straighten ONLY the parent disk in the boundary difference map. -/
def parentDifferenceInterpolation (F G : C(UnitDisk,UnitDisk × UnitDisk)) :
    C(I × BidiskBoundary,ℂ × ℂ) :=
  ⟨fun p => (1-(p.1 : ℝ)) • pairValue (F p.2.val.1) +
      (p.1 : ℝ) • ((p.2.val.1 : ℂ),0) - pairValue (G p.2.val.2),by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_pairValue.comp (F.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (((continuous_subtype_val.comp continuous_fst).comp
          (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)) |>.sub
      (continuous_pairValue.comp (G.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩

/-- Boundary nonvanishing is checked on both faces; no interior interpolation
nonvanishing is asserted. -/
theorem parentDifferenceInterpolation_ne_zero
    (F G : C(UnitDisk,UnitDisk × UnitDisk))
    (hFb : ∀ z : sphere (0 : ℂ) 1,
      F ⟨z,sphere_subset_closedBall z.property⟩ =
        (⟨z,sphere_subset_closedBall z.property⟩,⟨0,by simp⟩))
    (hFi : ∀ z, ‖((F z).2 : ℂ)‖ < 1)
    (hGi : ∀ w, ‖((G w).1 : ℂ)‖ < 1)
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (p : I × BidiskBoundary) : parentDifferenceInterpolation F G p ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  rcases p.2.property with hz | hw
  · let z : sphere (0 : ℂ) 1 := ⟨p.2.val.1,mem_sphere_zero_iff_norm.mpr hz⟩
    have hb := hFb z
    have hbase := congrArg Prod.fst hh
    change (1-(p.1 : ℝ)) • ((F p.2.val.1).1 : ℂ) +
      (p.1 : ℝ) • (p.2.val.1 : ℂ) = ((G p.2.val.2).1 : ℂ) at hbase
    have hFbase := congrArg (fun q : UnitDisk × UnitDisk => (q.1 : ℂ)) hb
    change ((F p.2.val.1).1 : ℂ) = (p.2.val.1 : ℂ) at hFbase
    rw [hFbase,←add_smul,sub_add_cancel,one_smul] at hbase
    exact (ne_of_lt (hGi p.2.val.2)) ((congrArg norm hbase).symm.trans hz)
  · let w : sphere (0 : ℂ) 1 := ⟨p.2.val.2,mem_sphere_zero_iff_norm.mpr hw⟩
    have hnormal := congrArg Prod.snd hh
    change (1-(p.1 : ℝ)) • ((F p.2.val.1).2 : ℂ) +
      (p.1 : ℝ) • (0 : ℂ) = ((G p.2.val.2).2 : ℂ) at hnormal
    rw [smul_zero,add_zero] at hnormal
    have hnorm : ‖(1-(p.1 : ℝ)) • ((F p.2.val.1).2 : ℂ)‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      calc
        _ ≤ ‖((F p.2.val.1).2 : ℂ)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])
        _ < 1 := hFi _
    rw [hnormal,hGb w] at hnorm
    exact (lt_irrefl 1) hnorm

/-- Remove the horizontal shear after the first boundary homotopy. -/
def shearDifferenceInterpolation (G : C(UnitDisk,UnitDisk × UnitDisk)) :
    C(I × BidiskBoundary,ℂ × ℂ) :=
  ⟨fun p => ((p.2.val.1 : ℂ) - (1-(p.1 : ℝ)) • ((G p.2.val.2).1 : ℂ),
    -((G p.2.val.2).2 : ℂ)),by fun_prop⟩

theorem shearDifferenceInterpolation_ne_zero
    (G : C(UnitDisk,UnitDisk × UnitDisk))
    (hGi : ∀ w, ‖((G w).1 : ℂ)‖ < 1)
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (p : I × BidiskBoundary) : shearDifferenceInterpolation G p ≠ 0 := by
  intro he
  rcases p.2.property with hz | hw
  · have hb := sub_eq_zero.mp (congrArg Prod.fst he)
    have hn : ‖(1-(p.1 : ℝ)) • ((G p.2.val.2).1 : ℂ)‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])).trans_lt (hGi _)
    rw [←hb,hz] at hn
    exact (lt_irrefl 1) hn
  · have hb := neg_eq_zero.mp (congrArg Prod.snd he)
    let w : sphere (0 : ℂ) 1 := ⟨p.2.val.2,mem_sphere_zero_iff_norm.mpr hw⟩
    have hn := hGb w
    rw [hb,norm_zero] at hn
    exact zero_ne_one hn


abbrev PuncturedPair := ({0}ᶜ : Set (ℂ × ℂ))

def conePair (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) (p : UnitDisk × UnitDisk) : ℂ × ℂ :=
  ((p.1 : ℂ),complexCone ρ p.2)

theorem continuous_conePair (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) :
    Continuous (conePair ρ) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((complexCone ρ).continuous.comp (continuous_subtype_val.comp continuous_snd))

theorem conePair_ne_zero (ρ : C(EuclideanSphere 1,EuclideanSphere 1))
    (p : BidiskBoundary) : conePair ρ p.val ≠ 0 := by
  intro he
  rcases p.property with h | h
  · have hz := congrArg Prod.fst he
    change (p.val.1 : ℂ) = 0 at hz
    rw [hz,norm_zero] at h
    exact zero_ne_one h
  · have hz := congrArg (fun q : ℂ × ℂ => ‖q.2‖) he
    change ‖complexCone ρ p.val.2‖ = ‖(0 : ℂ)‖ at hz
    rw [norm_zero] at hz
    rw [complexCone_norm,h] at hz
    exact one_ne_zero hz

private def coneDifferenceInterpolation (G : C(UnitDisk,UnitDisk × UnitDisk))
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) : C(I × BidiskBoundary,ℂ × ℂ) :=
  ⟨fun p => ((p.2.val.1 : ℂ), (1-(p.1 : ℝ)) • (-((G p.2.val.2).2 : ℂ)) +
    (p.1 : ℝ) • complexCone ρ p.2.val.2),by
      exact ((continuous_subtype_val.comp continuous_fst).comp
        (continuous_subtype_val.comp continuous_snd)).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((continuous_subtype_val.comp G.continuous.snd).comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).neg).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((complexCone ρ).continuous.comp ((continuous_subtype_val.comp continuous_snd).comp
              (continuous_subtype_val.comp continuous_snd)))))⟩

private theorem coneDifferenceInterpolation_ne_zero
    (G : C(UnitDisk,UnitDisk × UnitDisk)) (ρ : C(EuclideanSphere 1,EuclideanSphere 1))
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (hρ : ∀ w : sphere (0 : ℂ) 1,
      complexCone ρ w = -((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ))
    (p : I × BidiskBoundary) : coneDifferenceInterpolation G ρ p ≠ 0 := by
  intro he
  rcases p.2.property with hz | hw
  · have hb := congrArg Prod.fst he
    change (p.2.val.1 : ℂ) = 0 at hb
    rw [hb,norm_zero] at hz
    exact zero_ne_one hz
  · let w : sphere (0 : ℂ) 1 := ⟨p.2.val.2,mem_sphere_zero_iff_norm.mpr hw⟩
    have hh := congrArg Prod.snd he
    change (1-(p.1 : ℝ)) • (-((G p.2.val.2).2 : ℂ)) +
      (p.1 : ℝ) • complexCone ρ p.2.val.2 = 0 at hh
    rw [hρ w,←add_smul,sub_add_cancel,one_smul,neg_eq_zero] at hh
    have hn := hGb w
    rw [hh,norm_zero] at hn
    exact zero_ne_one hn

/-- The cone product boundary is genuinely nullhomotopic, obtained from the
original disjoint disks by three explicit nonzero boundary homotopies. -/
theorem conePair_nullhomotopic_of_disjoint_disks
    (F G : C(UnitDisk,UnitDisk × UnitDisk))
    (hFb : ∀ z : sphere (0 : ℂ) 1,
      F ⟨z,sphere_subset_closedBall z.property⟩ =
        (⟨z,sphere_subset_closedBall z.property⟩,⟨0,by simp⟩))
    (hFi : ∀ z, ‖((F z).2 : ℂ)‖ < 1)
    (hGi : ∀ w, ‖((G w).1 : ℂ)‖ < 1)
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (hd : Disjoint (range F) (range G))
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1))
    (hρ : ∀ w : sphere (0 : ℂ) 1,
      complexCone ρ w = -((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)) :
    (⟨fun p : BidiskBoundary => ⟨conePair ρ p.val,conePair_ne_zero ρ p⟩,
      ((continuous_conePair ρ).comp continuous_subtype_val).subtype_mk _⟩ :
        C(BidiskBoundary,PuncturedPair)).Nullhomotopic := by
  let φ : C(UnitDisk × UnitDisk,PuncturedPair) :=
    ⟨fun p => ⟨diskDifference F G p,diskDifference_ne_zero F G hd p⟩,
      (diskDifference F G).continuous.subtype_mk _⟩
  let f₀ := φ.comp bidiskBoundaryInclusion
  let f₁ : C(BidiskBoundary,PuncturedPair) :=
    ⟨fun p => ⟨parentDifferenceInterpolation F G (1,p),
      parentDifferenceInterpolation_ne_zero F G hFb hFi hGi hGb (1,p)⟩,
      ((parentDifferenceInterpolation F G).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let f₂ : C(BidiskBoundary,PuncturedPair) :=
    ⟨fun p => ⟨shearDifferenceInterpolation G (1,p),shearDifferenceInterpolation_ne_zero G hGi hGb (1,p)⟩,
      ((shearDifferenceInterpolation G).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let f₃ : C(BidiskBoundary,PuncturedPair) :=
    ⟨fun p => ⟨conePair ρ p.val,conePair_ne_zero ρ p⟩,
      ((continuous_conePair ρ).comp continuous_subtype_val).subtype_mk _⟩
  let H₁ : f₀.Homotopy f₁ := {
    toFun p := ⟨parentDifferenceInterpolation F G p,
      parentDifferenceInterpolation_ne_zero F G hFb hFi hGi hGb p⟩
    continuous_toFun := (parentDifferenceInterpolation F G).continuous.subtype_mk _
    map_zero_left := by intro p; apply Subtype.ext; simp [f₀,φ,parentDifferenceInterpolation,diskDifference,pairValue,bidiskBoundaryInclusion]
    map_one_left := fun _ => rfl }
  let H₂ : f₁.Homotopy f₂ := {
    toFun p := ⟨shearDifferenceInterpolation G p,shearDifferenceInterpolation_ne_zero G hGi hGb p⟩
    continuous_toFun := (shearDifferenceInterpolation G).continuous.subtype_mk _
    map_zero_left := by intro p; apply Subtype.ext; simp [f₁,parentDifferenceInterpolation,shearDifferenceInterpolation,pairValue]
    map_one_left := fun _ => rfl }
  let H₃ : f₂.Homotopy f₃ := {
    toFun p := ⟨coneDifferenceInterpolation G ρ p,coneDifferenceInterpolation_ne_zero G ρ hGb hρ p⟩
    continuous_toFun := (coneDifferenceInterpolation G ρ).continuous.subtype_mk _
    map_zero_left := by intro p; apply Subtype.ext; simp [f₂,coneDifferenceInterpolation,shearDifferenceInterpolation]
    map_one_left := by intro p; apply Subtype.ext; simp [f₃,coneDifferenceInterpolation,conePair] }
  let : ContractibleSpace UnitDisk := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  have hnφ : φ.Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic (UnitDisk × UnitDisk)).comp_right φ
  obtain ⟨c,hc⟩ := hnφ.comp_left bidiskBoundaryInclusion
  exact ⟨c,ContinuousMap.Homotopic.trans ⟨((H₁.trans H₂).trans H₃).symm⟩ hc⟩

end Poincare4D.CassonCapFreeBoundary
