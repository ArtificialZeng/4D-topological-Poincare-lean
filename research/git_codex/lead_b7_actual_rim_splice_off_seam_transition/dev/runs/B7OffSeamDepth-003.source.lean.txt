import B7OffSeamChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (Stage GeometricTower RootTorus rootMark)
open GlobalSelfPlumbing (Ambient)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression
open B7Thinning B7BBranch B7Theorem42Actual
open B7RimGerm (graftPortSeam originalPortSeam graftPortSeam_childMark)
open SSLeafCrossing (crossingSrc_model)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)
variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))

/-- Every exposed parent point in the actual old host window bends to
strictly negative old depth. Depth zero would lie on the marked target
overlap, whose old preimage is the actual graft seam. -/
theorem exposed_parent_old_depth {q : Ambient} {τ : ℝ}
    (hq : q ∈ seamModel (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta C'.ε)
    (hσ : q.1.im ≤ 0)
    (hopen : ¬ (q.1.im = 0 ∧ ‖q.2‖ ≤ (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta))
    (hroom : C'.Γ q ∈ rootRoom h41 G pin a τ) :
    (oldCoordinates a τ (oldMap h41 G pin (C'.Γ q))).1.im < 0 := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let s := originalPortSeam Q 2 a
  let C := oldHost a
  let z := oldCoordinates a τ (oldMap h41 G pin (C'.Γ q))
  have hz := oldCoordinates_rep a τ hroom
  obtain ⟨p,hp⟩ := root_rep h41 G pin a C' hq hσ
  have hR : C.Γ z ∈ range (rootMap G (certifiedCollars Q)) := by
    refine ⟨p,?_⟩
    exact ((actualPlacement h41 G pin).readRoot p).symm.trans
      ((congrArg (oldMap h41 G pin) hp.symm).trans hz.2.symm)
  have hn := (old_root_crossing_sign G a hz.1 hR).1
  apply lt_of_le_of_ne hn
  intro hzero
  have hmod := (crossingSrc_model C τ hz.1).1
  obtain ⟨v,_,_,hv⟩ := C.seam z hmod hzero hz.1.2.1.le
  have hv' : C.Γ z = rootIn Q (rootAttach Q k v).val :=
    hv.trans (rootAttach_stage Q k v).symm
  have hx : C.Γ z ∈ range (rootMap G (certifiedCollars Q)) ∩ oldAttach Q k :=
    ⟨hR,v,hv'.symm⟩
  have h := (thinnedRoot G (certifiedCollars Q)).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k
  change range (rootMap G (certifiedCollars Q)) ∩ oldAttach Q k = _ at h
  rw [h] at hx
  obtain ⟨t,ht⟩ := hx
  let e := markCount h41 G pin a
  let u : RootTorus (ChildTree h41 G pin a) := castTorus e.symm t
  let y := B7GraftSource.into Q (ChildTree h41 G pin) a 2 (rootMark (ChildTree h41 G pin a) 2 u)
  have hy : oldMap h41 G pin y = C.Γ z := by
    change (actualPlacement h41 G pin).I.into
      (B7GraftSource.into Q (ChildTree h41 G pin) a 2 (rootMark (ChildTree h41 G pin a) 2 u)) = _
    rw [(actualPlacement h41 G pin).child_mark a u]
    change hostAttach Q a (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a)
      (castTorus e (castTorus e.symm t))) = _
    rw [Row4Design.castTorus_symm e t]
    exact ht
  have hyq : y = C'.Γ q :=
    (actualPlacement h41 G pin).I.embedding.injective (hy.trans hz.2)
  have hseam : C'.Γ q ∈ seamLocus (OldSource h41 G pin) 3 := by
    refine mem_iUnion.mpr ⟨graftPortSeam Q (ChildTree h41 G pin) 2 a,?_,?_⟩
    · exact castTorus (B7RimGerm.graftPortSeam_count Q (ChildTree h41 G pin) 2 a).symm u
    · exact (graftPortSeam_childMark Q (ChildTree h41 G pin) 2 a u).trans hyq
  exact hopen (C'.off_seams q hq hseam)

/-- A genuine interval of outward rays remains in the same literal old
host window. At every positive level of that interval, the old depth is
strictly negative. -/
theorem exposed_ray_enters_old_crossing (τ θ : ℝ) :
    ∃ e > (0 : ℝ), ∀ d : ℝ, 0 < d → d < e →
      let q := B7RimGerm.rimPoint ((graftPortSeam Q (ChildTree h41 G pin) 2 a).delta+d) τ θ
      C'.Γ q ∈ rootRoom h41 G pin a τ ∧
        (oldCoordinates a τ (oldMap h41 G pin (C'.Γ q))).1.im < 0 := by
  let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
  let p := fun d : ℝ => B7RimGerm.rimPoint (delta+d) τ θ
  let D := Ioo (-C'.ε) C'.ε
  have hp : Continuous p := by
    change Continuous (fun d : ℝ => ((τ : ℂ), ((delta+d : ℝ) : ℂ) * (Circle.exp θ : ℂ)))
    fun_prop
  have hnorm (d : ℝ) (hd : d ∈ D) : ‖(p d).2‖ = delta+d := by
    apply SSRimCharts.norm_polar
    linarith [hd.1,C'.ε_lt]
  have hpm : MapsTo p D (seamModel delta C'.ε) := by
    intro d hd
    refine ⟨by simpa [p,B7RimGerm.rimPoint] using C'.ε_pos,?_,Or.inl (by simp [p,B7RimGerm.rimPoint])⟩
    rw [hnorm d hd]
    linarith [hd.2]
  have hf : ContinuousAt (C'.Γ ∘ p) 0 :=
    ((B7SectorSplice.gamma_continuousOn C').comp hp.continuousOn hpm 0
      ⟨neg_neg_of_pos C'.ε_pos,C'.ε_pos⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos C'.ε_pos,C'.ε_pos⟩)
  have h0 : C'.Γ (p 0) ∈ rootRoom h41 G pin a τ := by
    simpa [p,delta] using rootRoom_contains_rim h41 G pin a C' τ θ
  have hN : {d : ℝ | C'.Γ (p d) ∈ rootRoom h41 G pin a τ} ∈ 𝓝 (0 : ℝ) :=
    hf.eventually ((rootRoom_open h41 G pin a τ).mem_nhds h0)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨min e C'.ε,lt_min he C'.ε_pos,?_⟩
  intro d hd hde
  have hD : d ∈ D := ⟨by linarith [C'.ε_pos],hde.trans_le (min_le_right _ _)⟩
  have hr : C'.Γ (p d) ∈ rootRoom h41 G pin a τ := hball (by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hd]
    exact hde.trans_le (min_le_left _ _))
  refine ⟨hr,exposed_parent_old_depth h41 G pin a C' (hpm hD) (by simp [B7RimGerm.rimPoint]) ?_ hr⟩
  rintro ⟨_,hρ⟩
  rw [hnorm d hD] at hρ
  linarith

end Poincare4D.B7OffSeam
