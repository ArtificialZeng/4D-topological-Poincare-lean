import JunctionAngularSectors
import JunctionEndpointCoords
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)

/-- A smooth map on an open source neighborhood gives a global native plane
which agrees on a compact closed ball. The clamp never leaves that neighborhood. -/
theorem local_plane_on (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) {W : Set ℂ}
    (hW : IsOpen W) (g : ℂ → Ambient) (hg : ContDiffOn ℝ ∞ g W)
    (x : ℂ) (hx : x ∈ W) (hs : g x ∈ φ.source) :
    ∃ r : ℝ, 0 < r ∧ ∃ e : ℂ → X, ContMDiff IPlane JFour ∞ e ∧
      ∀ y ∈ closedBall x r, e y = φ (g y) := by
  have hnhds : W ∩ g ⁻¹' φ.source ∈ 𝓝 x :=
    inter_mem (hW.mem_nhds hx)
      ((hg.contDiffAt (hW.mem_nhds hx)).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hr : 0 < ε/3 := by positivity
  let b : ContDiffBump x := ⟨ε/3,2*(ε/3),hr,by linarith⟩
  let lam : ℂ → ℂ := fun y => x+b y • (y-x)
  have hlam_eq : ∀ y ∈ closedBall x (ε/3), lam y = y := by
    intro y hy
    change x+b y • (y-x)=y
    rw [b.one_of_mem_closedBall hy,one_smul]
    abel
  have hlam_mem : ∀ y, lam y ∈ ball x ε := by
    intro y
    have hb : lam y ∈ ball x (2*(ε/3)) := by
      rw [mem_ball,dist_eq_norm]
      change ‖x+b y • (y-x)-x‖<2*(ε/3)
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg b.nonneg]
      by_cases hd : 2*(ε/3) ≤ dist y x
      · rw [b.zero_of_le_dist hd,zero_mul]; linarith
      · have hlt : ‖y-x‖<2*(ε/3) := by simpa [dist_eq_norm] using not_le.mp hd
        calc b y*‖y-x‖ ≤ 1*‖y-x‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
          _ < 2*(ε/3) := by linarith
    exact (ball_subset_ball (by linarith)) hb
  have hlam : ContDiff ℝ ∞ lam := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hglam : ContDiff ℝ ∞ (g ∘ lam) := hg.comp_contDiff hlam (fun y => (hball (hlam_mem y)).1)
  refine ⟨ε/3,hr,φ ∘ g ∘ lam,?_,?_⟩
  · intro y
    have hp : g (lam y) ∈ φ.source := (hball (hlam_mem y)).2
    exact (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)).comp y
      hglam.contMDiff.contMDiffAt
  · intro y hy
    change φ (g (lam y)) = φ (g y)
    rw [hlam_eq y hy]

/-- At every closed half-circle angle one smooth angular formula agrees with
the actual junction blend for nonnegative radius. -/
theorem angular_formula (negative j : Bool) (A : ℝ) (hA : A ∈ Icc (0:ℝ) Real.pi) :
    ∃ (O : Set ℝ) (wgt : ℝ → ℝ), IsOpen O ∧ A ∈ O ∧ ContDiffOn ℝ ∞ wgt O ∧
      ∀ (R B : ℝ) (ζ : ℂ), 0 ≤ R → B ∈ O → |ζ.re|<1/16 →
        blowPolar negative j wgt (⟨R,B⟩,ζ) = jPolarC negative j (blowSource j (⟨R,B⟩,ζ)) := by
  rcases closed_angles_covered hA with h | h | h
  · exact ⟨localAngles,fun _ => 0,isOpen_localAngles,h,contDiffOn_const,local_sector_agree negative j⟩
  · exact ⟨middleAngles,middleWeight,isOpen_middleAngles,h,contDiffOn_middleWeight,middle_sector_agree negative j⟩
  · exact ⟨outsideAngles,fun _ => 1,isOpen_outsideAngles,h,contDiffOn_const,
      fun R B ζ hR hB _ => outside_sector_agree negative j R B ζ hR hB⟩

/-- One native global plane covers all fixed-phase blow-up points in an open
neighborhood of one radius-zero angle. Its source portion is a compact ball. -/
theorem angular_local_plane (T : LevelTree) (w : Vertex T 2) (j : Bool)
    (A : ℝ) (hA : A ∈ Icc (0:ℝ) Real.pi) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (U : Set (ℂ × ℂ)) (e : ℂ → ieSet T (T.children 1 w).1) (K : Set ℂ),
      IsOpen U ∧ ((⟨0,A⟩:ℂ),0) ∈ U ∧ ContMDiff IPlane JFour ∞ e ∧ IsCompact K ∧
      ∀ p ∈ U, 0 ≤ p.1.re →
        (jPolarC (jNeg T w) j (blowSource j p)).2 = (Real.pi/2:ℂ) →
        ∀ hq : blowSource j p ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j),
          fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨blowSource j p,hq⟩ ∈ e '' K := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨O,wgt,hO,hAO,hwgt,hagree⟩ := angular_formula (jNeg T w) j A hA
  obtain ⟨V,W,ψ,hV,hv,hW,hw,hψ,hψ0,hlevel,hcover⟩ :=
    exists_blowPhase_graph_on (jNeg T w) j wgt hO hwgt A hAO
  let g : ℂ → ℂ × ℂ := fun z => blowSource j (z,ψ z)
  have hg : ContDiffOn ℝ ∞ g W :=
    (contDiff_blowSource j).comp_contDiffOn (contDiffOn_id.prodMk hψ)
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (junctionIndex T w j)
  have hgs : g ⟨0,A⟩ ∈ φ.source := by
    rw [lChartDiffeo_source]
    change blowSource j (⟨0,A⟩,ψ ⟨0,A⟩) ∈ _
    rw [hψ0,blowSource_zero]
    have he : endpointCoord j 0 = ((jTau j:ℂ),0) := by
      apply Prod.ext
      · apply Complex.ext <;> simp [endpointCoord]
      · rfl
    rw [←he]
    exact endpoint_mem T w j 0 (by norm_num) (mul_pos (by norm_num) (jEta_pos T w j))
  obtain ⟨r,hr,e,he,heq⟩ := local_plane_on _ φ hW g hg ⟨0,A⟩ hw hgs
  let U : Set (ℂ × ℂ) := V ∩ {p | p.1 ∈ ball (⟨0,A⟩:ℂ) r} ∩
    {p | p.1.im ∈ O} ∩ {p | |p.2.re|<1/16}
  have hU : IsOpen U := ((hV.inter (isOpen_ball.preimage continuous_fst)).inter
    (hO.preimage contDiff_im_fst.continuous)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd).abs continuous_const)
  have hu : ((⟨0,A⟩:ℂ),0) ∈ U := ⟨⟨⟨hv,mem_ball_self hr⟩,hAO⟩,by simp⟩
  refine ⟨U,e,closedBall (⟨0,A⟩:ℂ) r,hU,hu,he,isCompact_closedBall _ _,?_⟩
  intro p hp hR hphase hq
  have hag : blowPolar (jNeg T w) j wgt p = jPolarC (jNeg T w) j (blowSource j p) :=
    hagree p.1.re p.1.im p.2 hR hp.1.2 hp.2
  have hph : blowPhase (jNeg T w) j wgt p = (Real.pi/2:ℂ) := by
    unfold blowPhase
    rw [hag,hphase]
  obtain ⟨_,hψp⟩ := hcover p hp.1.1.1 hph
  refine ⟨p.1,ball_subset_closedBall hp.1.1.2,?_⟩
  rw [heq p.1 (ball_subset_closedBall hp.1.1.2)]
  change φ (blowSource j (p.1,ψ p.1)) = _
  rw [hψp]
  exact lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (junctionIndex T w j) (blowSource j p) hq

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.angular_local_plane
