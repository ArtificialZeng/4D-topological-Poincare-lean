import Poincare4D.CutFacePlanarChart
import Poincare4D.CutSeamRadialCoordinates
import Poincare4D.CutSeamNormalCoordinates
import Poincare4D.CocoreHemisphereChart
import Poincare4D.BoundaryPeriodicFamily

/-! Genuine three-dimensional seam charts from the actual planar inverse,
the global radial coordinates, and a full short normal-phase window.
Every original transverse parameter is retained. Equality with the original
cut-tube germ is a separate geometric comparison, not an input here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamSpatialChart
open Set Metric Topology
open GlobalSelfPlumbing BoundaryPeriodicOutside BoundaryPhaseCoordinates

abbrev Spatial := (ℝ × ℝ) × ℝ

def phaseShift (negative b : Bool) (p : ℝ × ℝ) : ℝ :=
  CocoreSphereChart.centerSign b * BoundaryPeriodicLocal.epsilon negative *
    (1-2*smoothstep p.1)*p.2/2

theorem phaseShift_midpoint (negative b : Bool) (u : ℝ) :
    phaseShift negative b (1/2,u) = 0 := by
  norm_num [phaseShift, smoothstep]

/-- The actual phase adjustment is a global triangular homeomorphism. -/
def phaseShear (negative b : Bool) (v₀ : ℝ) : Spatial ≃ₜ Spatial where
  toFun p := (p.1,p.2+phaseShift negative b p.1-v₀)
  invFun p := (p.1,p.2-phaseShift negative b p.1+v₀)
  left_inv p := by
    apply Prod.ext
    · rfl
    · simp only
      ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · simp only
      ring
  continuous_toFun := by unfold phaseShift smoothstep; fun_prop
  continuous_invFun := by unfold phaseShift smoothstep; fun_prop

def planarDomain (u₀ : ℝ) : Set (ℝ × ℝ) :=
  (CutFacePlanarChart.localChart u₀).source ∩
    (fun p => gamma p.1 p.2) ⁻¹' CutSeamRadialCoordinates.source

theorem isOpen_planarDomain (u₀ : ℝ) : IsOpen (planarDomain u₀) :=
  (CutFacePlanarChart.localChart u₀).open_source.inter
    (CutSeamRadialCoordinates.isOpen_source.preimage continuous_gamma)

theorem gamma_midpoint_mem_radialSource (u : ℝ) :
    gamma (1/2) u ∈ CutSeamRadialCoordinates.source := by
  rw [CutFacePlanarChart.gamma_midpoint]
  constructor
  · simp
  · have h := Complex.abs_re_le_norm
      (1-Complex.I*(CocoreAttachmentChart.height u:Plane))
    have he : |(1-Complex.I*(CocoreAttachmentChart.height u:Plane)).re| = (1:ℝ) := by simp
    rw [he] at h
    exact (by norm_num : portRadius < (1:ℝ)).trans_le h

theorem center_mem_planarDomain (u₀ : ℝ) : (1/2,u₀) ∈ planarDomain u₀ :=
  ⟨CutFacePlanarChart.center_mem_localChart_source u₀,gamma_midpoint_mem_radialSource u₀⟩

def planarMap (u₀ : ℝ) : planarDomain u₀ → CutSeamRadialCoordinates.source :=
  fun p => ⟨gamma p.1.1 p.1.2,p.2.2⟩

theorem isOpenEmbedding_planarMap (u₀ : ℝ) : IsOpenEmbedding (planarMap u₀) := by
  have hi : IsOpenEmbedding
      (Set.inclusion inter_subset_left : planarDomain u₀ → (CutFacePlanarChart.localChart u₀).source) :=
    .of_comp _ (CutFacePlanarChart.localChart u₀).open_source.isOpenEmbedding_subtypeVal
      (isOpen_planarDomain u₀).isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding (fun p : planarDomain u₀ => gamma p.1.1 p.1.2) :=
    (CutFacePlanarChart.isOpenEmbedding_localChart u₀).comp hi
  exact .of_comp _ CutSeamRadialCoordinates.isOpen_source.isOpenEmbedding_subtypeVal hg

def radialMap (u₀ : ℝ) : planarDomain u₀ → CutSeamRadialCoordinates.Target :=
  CutSeamRadialCoordinates.homeomorph ∘ planarMap u₀

theorem isOpenEmbedding_radialMap (u₀ : ℝ) : IsOpenEmbedding (radialMap u₀) :=
  CutSeamRadialCoordinates.homeomorph.isOpenEmbedding.comp (isOpenEmbedding_planarMap u₀)

def source (negative b : Bool) (u₀ v₀ : ℝ) : Set Spatial :=
  phaseShear negative b v₀ ⁻¹' (planarDomain u₀ ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_source (negative b : Bool) (u₀ v₀ : ℝ) : IsOpen (source negative b u₀ v₀) :=
  ((isOpen_planarDomain u₀).prod isOpen_Ioo).preimage (phaseShear negative b v₀).continuous

theorem center_mem_source (negative b : Bool) (u₀ v₀ : ℝ) :
    ((1/2,u₀),v₀) ∈ source negative b u₀ v₀ := by
  refine ⟨center_mem_planarDomain u₀,?_⟩
  change v₀+phaseShift negative b (1/2,u₀)-v₀ ∈ Ioo (-Real.pi) Real.pi
  rw [phaseShift_midpoint]
  simpa using (show (0:ℝ) ∈ Ioo (-Real.pi) Real.pi from
    ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩)

def sourceHomeomorph (negative b : Bool) (u₀ v₀ : ℝ) :
    source negative b u₀ v₀ ≃ₜ (planarDomain u₀ × AngleWindow) :=
  ((phaseShear negative b v₀).sets rfl).trans (Homeomorph.Set.prod _ _)

def productCoordinates (negative b : Bool) (u₀ v₀ : ℝ) :
    source negative b u₀ v₀ → ℝ × (Ioi portRadius × AngleWindow) :=
  Homeomorph.prodAssoc ℝ (Ioi portRadius) AngleWindow ∘
    Prod.map (radialMap u₀) id ∘ sourceHomeomorph negative b u₀ v₀

theorem isOpenEmbedding_productCoordinates (negative b : Bool) (u₀ v₀ : ℝ) :
    IsOpenEmbedding (productCoordinates negative b u₀ v₀) :=
  (Homeomorph.prodAssoc ℝ (Ioi portRadius) AngleWindow).isOpenEmbedding.comp
    (((isOpenEmbedding_radialMap u₀).prodMap IsOpenEmbedding.id).comp
      (sourceHomeomorph negative b u₀ v₀).isOpenEmbedding)

def coordinates (negative b : Bool) (u₀ v₀ : ℝ) :
    source negative b u₀ v₀ → ℝ × Plane :=
  CutSeamNormalCoordinates.spatialWindow (Real.pi/2+v₀) ∘
    productCoordinates negative b u₀ v₀

theorem isOpenEmbedding_coordinates (negative b : Bool) (u₀ v₀ : ℝ) :
    IsOpenEmbedding (coordinates negative b u₀ v₀) :=
  (CutSeamNormalCoordinates.isOpenEmbedding_spatialWindow (Real.pi/2+v₀)).comp
    (isOpenEmbedding_productCoordinates negative b u₀ v₀)

/-- The complete actual formula; neither normal radius nor phase is frozen
at its value on the middle face. -/
theorem coordinates_formula (negative b : Bool) (u₀ v₀ : ℝ)
    (p : source negative b u₀ v₀) :
    coordinates negative b u₀ v₀ p =
      (CutSeamRadialCoordinates.slope (gamma p.1.1.1 p.1.1.2),
        (normalRadius / CutSeamRadialCoordinates.longLength
          (CutSeamRadialCoordinates.slope (gamma p.1.1.1 p.1.1.2))
          ‖1-gamma p.1.1.1 p.1.1.2‖) •
          (Circle.exp (Real.pi/2+phaseShift negative b p.1.1+p.1.2):Plane)) := by
  change (_, (normalRadius / _) •
    (Circle.exp ((Real.pi/2+v₀)+(p.1.2+phaseShift negative b p.1.1-v₀)):Plane)) = _
  have he : (Real.pi/2+v₀)+(p.1.2+phaseShift negative b p.1.1-v₀) =
      Real.pi/2+phaseShift negative b p.1.1+p.1.2 := by ring
  rw [he]
  rfl

theorem slope_midpoint (u : ℝ) :
    CutSeamRadialCoordinates.slope (gamma (1/2) u) = CocoreAttachmentChart.height u := by
  rw [CutFacePlanarChart.gamma_midpoint]
  simp [CutSeamRadialCoordinates.slope]

theorem longLength_midpoint (u : ℝ) :
    CutSeamRadialCoordinates.longLength
      (CutSeamRadialCoordinates.slope (gamma (1/2) u)) ‖1-gamma (1/2) u‖ = 1 := by
  have hn := CutSeamRadialCoordinates.norm_eq_realFactor
    ⟨gamma (1/2) u,gamma_midpoint_mem_radialSource u⟩
  change ‖1-gamma (1/2) u‖ =
    (1-(gamma (1/2) u).re)*CutSeamRadialCoordinates.radialNorm
      (CutSeamRadialCoordinates.slope (gamma (1/2) u)) at hn
  have hre : (gamma (1/2) u).re = 0 := by rw [CutFacePlanarChart.gamma_midpoint]; simp
  rw [hre,sub_zero,one_mul] at hn
  rw [hn]
  unfold CutSeamRadialCoordinates.longLength
  rw [mul_div_cancel_right₀ _
    (CutSeamRadialCoordinates.radialNorm_sub_portRadius_pos _).ne']
  ring

theorem coordinates_center (negative b : Bool) (u₀ v₀ : ℝ) :
    coordinates negative b u₀ v₀ ⟨((1/2,u₀),v₀),center_mem_source negative b u₀ v₀⟩ =
      (CocoreAttachmentChart.height u₀,
        normalRadius • (Circle.exp (Real.pi/2+v₀):Plane)) := by
  rw [coordinates_formula]
  simp only [slope_midpoint,phaseShift_midpoint,add_zero]
  rw [show CutSeamRadialCoordinates.longLength (CocoreAttachmentChart.height u₀)
      ‖1-gamma (1/2) u₀‖ = 1 from by simpa only [slope_midpoint] using longLength_midpoint u₀]
  simp only [div_one]

def chartMap (negative b : Bool) (u₀ v₀ : ℝ) :
    source negative b u₀ v₀ → CocoreSphereChart.S3 :=
  CocoreSphereChart.chart negative b ∘ coordinates negative b u₀ v₀

theorem isOpenEmbedding_chartMap (negative b : Bool) (u₀ v₀ : ℝ) :
    IsOpenEmbedding (chartMap negative b u₀ v₀) :=
  (CocoreSphereChart.isOpenEmbedding_chart negative b).comp
    (isOpenEmbedding_coordinates negative b u₀ v₀)

theorem chartMap_formula (negative b : Bool) (u₀ v₀ : ℝ)
    (p : source negative b u₀ v₀) :
    chartMap negative b u₀ v₀ p = CocoreSphereChart.chart negative b
      (CutSeamRadialCoordinates.slope (gamma p.1.1.1 p.1.1.2),
        (normalRadius / CutSeamRadialCoordinates.longLength
          (CutSeamRadialCoordinates.slope (gamma p.1.1.1 p.1.1.2))
          ‖1-gamma p.1.1.1 p.1.1.2‖) •
          (Circle.exp (Real.pi/2+phaseShift negative b p.1.1+p.1.2):Plane)) := by
  exact congrArg (CocoreSphereChart.chart negative b) (coordinates_formula negative b u₀ v₀ p)

theorem chartMap_center (negative b : Bool) (u₀ v₀ : ℝ) :
    chartMap negative b u₀ v₀ ⟨((1/2,u₀),v₀),center_mem_source negative b u₀ v₀⟩ =
      CocoreSphereChart.chart negative b (CocoreAttachmentChart.height u₀,
        normalRadius • (Circle.exp (Real.pi/2+v₀):Plane)) :=
  congrArg (CocoreSphereChart.chart negative b) (coordinates_center negative b u₀ v₀)

/-- At each original closed transverse-disk parameter the central point is
the same actual endpoint on the same sphere, not a newly chosen foot. -/
theorem chartMap_center_tubeCutDisk (negative b : Bool)
    (w : closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    chartMap negative b (w:Plane).re (w:Plane).im
      ⟨((1/2,(w:Plane).re),(w:Plane).im),
        center_mem_source negative b (w:Plane).re (w:Plane).im⟩ =
      CutParentCocore.sphereCocore negative b (ActualParentKirbyBridge.tubeCutDisk negative w) := by
  rw [chartMap_center,← CocoreSphereChart.chart_restrict_cocore]
  apply congrArg (CocoreSphereChart.chart negative b)
  apply Prod.ext
  · exact (CocoreAttachmentChart.tubeCutDisk_height negative w).symm
  · exact (ActualParentKirbyBridge.tubeCutDisk_normal negative w).symm

end Poincare4D.CutSeamSpatialChart
