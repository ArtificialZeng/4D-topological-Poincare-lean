import TwoLiftPathBridge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualIncomingNativeCutNextSpec
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- A literal path in the original real-angle/complex-cap parameter space. -/
def phaseParameterPath (a b : ℝ) (z : ℂ) : Path (a,z) (b,z) where
  toFun t := ((1-(t:ℝ))*a+(t:ℝ)*b,z)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The incoming native chart agrees pointwise with the ORIGINAL torus map. -/
theorem original_native_torus_point (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u w : Circle),
    (ieMarkedChart T v hT j).toPartialEquiv ((u:ℂ),(w:ℂ))=ieTor T v j (u,w) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j u w
  apply Subtype.ext
  apply Subtype.ext
  exact (incoming_marked_chart_unit T hT v j u w).trans (ieTor_val T v j (u,w)).symm

/-- A whole real-angle line over a unit cap point is the original torus
longitude, not a replacement torus in a different ambient space. -/
theorem jointCap_unit_longitude (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (d : ℂ→ieSet T v) (ε : ℝ) (β u : Circle),
    0<ε → ∀ t : ℝ,
      jointCap (ieMarkedChart T v hT j) d ε β (t,(u:ℂ))=
        ieTor T v j (u,β*Circle.exp t) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j d ε β u hε t
  rw [jointCap_plateau _ hε β d t (by simpa only [Circle.norm_coe,sub_self,abs_zero] using (by linarith : (0:ℝ)≤ε/4))]
  simpa only [Circle.coe_mul,Circle.coe_exp,phase] using
    original_native_torus_point T hT v j u (β*Circle.exp t)

/-- The exact 2*pi bridge between the two real lifts has null image, by the
ALREADY PROVED original w-generator nullity in the SAME ieSet. -/
theorem original_angular_bridge_null
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (d : ℂ→ieSet T v) (ε : ℝ) (β u : Circle),
      0<ε → ∀ α : ℝ,
      ∀ hJ : Continuous (jointCap (ieMarkedChart T v hT j) d ε β),
      ∃ h : jointCap (ieMarkedChart T v hT j) d ε β (α,(u:ℂ))=
          jointCap (ieMarkedChart T v hT j) d ε β (α-2*Real.pi,(u:ℂ)),
        Path.Homotopic (((phaseParameterPath α (α-2*Real.pi) (u:ℂ)).map hJ).cast rfl h)
          (Path.refl (jointCap (ieMarkedChart T v hT j) d ε β (α,(u:ℂ)))) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j d ε β u hε α hJ
  let J:=jointCap (ieMarkedChart T v hT j) d ε β
  let z:=ieTor T v j (u,β*Circle.exp α)
  have h0 : z=J (α,(u:ℂ)) := (jointCap_unit_longitude T hT v j d ε β u hε α).symm
  have h1 : z=J (α-2*Real.pi,(u:ℂ)) := by
    change ieTor T v j (u,β*Circle.exp α)=jointCap (ieMarkedChart T v hT j) d ε β (α-2*Real.pi,(u:ℂ))
    rw [jointCap_unit_longitude T hT v j d ε β u hε, Circle.exp_sub_two_pi]
  have he : ((phaseParameterPath α (α-2*Real.pi) (u:ℂ)).map hJ).cast h0 h1=
      DistinguishedTorus.linePath (ieTor T v j) u (β*Circle.exp α) 0 (-1) := by
    apply Path.ext
    funext t
    change jointCap (ieMarkedChart T v hT j) d ε β ((1-(t:ℝ))*α+(t:ℝ)*(α-2*Real.pi),(u:ℂ))=_
    rw [jointCap_unit_longitude T hT v j d ε β u hε]
    change ieTor T v j (u,β*Circle.exp ((1-(t:ℝ))*α+(t:ℝ)*(α-2*Real.pi)))=
      ieTor T v j (u*FiniteOuterTorusTwist.phaseCoordinate ((t:ℝ):loopCircle)^(0:ℤ),
        (β*Circle.exp α)*FiniteOuterTorusTwist.phaseCoordinate ((t:ℝ):loopCircle)^(-1:ℤ))
    rw [FiniteOuterTorusTwist.phaseCoordinate_real]
    congr 1
    simp only [zpow_zero,mul_one,zpow_neg_one]
    congr 1
    rw [show (1-(t:ℝ))*α+(t:ℝ)*(α-2*Real.pi)=α-(2*Real.pi*(t:ℝ)) by ring,
      Circle.exp_sub,div_eq_mul_inv,mul_assoc]
    exact (mul_assoc _ _ _).symm
  have hn:=DistinguishedTorus.based_null_of_lineLoop (ieTor T v j) u (β*Circle.exp α) 0 (-1)
    (DistinguishedTorus.lineLoop_null_of_coords (ieTor T v j)
      (ieZLoop_null T hT v j) (ieWLoop_null T hT v j) u (β*Circle.exp α) 0 (-1))
  rw [←he] at hn
  have hn':=hn.pathCast h0.symm h0.symm
  have hr : (Path.refl z).cast h0.symm h0.symm=Path.refl (J (α,(u:ℂ))) := by
    apply Path.ext
    funext t
    exact h0
  rw [hr] at hn'
  exact ⟨h0.symm.trans h1,hn'⟩
end Poincare4D.ActualPhaseLiftCompression
