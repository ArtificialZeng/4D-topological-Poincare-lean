import MaskedCapSphereFeetTarget
import OriginalMixedHitApplicationGeometry
import CompressionMarkings

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedCapSphereFeet
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedHitApplication
open ActualTwoCapCompressionSphere ActualRoundedCompressionProfiles
open ActualCompressionCapPairing ActualIncomingJointCollar
open ActualCapCoordHemisphereIdentification

#check @maskedCapSphereFeetTarget

theorem continuous_negParameter {η : ℝ} : Continuous (@negParameter η) := by
  have h : Continuous (fun v : ball (0:ℂ) η=> -v.val) := continuous_subtype_val.neg
  exact h.subtype_mk (fun v=>by
    simpa only [mem_ball,dist_zero_right,norm_neg] using v.property)

theorem parameter_ne_neg {η : ℝ} (v : ball (0:ℂ) η) (hv : v.val≠0) :
    v≠negParameter v := by
  intro he
  have he' : v.val= -v.val := congrArg Subtype.val he
  apply hv
  apply Complex.ext
  · change v.val.re=0
    have h:=congrArg Complex.re he'
    simp only [Complex.neg_re] at h
    linarith
  · change v.val.im=0
    have h:=congrArg Complex.im he'
    simp only [Complex.neg_im] at h
    linarith

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The whole original source band is excluded. Disk membership supplies the
upper norm bound needed to turn its complement into a genuine deep-foot law. -/
theorem selected_foot_deep {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ) (ao : ℝ)
    (hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (z : ℂ) (hz : z∈sourceDisk) (hχ : χ z=1) : ‖z‖<1-ao := by
  have hs : z∈tsupport χ := subset_closure (show z∈Function.support χ from by
    change χ z≠0
    rw [hχ]
    exact one_ne_zero)
  have hnK := (hsupport hs).2
  have hn : ‖z‖≤1 := mem_closedBall_zero_iff.mp hz
  by_contra he
  apply hnK
  exact (mem_protectedSource_iff ao z).mpr ⟨by linarith,le_of_not_gt he⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- At the actual deep feet the collar branch is inactive, so the physical
value is literally the changed cap without any desired sphere-mark premise. -/
theorem jointCap_deep_value
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ → X)
    (ao ε : ℝ) (_hao : 0<ao) (_hε : 0<ε) (hεao : ε<ao/2)
    (β : Circle) (t : ℝ) (z : ℂ) (hz : ‖z‖<1-ao) :
    jointCap c d ε β (t,z)=d z := by
  have hn : ¬ |‖z‖-1|<ε := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  simp only [jointCap,hn,↓reduceIte]

theorem selectedSphere_lower_value {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao ε : ℝ) (hao : 0<ao) (hε : 0<ε) (hεao : ε<ao/2)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts ε δ a b)
    (v : ℂ) (p : CellBoundary 3) (hp : CompressionSphere.sh p < -(1/2:ℝ))
    (hz : ‖CompressionSphere.capCoord p‖<1-ao) :
    selectedSphere c G χ ε β δ a b v p=
      maskedParallel G χ v (CompressionSphere.capCoord p) := by
  have hab := hP.2.1
  have hb : 0<b := hP.1.trans hab
  have hbh := hP.2.2.1
  rw [selectedSphere,twoCapCompressionMap,ite_eq_left (show CompressionSphere.sh p≤0 by linarith)]
  exact (roundedCompression_lower_mark c (maskedParallel G χ v) ε δ β hab hb p
    (by linarith)).trans
      (jointCap_deep_value c (maskedParallel G χ v) ao ε hao hε hεao β δ
        (CompressionSphere.capCoord p) hz)

theorem selectedSphere_upper_value {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao ε : ℝ) (hao : 0<ao) (hε : 0<ε) (hεao : ε<ao/2)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts ε δ a b)
    (v : ℂ) (p : CellBoundary 3) (hp : (1/2:ℝ)<CompressionSphere.sh p)
    (hz : ‖CompressionSphere.capCoord p‖<1-ao) :
    selectedSphere c G χ ε β δ a b v p=
      maskedParallel G χ (-v) (CompressionSphere.capCoord p) := by
  have hab := hP.2.1
  have hb : 0<b := hP.1.trans hab
  have hbh := hP.2.2.1
  have hpb : b≤CompressionSphere.sh p := by linarith
  rw [selectedSphere,twoCapCompressionMap,
    ite_eq_right (show ¬ CompressionSphere.sh p≤0 by linarith),roundedCompressionMap,
    phaseClock_high δ hb hpb,radialProfile_outer hab (hpb.trans (le_abs_self _))]
  have ht : 2*Real.pi-δ-2*Real.pi = -δ := by ring
  rw [ht]
  exact jointCap_deep_value c (maskedParallel G χ (-v)) ao ε hao hε hεao β (-δ)
    (CompressionSphere.capCoord p) hz

/-- The true lower/upper original spherical source points of the already
selected continued mixed feet, with all source labels and parameters retained. -/
theorem maskedCapSphereFeetTarget_holds : maskedCapSphereFeetTarget (X:=X) := by
  classical
  intro cap g C _hC P G _Q χ ao ε η hao _hao1 hε hεao _hη hsupp e hmask he hphysical c β δ a b hP
  let J := oldMixed cap g C
  let foot : ball (0:ℂ) η × J → disk := fun p=>
    ⟨(e p.1 p.2).val.1,(e p.1 p.2).property.1⟩
  have hfoot : Continuous foot := (continuous_fst.comp he).subtype_mk _
  let ν : ball (0:ℂ) η × J → ball (0:ℂ) η × J :=
    fun p=>(negParameter p.1,p.2)
  have hν : Continuous ν := (continuous_negParameter.comp continuous_fst).prodMk continuous_snd
  let qL : ball (0:ℂ) η → J → CellBoundary 3 :=
    fun v j=>(lowerHomeomorph.symm (foot (v,j))).val
  let qU : ball (0:ℂ) η → J → CellBoundary 3 :=
    fun v j=>(upperHomeomorph.symm (foot (negParameter v,j))).val
  have hqL : Continuous (fun p : ball (0:ℂ) η × J=>qL p.1 p.2) :=
    continuous_subtype_val.comp (lowerHomeomorph.symm.continuous.comp hfoot)
  have hqU : Continuous (fun p : ball (0:ℂ) η × J=>qU p.1 p.2) :=
    continuous_subtype_val.comp (upperHomeomorph.symm.continuous.comp (hfoot.comp hν))
  have hdeep (v : ball (0:ℂ) η) (j : J) : ‖(e v j).val.1‖<1-ao :=
    selected_foot_deep G χ ao hsupp _ (e v j).property.1 (hmask v j)
  have hinside (v : ball (0:ℂ) η) (j : J) : (foot (v,j)).val∈interior disk := by
    have hb : (e v j).val.1∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [hdeep v j])
    exact ball_subset_interior_closedBall hb
  have hcoordL (v : ball (0:ℂ) η) (j : J) :
      CompressionSphere.capCoord (qL v j)=(e v j).val.1 :=
    lowerHomeomorph_inverse_coordinate (foot (v,j))
  have hcoordU (v : ball (0:ℂ) η) (j : J) :
      CompressionSphere.capCoord (qU v j)=(e (negParameter v) j).val.1 :=
    upperHomeomorph_inverse_coordinate (foot (negParameter v,j))
  have hheightL (v : ball (0:ℂ) η) (j : J) :
      CompressionSphere.sh (qL v j) < -(1/2:ℝ) :=
    (hemisphere_inverse_strict (foot (v,j)) (hinside v j)).1
  have hheightU (v : ball (0:ℂ) η) (j : J) :
      (1/2:ℝ)<CompressionSphere.sh (qU v j) :=
    (hemisphere_inverse_strict (foot (negParameter v,j)) (hinside (negParameter v) j)).2
  have hvalueL (v : ball (0:ℂ) η) (j : J) :
      selectedSphere c G χ ε β δ a b v.val (qL v j)=maskedParallel G χ v.val (e v j).val.1 := by
    rw [selectedSphere_lower_value c G χ ao ε hao hε hεao β δ a b hP v.val (qL v j)
      (hheightL v j) (by rw [hcoordL];exact hdeep v j),hcoordL]
  have hvalueU (v : ball (0:ℂ) η) (j : J) :
      selectedSphere c G χ ε β δ a b v.val (qU v j)=
        maskedParallel G χ (negParameter v).val (e (negParameter v) j).val.1 := by
    rw [selectedSphere_upper_value c G χ ao ε hao hε hεao β δ a b hP v.val (qU v j)
      (hheightU v j) (by rw [hcoordU];exact hdeep (negParameter v) j),hcoordU]
    rfl
  have hinjL (v : ball (0:ℂ) η) : Injective (qL v) := by
    intro j k h
    exact (hphysical v v j k ((hvalueL v j).symm.trans
      ((congrArg (selectedSphere c G χ ε β δ a b v.val) h).trans (hvalueL v k)))).1
  have hinjU (v : ball (0:ℂ) η) : Injective (qU v) := by
    intro j k h
    exact (hphysical (negParameter v) (negParameter v) j k ((hvalueU v j).symm.trans
      ((congrArg (selectedSphere c G χ ε β δ a b v.val) h).trans (hvalueU v k)))).1
  refine ⟨qL,qU,(fun _ _=>rfl),(fun _ _=>rfl),hqL,hqU,?_,?_,?_⟩
  · intro v j
    have hcoreL : qL v j∈lowerCore ε := by
      refine ⟨by linarith [hheightL v j],?_⟩
      rw [hcoordL]
      linarith [hdeep v j]
    have hcoreU : qU v j∈upperCore ε := by
      refine ⟨(hheightU v j).le,?_⟩
      rw [hcoordU]
      linarith [hdeep (negParameter v) j]
    exact ⟨hdeep v j,hdeep (negParameter v) j,hcoordL v j,hcoordU v j,
      hheightL v j,hheightU v j,hcoreL,hcoreU,
      (hemisphere_inverse_native_rank (foot (v,j))).1,
      (hemisphere_inverse_native_rank (foot (negParameter v,j))).2,
      hvalueL v j,hvalueU v j,(hvalueL v j).trans (e v j).property.2.2,
      (hvalueU v j).trans (e (negParameter v) j).property.2.2⟩
  · intro v
    refine ⟨hinjL v,hinjU v,?_⟩
    rintro (j|j) (k|k) h
    · exact congrArg Sum.inl (hinjL v h)
    · have hh := congrArg CompressionSphere.sh h
      have hl := hheightL v j
      have hu := hheightU v k
      simp only [Sum.elim_inl,Sum.elim_inr] at hh
      exfalso
      linarith
    · have hh := congrArg CompressionSphere.sh h
      have hl := hheightL v k
      have hu := hheightU v j
      simp only [Sum.elim_inl,Sum.elim_inr] at hh
      exfalso
      linarith
    · exact congrArg Sum.inr (hinjU v h)
  · intro v hv
    rintro (j|j) (k|k) h
    · exact congrArg Sum.inl (hphysical v v j k
        ((hvalueL v j).symm.trans (h.trans (hvalueL v k)))).1
    · have hp := (hphysical v (negParameter v) j k
        ((hvalueL v j).symm.trans (h.trans (hvalueU v k)))).2
      exact False.elim (parameter_ne_neg v hv hp)
    · have hp := (hphysical (negParameter v) v j k
        ((hvalueU v j).symm.trans (h.trans (hvalueL v k)))).2
      exact False.elim (parameter_ne_neg v hv hp.symm)
    · exact congrArg Sum.inr (hphysical (negParameter v) (negParameter v) j k
        ((hvalueU v j).symm.trans (h.trans (hvalueU v k)))).1

end Poincare4D.ActualMaskedCapSphereFeet
#print axioms Poincare4D.ActualMaskedCapSphereFeet.maskedCapSphereFeetTarget_holds
