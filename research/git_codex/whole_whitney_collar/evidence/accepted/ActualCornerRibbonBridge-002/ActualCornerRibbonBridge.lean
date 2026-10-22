import VariableNormalRibbon

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality PrescribedLocalCornerPatch
open SmoothSignedWhitneyBoundaries CleanSphereArcs
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual output ribbon with prescribed constant endpoint NORMAL germs.
Its full map is not asserted equal to the nonlinear corner patches. -/
structure NormalBridgeRibbon {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) (u v : E2) where
  normal : ℝ→E2
  normal_smooth : ContDiff ℝ ∞ normal
  normal_ne_zero : ∀ t,normal t≠0
  start : ∀ t≤(1/3:ℝ),normal t=u
  finish : ∀ t,(2/3:ℝ)≤t → normal t=v
  bound : ℝ
  bound_pos : 0<bound
  normal_bound : ∀ t,‖normal t‖≤bound
  width : ℝ
  width_pos : 0<width
  map : normalRibbonStrip width→O
  smooth : ContMDiff planeModel (𝓡∂ 4) ∞ map
  rank : ∀ z,Injective (mfderiv planeModel (𝓡∂ 4) (fun w=>(map w).val) z)
  normal_eq : ∀ z,(T.symm (map z)).1.val=a.val+z.val.1 • normal z.val.2
  base_eq : ∀ z,(T.symm (map z)).2=γ z.val.2
  edge : ∀ t,(map ⟨(0,t),⟨by constructor <;> linarith [width_pos],trivial⟩⟩).val=
    normalSlice O T a (γ t)

/-- Produce the field AND its original-tube ribbon from the two nonzero
normal vectors; successful field/ribbon data are outputs, not raw inputs. -/
theorem exists_normal_bridge_ribbon {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hγr : ∀ t,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    {u v : E2} (hu : u≠0) (hv : v≠0) : Nonempty (NormalBridgeRibbon O T a γ u v) := by
  obtain ⟨N,M,hN,hn,hstart,hfinish,hM,hbound⟩ := exists_bounded_normal_bridge hu hv
  obtain ⟨δ,hδ,R,hs,hr,hno,hba,hedge⟩ := actual_variable_normal_ribbon O T a N hN hn M hM hbound γ hγ hγr
  exact ⟨⟨N,hN,hn,hstart,hfinish,M,hM,hbound,δ,hδ,R,hs,hr,hno,hba,hedge⟩⟩

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

def cornerLowerNormal {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src) : E2 :=
  fderiv ℝ (fun t=>(C.chart.chart (B t)).1) 0 1

def cornerUpperNormal {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src) : E2 :=
  fderiv ℝ (fun t=>(C.chart.chart (A t)).2) 0 1

/-- Raw retained C4 NETWORK consumer: produce both actual old corner
patches, derive their four nonzero inward normals, join the normals by
smooth nonvanishing bounded fields, and build genuine WHOLE-edge immersed
ribbons in the SAME original tubes and along the SAME extensions.
The nonlinear full-map corner/ribbon interpolation remains separate. -/
theorem retained_network_actual_corner_ribbons
    {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d)
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfactual : ∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u))
    (hgactual : ∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u))
    (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b)
    (hL : A.arcs.leftExtension=L.network.extension i)
    (hR : A.arcs.rightExtension=R.network.extension j) :
    ∃ (C₀ : CornerPiece O T Q S a b (normalSlice O T a A.u₀)
        A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero)
      (C₁ : CornerPiece O T Q S a b (normalSlice O T a A.u₁)
        (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne)
      (P : NormalBridgeRibbon O T a (cellBoundary3Sphere.symm ∘ L.source i)
        (cornerLowerNormal O T Q S a b C₀) (cornerLowerNormal O T Q S a b C₁))
      (V : NormalBridgeRibbon Q S b (cellBoundary3Sphere.symm ∘ R.source j)
        (cornerUpperNormal O T Q S a b C₀) (cornerUpperNormal O T Q S a b C₁)),
      (∀ t,(P.map ⟨(0,t),⟨by constructor <;> linarith [P.width_pos],trivial⟩⟩).val=A.arcs.leftExtension t) ∧
      (∀ t,(V.map ⟨(0,t),⟨by constructor <;> linarith [V.width_pos],trivial⟩⟩).val=A.arcs.rightExtension t) := by
  obtain ⟨⟨C₀⟩,⟨C₁⟩⟩ := retained_C4_two_corner_pieces O T Q S a b L R i j A hL hR
  have hLr : ∀ t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t) := by
    rw [hL]; exact L.network.regular i
  have hRr : ∀ t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t) := by
    rw [hR]; exact R.network.regular j
  have h₀ := corner_normal_velocities O T Q S a b C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_sheet A.right_sheet hLr hRr
  have h₁ := corner_normal_velocities O T Q S a b C₁
    (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
    (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
    (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
    (curve_reverse_regular _ A.arcs.left_smooth hLr)
    (curve_reverse_regular _ A.arcs.right_smooth hRr)
  have hγL := equal_set_curve_transfer 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere
    (L.source i) (L.source_smooth i) (retained_source_regular L hf i)
  have hγR := equal_set_curve_transfer 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere
    (R.source j) (R.source_smooth j) (retained_source_regular R hg j)
  obtain ⟨P⟩ := exists_normal_bridge_ribbon O T a _ hγL.1 hγL.2 h₀.1 h₁.1
  obtain ⟨V⟩ := exists_normal_bridge_ribbon Q S b _ hγR.1 hγR.2 h₀.2 h₁.2
  refine ⟨C₀,C₁,P,V,?_,?_⟩
  · intro t
    rw [P.edge]
    change normalSlice O T a (cellBoundary3Sphere.symm (L.source i t))=A.arcs.leftExtension t
    rw [←hfactual,hL,L.factor]
    rfl
  · intro t
    rw [V.edge]
    change normalSlice Q S b (cellBoundary3Sphere.symm (R.source j t))=A.arcs.rightExtension t
    rw [←hgactual,hR,R.factor]
    rfl

end Poincare4D.WholeWhitneyCollar
