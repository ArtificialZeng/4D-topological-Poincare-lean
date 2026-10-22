import IncomingImmersedCapCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingImmersedCap

/-- The already-proved original radial bump, used only on a much smaller collar. -/
def phaseBump (ε : ℝ) (z : ℂ) : ℝ := NativeImmersedCap.bump (ε/8) ‖z‖

def phase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

def turnedArgument (ε : ℝ) (β : Circle) (p : ℝ × ℂ) : Ambient :=
  (p.2,(β:ℂ)*phase (p.1*phaseBump ε p.2))

/-- Actual chart paste; no smoothness or rank certificate enters its definition. -/
def jointCap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour Ambient X ∞)
    (d : ℂ→X) (ε : ℝ) (β : Circle) (p : ℝ × ℂ) : X :=
  if |‖p.2‖-1|<ε then c.toPartialEquiv (turnedArgument ε β p) else d p.2

/-- The genuine first geometry leaf. Its raw input is ONE already-supplied cap,
not a two-cap family, a rank-stable deformation or a desired collar embedding. -/
def jointCollarTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour Ambient X ∞)
    (R ε : ℝ) (hR : 0<R) (hε : 0<ε) (hεR : ε<R) (hsmall : ε<1/4)
    (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (d : ℂ→X)
    (hd : ContMDiff IPlane JFour ∞ d)
    (hrank : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z))
    (hcol : ∀ z:ℂ,|‖z‖-1|<ε → d z=c.toPartialEquiv (z,(β:ℂ))),
      ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β) ∧
      (∀ t z,z∈closedBall (0:ℂ) 1 ∪ compactSourceCollar (ε/4) →
        Injective (mfderiv IPlane JFour (fun w=>jointCap c d ε β (t,w)) z)) ∧
      (∀ z,jointCap c d ε β (0,z)=d z) ∧
      (∀ t z, ε/2≤|‖z‖-1| → jointCap c d ε β (t,z)=d z) ∧
      (∀ t z,|‖z‖-1|≤ε/4 →
        jointCap c d ε β (t,z)=c.toPartialEquiv (z,(β:ℂ)*phase t)) ∧
      (∀ t,InjOn (fun z=>jointCap c d ε β (t,z)) (compactSourceCollar (ε/4))) ∧
      (∀ δ:ℝ,0<δ → δ<Real.pi →
        Disjoint ((fun z=>jointCap c d ε β (δ,z)) '' compactSourceCollar (ε/4))
          ((fun z=>jointCap c d ε β (2*Real.pi-δ,z)) '' compactSourceCollar (ε/4)))

/-- Original-data consumer: SAME ieSet, SAME marked chart and original generator.
There is no assumed nullity, immersion or successful two-cap output. -/
def actualIncomingJointCollarTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ (d:ℂ→ieSet T v) (ε:ℝ),0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞
          (jointCap (ieMarkedChart T v hT j) d ε β) ∧
        (∀ t z,z∈closedBall (0:ℂ) 1 ∪ compactSourceCollar (ε/4) →
          Injective (mfderiv IPlane JFour
            (fun w=>jointCap (ieMarkedChart T v hT j) d ε β (t,w)) z)) ∧
        (∀ (t:ℝ) (z:Circle),fVal T v (jointCap (ieMarkedChart T v hT j) d ε β (t,(z:ℂ)))=
          TorusNeighborhood.innerOpenPoint T v j
            (annulusMark ((z:ℂ),(β:ℂ)*phase t)
              (by exact ⟨by simpa only [Circle.norm_coe,sub_self,abs_zero] using (by norm_num [TorusNeighborhood.collarWidth] : (0:ℝ)<TorusNeighborhood.collarWidth/2),
                by simp [phase,Complex.norm_exp_ofReal_mul_I,Circle.norm_coe,TorusNeighborhood.collarWidth]⟩))) ∧
        (∀ δ:ℝ,0<δ → δ<Real.pi →
          Disjoint ((fun z=>jointCap (ieMarkedChart T v hT j) d ε β (δ,z)) '' compactSourceCollar (ε/4))
            ((fun z=>jointCap (ieMarkedChart T v hT j) d ε β (2*Real.pi-δ,z)) '' compactSourceCollar (ε/4)))
end Poincare4D.ActualIncomingJointCollar
