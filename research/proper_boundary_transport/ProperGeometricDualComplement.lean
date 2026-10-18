import CollarPi1Transport
import NormalImmersionComplement
import DifferentialGeometry.Topology.Manifold.InteriorAtlas

/-! Compose the actual paired-collar push with the proved geometric-dual
complement theorem. Interior charts and connectedness are constructed from
the source manifold and its actual collar, not supplied as desired outputs.
The existence of a collar compatible with an arbitrary proper immersion is
not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.ProperBoundaryTransport.ProperGeometricDualComplement
open Poincare4D.ComplementMeridians
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open CoreReembedding

variable {B C M N : Type*} [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace M] [TopologicalSpace N]

abbrev Interior (e : C(B × Time,M)) := ↥((collarBoundary e)ᶜ : Set M)

theorem isClosed_collarBoundary (e : C(B × Time,M)) (he : IsClosedEmbedding e) :
    IsClosed (collarBoundary e) := by
  have hset : e '' {p : B × Time | p.2 = 0} = collarBoundary e := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,by rw [← hp]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨(b,0),rfl,rfl⟩
  rw [← hset]
  exact he.isClosedMap _ (isClosed_eq continuous_snd continuous_const)

private theorem pathConnected_of_homotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (e : X ≃ₕ Y) : PathConnectedSpace Y := by
  constructor
  · exact ⟨e (Classical.choice (inferInstance : Nonempty X))⟩
  · intro y z
    obtain ⟨H⟩ := e.right_inv
    have h₀ : Joined y (e (e.symm y)) := ⟨(H.evalAt y).symm⟩
    have h₁ : Joined (e (e.symm y)) (e (e.symm z)) :=
      (PathConnectedSpace.joined (e.symm y) (e.symm z)).map e.continuous
    have h₂ : Joined (e (e.symm z)) z := ⟨H.evalAt z⟩
    exact h₀.trans (h₁.trans h₂)

theorem interior_pathConnected [ConnectedSpace M] [LocallyPathConnectedSpace M]
    (e : C(B × Time,M)) (he : IsClosedEmbedding e)
    (ho : IsOpen (initialStrip e)) : PathConnectedSpace (Interior e) := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  exact pathConnected_of_homotopyEquiv (ambientHomotopyEquiv e he ho).symm

/-- The boundaryless Euclidean atlas on the literal source interior is
constructed by restricting the original manifold atlas and transporting the
actual equality of the collar zero image with its manifold boundary. -/
@[instance_reducible]
def interiorCharts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H N]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (e : C(C × Time,N)) (hboundary : collarBoundary e = I.boundary N) :
    ChartedSpace E (Interior e) := by
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞ (by simp) (M := N)
  letI := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  let h : U ≃ₜ Interior e := Homeomorph.setCongr (by
    change I.interior N = (collarBoundary e)ᶜ
    rw [hboundary,I.compl_boundary])
  exact h.chartedSpace

def interiorMap (e : C(B × Time,M)) (d : C(C × Time,N)) (f : C(N,M))
    (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d) :
    C(Interior d,Interior e) :=
  ⟨fun x => ⟨f x.val,fun h => x.property ((hproper x.val).mp h)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem range_interiorMap (e : C(B × Time,M)) (d : C(C × Time,N)) (f : C(N,M))
    (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d) :
    range (interiorMap e d f hproper) =
      (Subtype.val : Interior e → M) ⁻¹' range f := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    have hyi : y ∉ collarBoundary d := by
      intro hn
      exact x.property (hy ▸ (hproper y).mpr hn)
    exact ⟨⟨y,hyi⟩,Subtype.ext hy⟩

private def toInteriorComplement (e : C(B × Time,M)) (d : C(C × Time,N)) (f : C(N,M))
    (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d) :
    C(↥(innerComplement e (range f)),↥((range (interiorMap e d f hproper))ᶜ)) where
  toFun x := ⟨⟨x.val,x.property.1⟩,by
    rintro ⟨y,hy⟩
    exact x.property.2 ⟨y.val,congrArg Subtype.val hy⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_mk (fun x => x.property.1)

private def fromInteriorComplement (e : C(B × Time,M)) (d : C(C × Time,N)) (f : C(N,M))
    (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d) :
    C(↥((range (interiorMap e d f hproper))ᶜ),↥(innerComplement e (range f))) where
  toFun x := ⟨x.val.val,x.val.property,by
    rintro ⟨y,hy⟩
    have hyi : y ∉ collarBoundary d := by
      intro hn
      exact x.val.property (hy ▸ (hproper y).mpr hn)
    exact x.property ⟨⟨y,hyi⟩,Subtype.ext hy⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

def complementCoordinates (e : C(B × Time,M)) (d : C(C × Time,N)) (f : C(N,M))
    (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d) :
    ↥(innerComplement e (range f)) ≃ₜ ↥((range (interiorMap e d f hproper))ᶜ) where
  toFun := toInteriorComplement e d f hproper
  invFun := fromInteriorComplement e d f hproper
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun := (toInteriorComplement e d f hproper).continuous
  continuous_invFun := (fromInteriorComplement e d f hproper).continuous

/-- Proper-boundary geometric-dual complement theorem. All fundamental-group
conclusions are derived: the supplied data are actual collars, the proper
boundary equation, the interior normal charts, and an actual dual sphere with
its full normal-disk patch. The paired collar is still explicit geometry;
its existence for arbitrary proper normal immersions is not a conclusion. -/
theorem complement_bijective_of_paired_collar_geometric_dual
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    [ConnectedSpace N] [LocallyPathConnectedSpace N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H N]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (hdim : 1 < Module.rank ℝ E)
    (e : C(B × Time,M)) (he : IsClosedEmbedding e) (ho : IsOpen (initialStrip e))
    (d : C(C × Time,N)) (hd : IsClosedEmbedding d) (hdo : IsOpen (initialStrip d))
    (hboundary : collarBoundary d = I.boundary N)
    (f : C(N,M)) (hproper : ∀ x, f x ∈ collarBoundary e ↔ x ∈ collarBoundary d)
    (hclosed : IsClosed (range f)) (A : Set B)
    (hproduct : ∀ p : B × Time, e p ∈ range f ↔ p.1 ∈ A)
    {D : Set N} (hD : D.Finite)
    (hchart : ∀ x : Interior d, x.val ∉ D →
      ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) (Interior e)),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r,
        c p ∈ range (interiorMap e d f hproper) ↔ p.2 = 0) ∧
      interiorMap e d f hproper x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hatlas : ∀ x ∈ range (interiorMap e d f hproper),
      ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) (Interior e)) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ range (interiorMap e d f hproper) ↔
        p ∈ NormalChartBasis.sheets crossing)
    (q : Interior d) (hq : q.val ∉ D) {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) (Interior e))
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : ℂ × ℂ) r,
      c p ∈ range (interiorMap e d f hproper) ↔ p.2 = 0)
    (hbase : interiorMap e d f hproper q = c 0)
    (a : NormalCrossingMeridians.Radius r)
    (dual : C(GeometricDualMeridian.Sphere,Interior e))
    (σ : C(GeometricDualMeridian.Disk a.val,GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ z, dual z ∈ range (interiorMap e d f hproper) ↔
      z = σ (GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w, dual (σ w) = c (0,(w : ℂ)))
    (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (complementInclusion (range f)) x) := by
  let : PathConnectedSpace (Interior e) := interior_pathConnected e he ho
  let : LocallyPathConnectedSpace (Interior e) :=
    (isClosed_collarBoundary e he).isOpen_compl.locallyPathConnectedSpace
  let : PathConnectedSpace (Interior d) := interior_pathConnected d hd hdo
  let : ChartedSpace E (Interior d) := interiorCharts I d hboundary
  let F := interiorMap e d f hproper
  let D₀ : Set (Interior d) := Subtype.val ⁻¹' D
  have hD₀ : D₀.Finite := Set.Finite.preimage Subtype.val_injective.injOn hD
  have hclosedF : IsClosed (range F) := by
    rw [show range F = (Subtype.val : Interior e → M) ⁻¹' range f from
      range_interiorMap e d f hproper]
    exact hclosed.preimage continuous_subtype_val
  apply complement_bijective_all e he ho (range f) A hproduct _ x
  intro z
  let E₀ := complementCoordinates e d f hproper
  let j₀ : C(↥(innerComplement e (range f)),↥((range F)ᶜ)) := ⟨E₀,E₀.continuous⟩
  have hinner := NormalImmersionComplement.complement_bijective_of_geometric_dual
    hdim F hD₀ hclosedF hchart hatlas q hq hr c hsource hsheets hbase a dual σ hσ hdual hpatch (j₀ z)
  have hcoord : Function.Bijective (FundamentalGroup.map j₀ z) :=
    FiniteNormalChartKernel.homeomorph_map_bijective E₀ z
  have hcomp : Function.Bijective
      (FundamentalGroup.map ((subsetToAmbient (range F)ᶜ).comp j₀) z) := by
    rw [FiniteNormalChartSurjectivity.map_comp]
    exact hinner.comp hcoord
  change Function.Bijective (FundamentalGroup.map (innerAmbientInclusion e (range f)) z) at hcomp
  exact hcomp

end Poincare4D.ProperBoundaryTransport.ProperGeometricDualComplement
