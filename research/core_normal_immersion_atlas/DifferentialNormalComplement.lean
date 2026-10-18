import WholeRegularChart
import NormalImmersionComplement

/-! Actual coordinate differential conditions produce the whole normal
atlas consumed by the complement theorem. No normal atlas, local nullity,
or fundamental-group conclusion is a field of the input data. The geometric
dual retains its explicit actual full normal-disk patch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open WholeDoubleChart WholeRegularChart
open Poincare4D.ComplementMeridians
open DifferentialGeometry.Topology.VanKampen
variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- A single actual source chart and actual coordinate differential, together
with the full central fiber. This stores no local normal-form assertion. -/
def RegularDifferentialData (f : C(N,M)) (y : M) : Prop :=
  ∃ (a : OpenPartialHomeomorph ℂ N) (c : OpenPartialHomeomorph Ambient M),
    (0:ℂ) ∈ a.source ∧ (0:Ambient) ∈ c.source ∧ f (a 0) = y ∧ c 0 = y ∧
    (∀ x, f x = y → x = a 0) ∧
    ContDiffAt ℝ 1 (branchCoordinates f a c) 0 ∧
    Function.Injective (fderiv ℝ (branchCoordinates f a c) 0)

/-- Two actual source charts and a common ambient chart with transverse
coordinate derivatives. The whole central fiber has only the two displayed
preimages; no claim about a neighborhood's entire image is an input. -/
def DoubleDifferentialData (f : C(N,M)) (y : M) : Prop :=
  ∃ (a b : OpenPartialHomeomorph ℂ N) (c : OpenPartialHomeomorph Ambient M),
    (0:ℂ) ∈ a.source ∧ (0:ℂ) ∈ b.source ∧ (0:Ambient) ∈ c.source ∧
    f (a 0) = y ∧ f (b 0) = y ∧ c 0 = y ∧
    (∀ x, f x = y → x = a 0 ∨ x = b 0) ∧
    ContDiffAt ℝ 1 (branchCoordinates f a c) 0 ∧
    ContDiffAt ℝ 1 (branchCoordinates f b c) 0 ∧
    Function.Bijective (((fderiv ℝ (branchCoordinates f a c) 0).coprod
      (fderiv ℝ (branchCoordinates f b c) 0)) : Ambient → Ambient)

theorem regular_chart_of_differential (f : C(N,M)) (hf : IsClosedMap f)
    {y : M} (h : RegularDifferentialData f y) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph Ambient M),
      0 < r ∧ ball (0:Ambient) r ⊆ c.source ∧
      (∀ p ∈ ball (0:Ambient) r, c p ∈ range f ↔ p.2 = 0) ∧
      y ∈ c '' ball (0:Ambient) r := by
  obtain ⟨a,c,ha,hc,hfa,hcy,hfiber,hF,hinj⟩ := h
  obtain ⟨d,hd0,hdc,_,hd⟩ := exists_whole_regular_chart f hf a c ha hc
    (hfa.trans hcy.symm) (fun x hx => hfiber x (hx.trans hcy)) hF hinj
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp d.open_source 0 hd0
  exact ⟨r,d,hr,hball,fun p hp => hd p (hball hp),
    ⟨0,mem_ball_self hr,hdc.trans hcy⟩⟩

/-- The entire normal-crossing atlas is a conclusion of the actual local
inverse-function constructions and the closed-map exclusion of remote sheets. -/
theorem whole_normal_atlas (f : C(N,M)) (hf : IsClosedMap f)
    {D : Set N}
    (hregular : ∀ x ∉ D, RegularDifferentialData f (f x))
    (hdouble : ∀ x ∈ D, DoubleDifferentialData f (f x)) :
    ∀ y ∈ range f, ∃ (c : OpenPartialHomeomorph Ambient M) (crossing : Bool),
      (0:Ambient) ∈ c.source ∧ c 0 = y ∧
      ∀ p ∈ c.source, c p ∈ range f ↔ p ∈ NormalChartBasis.sheets crossing := by
  rintro y ⟨x,rfl⟩
  by_cases hx : x ∈ D
  · obtain ⟨a,b,c,ha,hb,hc,hfa,hfb,hcy,hfiber,hF,hG,htrans⟩ := hdouble x hx
    obtain ⟨d,hd0,hdc,_,hd⟩ := exists_whole_double_chart f hf a b c ha hb hc
      (hfa.trans hcy.symm) (hfb.trans hcy.symm)
      (fun z hz => hfiber z (hz.trans hcy)) hF hG htrans
    refine ⟨d,true,hd0,hdc.trans hcy,?_⟩
    intro p hp
    simpa [NormalChartBasis.sheets] using hd p hp
  · obtain ⟨a,c,ha,hc,hfa,hcy,hfiber,hF,hinj⟩ := hregular x hx
    obtain ⟨d,hd0,hdc,_,hd⟩ := exists_whole_regular_chart f hf a c ha hc
      (hfa.trans hcy.symm) (fun z hz => hfiber z (hz.trans hcy)) hF hinj
    refine ⟨d,false,hd0,hdc.trans hcy,?_⟩
    intro p hp
    simpa [NormalChartBasis.sheets] using hd p hp

/-- A real complement-group theorem from properness, actual coordinate
immersion/transverse-double data, a finite exceptional source set, and a
geometric dual with a complete actual normal patch. In particular the whole
normal atlas and the global fundamental-group assertions are not inputs. -/
theorem complement_bijective_of_differential_geometric_dual
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    [ChartedSpace ℂ N] [ConnectedSpace N]
    (f : C(N,M)) (hf : IsProperMap f) {D : Set N} (hD : D.Finite)
    (hregular : ∀ x ∉ D, RegularDifferentialData f (f x))
    (hdouble : ∀ x ∈ D, DoubleDifferentialData f (f x))
    (q : N) (hq : q ∉ D) {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph Ambient M) (hsource : ball (0:Ambient) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0:Ambient) r, c p ∈ range f ↔ p.2 = 0)
    (hbase : f q = c 0) (a : CoreReembedding.NormalCrossingMeridians.Radius r)
    (dual : C(CoreReembedding.GeometricDualMeridian.Sphere,M))
    (σ : C(CoreReembedding.GeometricDualMeridian.Disk a.val,
      CoreReembedding.GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ z, dual z ∈ range f ↔
      z = σ (CoreReembedding.GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w, dual (σ w) = c (0,(w:ℂ)))
    (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (range f)ᶜ) x) := by
  have hclosed : IsClosed (range f) := by
    simpa only [image_univ] using hf.isClosedMap univ isClosed_univ
  exact NormalImmersionComplement.complement_bijective_of_geometric_dual (E := ℂ)
    (by simp [Complex.rank_real_complex]) f hD hclosed
    (fun z hz => regular_chart_of_differential f hf.isClosedMap (hregular z hz))
    (whole_normal_atlas f hf.isClosedMap hregular hdouble)
    q hq hr c hsource hsheets hbase a dual σ hσ hdual hpatch x

end Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
