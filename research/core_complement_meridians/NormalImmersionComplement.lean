import NormalChartNullityPropagation
import RegularSourceConnected
import LocalNormalMeridianNullity
import CompactHomotopyKernel

/-! Actual normal-immersion complement consumers. Local normal coordinates
and a single good regular point are separated from the geometric-dual
seed construction; no global fundamental-group input is accepted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.ComplementMeridians.NormalImmersionComplement
open NormalChartNullityPropagation FiniteNormalChartSurjectivity FiniteNormalChartKernel
open DifferentialGeometry.Topology.VanKampen
variable {M : Type*} [TopologicalSpace M]

theorem local_nullity_mono {S V W : Set M} (hVW : V ⊆ W)
    (hkill : ∀ (z : ↑(Sᶜ ∩ W)) (g : FundamentalGroup (↑(Sᶜ ∩ W)) z),
      FundamentalGroup.map (interToLeft Sᶜ W) z g = 1) :
    ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
      FundamentalGroup.map (interToLeft Sᶜ V) z g = 1 := by
  let i := FiniteNormalChartSurjectivity.inclusion (inter_subset_inter_right Sᶜ hVW)
  intro z g
  have he := congrArg (fun k => k g) (map_comp i (interToLeft Sᶜ W) z)
  exact he.trans (hkill (i z) (FundamentalGroup.map i z g))

theorem complement_bijective_of_good [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {S : Set M} (hS : IsClosed S) (hb : LocalComplement.ChartBasis S)
    (hgood : ∀ p ∈ S, Good S p) (x : ↥(Sᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient Sᶜ) x) := by
  apply CompactHomotopyKernel.complement_bijective hS hb _ x
  intro p hp
  obtain ⟨W,hW,hpW,hkill⟩ := hgood p hp
  obtain ⟨V,hV,hpV,hVW,hSC,hPC⟩ := hb p hp W hW hpW
  exact ⟨V,hV,hpV,hSC,hPC,local_nullity_mono hVW hkill⟩

/-- An actual whole normal-form atlas gives the required chart basis. -/
theorem chartBasis_of_normal_atlas (S : Set M)
    (ha : ∀ x ∈ S, ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) M) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ S ↔ p ∈ NormalChartBasis.sheets crossing) :
    LocalComplement.ChartBasis S := by
  intro x hx W hW hxW
  obtain ⟨c,crossing,hzero,hcx,hsheets⟩ := ha x hx
  have h := NormalChartBasis.basis_at S c hzero crossing hsheets W hW (hcx ▸ hxW)
  simpa only [hcx] using h

/-- The single seed propagates over the regular part of an arbitrary
connected surface; connectedness after deleting the finite exceptional
source points is proved, not an input. -/
theorem good_at_regular_points
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) (f : C(N,M)) {D : Set N} (hD : D.Finite)
    (hchart : ∀ x ∉ D, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hseed : ∃ x ∉ D, Good (range f) (f x)) :
    ∀ x ∉ D, Good (range f) (f x) := by
  let : PathConnectedSpace (↥(Dᶜ : Set N)) := isPathConnected_iff_pathConnectedSpace.mp
    (RegularSourceConnected.finite_complement_pathConnected hdim hD)
  let F : C(↥(Dᶜ : Set N),M) := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  have h := good_on_connected_regular_source (range f) F
    (fun x => ⟨x.val,rfl⟩) (fun x => hchart x.val x.property) (by
      obtain ⟨x,hx,hgood⟩ := hseed
      exact ⟨⟨x,hx⟩,hgood⟩)
  intro x hx
  exact h ⟨x,hx⟩

/-- Shrink an actual normal chart to avoid every exceptional ambient value
other than its center. In particular its punctured coordinate axes are
regular surface points. -/
theorem shrink_avoids_finite [T1Space M] {D : Set M} (hD : D.Finite)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M) (hzero : (0 : ℂ × ℂ) ∈ c.source) :
    ∃ r : ℝ, 0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      ∀ q ∈ ball (0 : ℂ × ℂ) r, q ≠ 0 → c q ∉ D := by
  let W : Set M := (D \ {c 0})ᶜ
  have hW : IsOpen W := (hD.sdiff.isClosed).isOpen_compl
  have hzeroW : c 0 ∈ W := by simp [W]
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (c.isOpen_inter_preimage hW) 0 ⟨hzero,hzeroW⟩
  refine ⟨r,hr,fun q hq => (hball hq).1,?_⟩
  intro q hq hne hqD
  have he : c q = c 0 := by
    by_contra hne'
    exact (hball hq).2 ⟨hqD,hne'⟩
  exact hne (c.injOn (hball hq).1 hzero he)

/-- A single regular seed controls every point of a normal-crossing image.
The exceptional values are finite; actual chart shrinking supplies regular
points on both punctured axes of every double chart. -/
theorem good_everywhere_of_one_regular_seed [T1Space M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) (f : C(N,M)) {D : Set N} (hD : D.Finite)
    (hchart : ∀ x ∉ D, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hatlas : ∀ x ∈ range f, ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) M) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ range f ↔ p ∈ NormalChartBasis.sheets crossing)
    (hseed : ∃ x ∉ D, Good (range f) (f x)) : ∀ x ∈ range f, Good (range f) x := by
  have hregular := good_at_regular_points hdim f hD hchart hseed
  intro x hx
  obtain ⟨c,crossing,hzero,hcx,hsheets⟩ := hatlas x hx
  obtain ⟨r,hr,hsource,havoid⟩ := shrink_avoids_finite (hD.image f) c hzero
  let a : CoreReembedding.NormalCrossingMeridians.Radius r := ⟨r/2,by constructor <;> linarith⟩
  have hanorm : ‖(a.val : ℂ)‖ < r := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.property.1] using a.property.2
  have hane : (a.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.property.1.ne'
  have hpball : ((a.val : ℂ),0) ∈ ball (0 : ℂ × ℂ) r := by
    simpa only [mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_lt_iff] using And.intro hanorm hr
  have hqball : (0,(a.val : ℂ)) ∈ ball (0 : ℂ × ℂ) r := by
    simpa only [mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_lt_iff] using And.intro hr hanorm
  have hpne : ((a.val : ℂ),0) ≠ (0 : ℂ × ℂ) := fun he => hane (congrArg Prod.fst he)
  have hqne : (0,(a.val : ℂ)) ≠ (0 : ℂ × ℂ) := fun he => hane (congrArg Prod.snd he)
  have hgood (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ × ℂ) r) (hne : q ≠ 0)
      (hqS : c q ∈ range f) : Good (range f) (c q) := by
    obtain ⟨y,hy⟩ := hqS
    have hyD : y ∉ D := fun hyD => havoid q hq hne ⟨y,hyD,hy⟩
    simpa only [hy] using hregular y hyD
  rw [← hcx]
  cases crossing with
  | false =>
    have hs : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0 := by
      intro p hp
      simpa [NormalChartBasis.sheets] using hsheets p (hsource hp)
    have hpS := (hs _ hpball).mpr rfl
    exact good_entire_regular_chart hr (range f) c hsource hs
      ⟨hpS,⟨_,hpball,rfl⟩⟩ (hgood _ hpball hpne hpS) (c 0) ⟨0,mem_ball_self hr,rfl⟩
  | true =>
    have hs : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.1 = 0 ∨ p.2 = 0 := by
      intro p hp
      simpa [NormalChartBasis.sheets] using hsheets p (hsource hp)
    exact LocalNormalMeridianNullity.good_crossing_chart hr (range f) c hsource hs a a
      (hgood _ hqball hqne ((hs _ hqball).mpr (Or.inl rfl)))
      (hgood _ hpball hpne ((hs _ hpball).mpr (Or.inr rfl)))
      (c 0) ⟨0,mem_ball_self hr,rfl⟩

/-- Actual global pi-one isomorphism for a closed connected normal image,
from one regular local-nullity seed. All other local nullity and all global
kernel and surjectivity facts are conclusions of the proof. -/
theorem complement_bijective_of_one_regular_seed
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) (f : C(N,M)) {D : Set N} (hD : D.Finite)
    (hclosed : IsClosed (range f))
    (hchart : ∀ x ∉ D, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hatlas : ∀ x ∈ range f, ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) M) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ range f ↔ p ∈ NormalChartBasis.sheets crossing)
    (hseed : ∃ x ∉ D, Good (range f) (f x)) (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (range f)ᶜ) x) := by
  exact complement_bijective_of_good hclosed (chartBasis_of_normal_atlas (range f) hatlas)
    (good_everywhere_of_one_regular_seed hdim f hD hchart hatlas hseed) x

/-- Geometric-dual complement theorem for a closed connected
boundaryless normal image. Its only dual input is an actual sphere with
one intersection and an actual full normal-disk patch at a regular point.
There is NO assumed nullhomotopy, normal tube, global kernel, or pi-one
surjectivity in this statement. Algebraic-dual improvement and proper
boundary charts remain separate parts of Freedman's Lemma 3.1. -/
theorem complement_bijective_of_geometric_dual
    [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [ConnectedSpace N]
    (hdim : 1 < Module.rank ℝ E) (f : C(N,M)) {D : Set N} (hD : D.Finite)
    (hclosed : IsClosed (range f))
    (hchart : ∀ x ∉ D, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hatlas : ∀ x ∈ range f, ∃ (c : OpenPartialHomeomorph (ℂ × ℂ) M) (crossing : Bool),
      (0 : ℂ × ℂ) ∈ c.source ∧ c 0 = x ∧
      ∀ p ∈ c.source, c p ∈ range f ↔ p ∈ NormalChartBasis.sheets crossing)
    (q : N) (hq : q ∉ D) {r : ℝ} (hr : 0 < r)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ range f ↔ p.2 = 0)
    (hbase : f q = c 0) (a : CoreReembedding.NormalCrossingMeridians.Radius r)
    (dual : C(CoreReembedding.GeometricDualMeridian.Sphere,M))
    (σ : C(CoreReembedding.GeometricDualMeridian.Disk a.val,
      CoreReembedding.GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ z, dual z ∈ range f ↔
      z = σ (CoreReembedding.GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w, dual (σ w) = c (0,(w : ℂ)))
    (x : ↥((range f)ᶜ : Set M)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient (range f)ᶜ) x) := by
  apply complement_bijective_of_one_regular_seed hdim f hD hclosed hchart hatlas _ x
  refine ⟨q,hq,?_⟩
  rw [hbase]
  exact LocalNormalMeridianNullity.good_of_geometric_dual hr (range f) c hsource hsheets
    a dual σ hσ hdual hpatch

end Poincare4D.ComplementMeridians.NormalImmersionComplement



