import FiniteNormalChartKernel
import NormalChartBasis

/-! Propagation of meridian nullity within an actual regular chart. A
single good surface point suffices: arbitrarily small normal circles at
that point still generate the entire regular-chart complement group. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology ContinuousMap

namespace Poincare4D.ComplementMeridians.NormalChartNullityPropagation
open CoreReembedding.NormalCrossingMeridians FiniteOuterTorusTwist
open DifferentialGeometry.Topology
open FiniteNormalChartKernel FiniteNormalChartSurjectivity
open DifferentialGeometry.Topology.VanKampen
variable {M : Type*} [TopologicalSpace M]

/-- Local nullity is an ambient-neighborhood property. It will be
propagated along the actual connected regular surface, not postulated
separately at every normal chart. -/
def Good (S : Set M) (p : M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
    ∀ (z : ↑(Sᶜ ∩ W)) (g : FundamentalGroup (↑(Sᶜ ∩ W)) z),
      FundamentalGroup.map (interToLeft Sᶜ W) z g = 1

theorem isOpen_good (S : Set M) : IsOpen {p | Good S p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨W,hW,hp,hkill⟩
  exact Filter.mem_of_superset (hW.mem_nhds hp) (fun q hq => ⟨W,hW,hq,hkill⟩)

abbrev RegularModel (r : ℝ) := ball (0 : ℂ) r × PuncturedDisk r

def regularComplementMap {r : ℝ} (S : Set M)
    (f : C(ball (0 : ℂ) r × ball (0 : ℂ) r, M))
    (havoid : ∀ p, (p.2 : ℂ) ≠ 0 → f p ∉ S) : C(RegularModel r, ↥(Sᶜ : Set M)) where
  toFun p := ⟨f (p.1,p.2.val), havoid _ p.2.property⟩
  continuous_toFun := (f.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Every loop in the regular normal model dies as soon as ONE point of
its central sheet has a neighborhood whose complement loops die. The
small normal circle is explicitly chosen inside that neighborhood; its
surjectivity onto the entire model group is proved by polar coordinates. -/
theorem regular_model_nullity_of_good {r : ℝ} (hr : 0 < r) (S : Set M)
    (f : C(ball (0 : ℂ) r × ball (0 : ℂ) r, M))
    (havoid : ∀ p, (p.2 : ℂ) ≠ 0 → f p ∉ S)
    (q : ball (0 : ℂ) r)
    (hgood : Good S (f (q, ⟨0, mem_ball_self hr⟩))) :
    ∀ (z : RegularModel r) (g : FundamentalGroup (RegularModel r) z),
      FundamentalGroup.map (regularComplementMap S f havoid) z g = 1 := by
  obtain ⟨W,hW,hqW,hkill⟩ := hgood
  let zero : ball (0 : ℂ) r := ⟨0, mem_ball_self hr⟩
  let line : C(ball (0 : ℂ) r, M) :=
    f.comp ((ContinuousMap.const _ q).prodMk (ContinuousMap.id _))
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp (hW.preimage line.continuous) zero hqW
  let a : Radius r := ⟨min (r/2) (ε/2), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith)⟩
  have haε : a.val < ε := (min_le_right _ _).trans_lt (by linarith)
  have hcircle (θ : loopCircle) : f (q, (meridian a θ).val) ∈ W := by
    apply hεW
    change dist ((meridian a θ).val : ℂ) 0 < ε
    rw [dist_zero_right, meridian_formula, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos a.property.1, Circle.norm_coe, mul_one]
    exact haε
  let circle : C(loopCircle, ↑(Sᶜ ∩ W)) :=
    ⟨fun θ => ⟨f (q,(meridian a θ).val), havoid _ (meridian a θ).property, hcircle θ⟩,
      (f.continuous.comp (continuous_const.prodMk
        (continuous_subtype_val.comp (meridian a).continuous))).subtype_mk _⟩
  let normal := (ContinuousMap.const loopCircle q).prodMk (meridian a)
  let F := regularComplementMap S f havoid
  have hgen : FundamentalGroup.map F (q, meridian a 0)
      (FundamentalGroup.map normal 0 circleGenerator) = 1 := by
    have he := congrArg (fun k => k circleGenerator) (map_comp normal F 0)
    have he' := congrArg (fun k => k circleGenerator) (map_comp circle (interToLeft Sᶜ W) 0)
    exact he.symm.trans (he'.trans (hkill (circle 0) (FundamentalGroup.map circle 0 circleGenerator)))
  let : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr⟩
  let : ContractibleSpace (Radius r) := (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨a, a.property⟩
  let : PathConnectedSpace (PuncturedDisk r) := (coordinates r).symm.pathConnectedSpace
  have hbase : ∀ g : FundamentalGroup (RegularModel r) (q, meridian a 0),
      FundamentalGroup.map F (q, meridian a 0) g = 1 := by
    intro g
    obtain ⟨n, rfl⟩ := product_right_generated q a g
    rw [map_zpow, hgen, one_zpow]
  intro z
  exact trivial_at_other_basepoint F (PathConnectedSpace.somePath (q, meridian a 0) z) hbase

/-- One-dimensional normal-disk version. A good center kills every
normal loop, at every nonzero normal basepoint and every radius. -/
theorem normal_disk_nullity_of_good {r : ℝ} (hr : 0 < r) (S : Set M)
    (f : C(ball (0 : ℂ) r,M))
    (havoid : ∀ w : ball (0 : ℂ) r, (w : ℂ) ≠ 0 → f w ∉ S)
    (hgood : Good S (f ⟨0,mem_ball_self hr⟩)) :
    ∀ (z : PuncturedDisk r) (g : FundamentalGroup (PuncturedDisk r) z),
      FundamentalGroup.map
        (⟨fun w : PuncturedDisk r => (⟨f w.val,havoid w.val w.property⟩ : ↥(Sᶜ : Set M)),
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(PuncturedDisk r,↥(Sᶜ : Set M))) z g = 1 := by
  let zero : ball (0 : ℂ) r := ⟨0,mem_ball_self hr⟩
  let F := f.comp (⟨Prod.snd, continuous_snd⟩ : C(ball (0 : ℂ) r × ball (0 : ℂ) r,ball (0 : ℂ) r))
  have hav : ∀ p, (p.2 : ℂ) ≠ 0 → F p ∉ S := fun p hp => havoid p.2 hp
  have h := regular_model_nullity_of_good hr S F hav zero hgood
  let i := (ContinuousMap.const (PuncturedDisk r) zero).prodMk (ContinuousMap.id _)
  intro z g
  have he := congrArg (fun k => k g) (map_comp i (regularComplementMap S F hav) z)
  exact he.trans (h (i z) (FundamentalGroup.map i z g))

/-- The actual chart map on the whole bidisk, including its central sheet. -/
def chartBidisk {r : ℝ} (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source) :
    C(ball (0 : ℂ) r × ball (0 : ℂ) r, M) where
  toFun p := c (p.1.val,p.2.val)
  continuous_toFun := c.continuousOn.comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val) (fun p => hsource (by
      simpa only [mem_ball_zero_iff,Prod.norm_mk,max_lt_iff] using
        And.intro (mem_ball_zero_iff.mp p.1.property) (mem_ball_zero_iff.mp p.2.property)))

theorem regular_chart_nullity_of_good {r : ℝ} (hr : 0 < r) (S : Set M)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ S ↔ p.2 = 0)
    {p : M} (hp : p ∈ S ∩ c '' ball (0 : ℂ × ℂ) r) (hgood : Good S p) :
    ∀ (z : ↑(Sᶜ ∩ c '' ball (0 : ℂ × ℂ) r))
      (g : FundamentalGroup (↑(Sᶜ ∩ c '' ball (0 : ℂ × ℂ) r)) z),
      FundamentalGroup.map (interToLeft Sᶜ (c '' ball (0 : ℂ × ℂ) r)) z g = 1 := by
  let V := c '' ball (0 : ℂ × ℂ) r
  let f := chartBidisk c hsource
  have havoid : ∀ q, (q.2 : ℂ) ≠ 0 → f q ∉ S := by
    intro q hq hS
    exact hq ((hsheets (q.1.val,q.2.val) (by
      simpa only [mem_ball_zero_iff,Prod.norm_mk,max_lt_iff] using
        And.intro (mem_ball_zero_iff.mp q.1.property) (mem_ball_zero_iff.mp q.2.property))).mp hS)
  obtain ⟨q,hq,hqp⟩ := hp.2
  have hqzero : q.2 = 0 := (hsheets q hq).mp (hqp ▸ hp.1)
  have hqr := max_lt_iff.mp (mem_ball_zero_iff.mp hq)
  let qbase : ball (0 : ℂ) r := ⟨q.1,mem_ball_zero_iff.mpr hqr.1⟩
  have hgoodq : Good S (f (qbase,⟨0,mem_ball_self hr⟩)) := by
    have he : f (qbase,⟨0,mem_ball_self hr⟩) = p := by
      change c (q.1,0) = p
      rw [← hqzero]
      exact hqp
    rwa [he]
  have hmodel := regular_model_nullity_of_good hr S f havoid qbase hgoodq
  let j : RegularModel r → ℂ × ℂ := fun q => (q.1.val,q.2.val.val)
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hjball (q : RegularModel r) : j q ∈ ball (0 : ℂ × ℂ) r := by
    simpa only [j,mem_ball_zero_iff,Prod.norm_mk,max_lt_iff] using
      And.intro (mem_ball_zero_iff.mp q.1.property) (mem_ball_zero_iff.mp q.2.val.property)
  have hf : IsEmbedding (fun q : RegularModel r => c (j q)) :=
    c.toPartialHomeomorph.isEmbedding_restrict.comp
      (hj.codRestrict c.source (fun q => hsource (hjball q)))
  have hrange : range (fun q : RegularModel r => c (j q)) = Sᶜ ∩ V := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨havoid (q.1,q.2.val) q.2.property, ⟨j q,hjball q,rfl⟩⟩
    · rintro ⟨hx,q,hq,rfl⟩
      have hh := max_lt_iff.mp (mem_ball_zero_iff.mp hq)
      have hn : q.2 ≠ 0 := fun he => hx ((hsheets q hq).mpr he)
      exact ⟨(⟨q.1,mem_ball_zero_iff.mpr hh.1⟩,
        ⟨⟨q.2,mem_ball_zero_iff.mpr hh.2⟩,hn⟩),rfl⟩
  let e : RegularModel r ≃ₜ (↑(Sᶜ ∩ V)) :=
    hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  intro z
  obtain ⟨z',rfl⟩ := e.surjective z
  intro g
  obtain ⟨g',rfl⟩ := (homeomorph_map_bijective e z').surjective g
  have he := congrArg (fun k => k g')
    (map_comp (⟨e,e.continuous⟩ : C(RegularModel r,↑(Sᶜ ∩ V))) (interToLeft Sᶜ V) z')
  exact he.symm.trans (hmodel z' g')

/-- One good surface point in an actual regular chart makes that entire
ambient chart good. This is the needed local propagation statement. -/
theorem good_entire_regular_chart {r : ℝ} (hr : 0 < r) (S : Set M)
    (c : OpenPartialHomeomorph (ℂ × ℂ) M)
    (hsource : ball (0 : ℂ × ℂ) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ S ↔ p.2 = 0)
    {p : M} (hp : p ∈ S ∩ c '' ball (0 : ℂ × ℂ) r) (hgood : Good S p) :
    ∀ q ∈ c '' ball (0 : ℂ × ℂ) r, Good S q := by
  intro q hq
  exact ⟨c '' ball (0 : ℂ × ℂ) r,
    c.isOpen_image_of_subset_source isOpen_ball hsource,hq,
    regular_chart_nullity_of_good hr S c hsource hsheets hp hgood⟩

/-- Propagate the single geometric-dual seed along an arbitrary connected
regular source. All local inputs are actual normal-form charts. There is
no meridian transport, loop-nullity, or fundamental-group hypothesis at
the other source points. -/
theorem good_on_connected_regular_source {N : Type*} [TopologicalSpace N]
    [PreconnectedSpace N] (S : Set M) (f : C(N,M))
    (hS : ∀ x, f x ∈ S)
    (hchart : ∀ x, ∃ (r : ℝ) (c : OpenPartialHomeomorph (ℂ × ℂ) M),
      0 < r ∧ ball (0 : ℂ × ℂ) r ⊆ c.source ∧
      (∀ p ∈ ball (0 : ℂ × ℂ) r, c p ∈ S ↔ p.2 = 0) ∧
      f x ∈ c '' ball (0 : ℂ × ℂ) r)
    (hseed : ∃ x, Good S (f x)) : ∀ x, Good S (f x) := by
  let A : Set N := {x | Good S (f x)}
  have hAopen : IsOpen A := (isOpen_good S).preimage f.continuous
  have hAclosed : IsClosed A := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨r,c,hr,hsource,hsheets,hxc⟩ := hchart x
    let V := c '' ball (0 : ℂ × ℂ) r
    have hV : IsOpen V := c.isOpen_image_of_subset_source isOpen_ball hsource
    obtain ⟨y,hyV,hyA⟩ := _root_.mem_closure_iff.mp hx
      (f ⁻¹' V) (hV.preimage f.continuous) hxc
    exact good_entire_regular_chart hr S c hsource hsheets ⟨hS y,hyV⟩ hyA (f x) hxc
  have he : A = univ := IsClopen.eq_univ ⟨hAclosed,hAopen⟩ hseed
  intro x
  exact (show x ∈ A from he.symm ▸ mem_univ x)

end Poincare4D.ComplementMeridians.NormalChartNullityPropagation


