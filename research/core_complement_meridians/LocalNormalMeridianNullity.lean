import NormalChartNullityPropagation
import GeometricDualMeridian
import Poincare4D.LoopMapTriviality

/-! Actual dual-sphere seed and actual crossing-chart nullity. The inputs
are whole normal-form charts and a real geometric dual patch; no loop
nullity is assumed at the seed or at the crossing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ComplementMeridians.LocalNormalMeridianNullity
open Set Metric Topology ContinuousMap
open CoreReembedding CoreReembedding.NormalCrossingMeridians
open AdjunctionGroupGeneration NormalChartNullityPropagation
open DifferentialGeometry.Topology
open FiniteNormalChartSurjectivity FiniteNormalChartKernel
open DifferentialGeometry.Topology.VanKampen
variable {M : Type*} [TopologicalSpace M]
abbrev Ambient := ℂ × ℂ

private theorem pair_mem_ball {r : ℝ} (z : ball (0 : ℂ) r) (w : ball (0 : ℂ) r) :
    (z.val,w.val) ∈ ball (0 : Ambient) r := by
  simpa only [mem_ball_zero_iff,Prod.norm_mk] using
    max_lt (mem_ball_zero_iff.mp z.property) (mem_ball_zero_iff.mp w.property)

def crossingMap {r : ℝ} (S : Set M) (c : OpenPartialHomeomorph Ambient M)
    (hsource : ball (0 : Ambient) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : Ambient) r, c p ∈ S ↔ p.1 = 0 ∨ p.2 = 0) :
    C(PuncturedDisk r × PuncturedDisk r,(Sᶜ : Set M)) where
  toFun p := ⟨c (p.1.val.val,p.2.val.val),fun h =>
    ((hsheets _ (pair_mem_ball p.1.val p.2.val)).mp h).elim p.1.property p.2.property⟩
  continuous_toFun := (c.continuousOn.comp_continuous
    (show Continuous (fun p : PuncturedDisk r × PuncturedDisk r => (p.1.val.val,p.2.val.val)) by fun_prop)
    (fun p => hsource (pair_mem_ball p.1.val p.2.val))).subtype_mk _

/-- Actual embedded model coordinates identify the ENTIRE chart
complement, and transport all its based loops. -/
private theorem image_nullity {P : Type*} [TopologicalSpace P] {r : ℝ}
    (S : Set M) (c : OpenPartialHomeomorph Ambient M)
    (hsource : ball (0 : Ambient) r ⊆ c.source)
    (j : C(P,Ambient)) (hj : IsEmbedding j) (hjball : ∀ p, j p ∈ ball (0 : Ambient) r)
    (J : C(P,(Sᶜ : Set M))) (hactual : ∀ p, (J p : M) = c (j p))
    (hrange : range (fun p => c (j p)) = Sᶜ ∩ c '' ball (0 : Ambient) r)
    (hmodel : KillsPi1 J) :
    ∀ (z : ↑(Sᶜ ∩ c '' ball (0 : Ambient) r)) (g : FundamentalGroup _ z),
      FundamentalGroup.map (interToLeft Sᶜ (c '' ball (0 : Ambient) r)) z g = 1 := by
  have hf : IsEmbedding (fun q : P => c (j q)) :=
    c.toPartialHomeomorph.isEmbedding_restrict.comp
      (hj.codRestrict c.source (fun q => hsource (hjball q)))
  let e : P ≃ₜ (↑(Sᶜ ∩ c '' ball (0 : Ambient) r)) :=
    hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have heq : (interToLeft Sᶜ (c '' ball (0 : Ambient) r)).comp (⟨e,e.continuous⟩ : C(P,_)) = J := by
    ext p
    exact (hactual p).symm
  have hk : KillsPi1 ((interToLeft Sᶜ (c '' ball (0 : Ambient) r)).comp
      (⟨e,e.continuous⟩ : C(P,_))) := by rw [heq]; exact hmodel
  intro z
  obtain ⟨z',rfl⟩ := e.surjective z
  intro g
  obtain ⟨g',rfl⟩ := (homeomorph_map_bijective e z').surjective g
  have he := congrArg (fun k => k g')
    (map_comp (⟨e,e.continuous⟩ : C(P,_)) (interToLeft Sᶜ (c '' ball (0 : Ambient) r)) z')
  exact he.symm.trans (hk z' g')

/-- A geometric dual provides a genuine Good seed in an actual regular
chart. The whole embedded disk patch on the sphere is identified with
literal normal coordinates; no nullhomotopy is an input. -/
theorem good_of_geometric_dual {r : ℝ} (hr : 0<r) (S : Set M)
    (c : OpenPartialHomeomorph Ambient M) (hsource : ball (0 : Ambient) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : Ambient) r, c p ∈ S ↔ p.2 = 0)
    (a : Radius r) (f : C(GeometricDualMeridian.Sphere,M))
    (σ : C(GeometricDualMeridian.Disk a.val,GeometricDualMeridian.Sphere))
    (hσ : Function.Injective σ)
    (hdual : ∀ x, f x ∈ S ↔ x = σ (GeometricDualMeridian.diskCenter a.property.1))
    (hpatch : ∀ w : GeometricDualMeridian.Disk a.val, f (σ w) = c (0,w.val)) :
    Good S (c 0) := by
  let F := chartBidisk c hsource
  have havoid : ∀ p, (p.2 : ℂ) ≠ 0 → F p ∉ S :=
    fun p hn hs => hn ((hsheets _ (pair_mem_ball p.1 p.2)).mp hs)
  let J := regularComplementMap S F havoid
  have hcircle : KillsPi1 (J.comp (regularMeridian hr a)) := by
    have heq : J.comp (regularMeridian hr a) =
        GeometricDualMeridian.normalMeridian a.property.1 S f σ hσ hdual := by
      ext θ
      exact (hpatch (GeometricDualMeridian.boundaryPoint a.property.1 θ)).symm
    rw [heq]
    exact killsPi1_of_nullhomotopic
      (GeometricDualMeridian.normalMeridian_free_nullhomotopic a.property.1 S f σ hσ hdual)
  let := (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  let := (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨a,a.property⟩
  let : PathConnectedSpace (PuncturedDisk r) := (coordinates r).symm.pathConnectedSpace
  have hmodel : KillsPi1 J := by
    apply killsPi1_of_at J (regularMeridian hr a 0)
    intro g
    obtain ⟨n,rfl⟩ := regular_complement_generated hr a g
    rw [map_zpow]
    have hc := congrArg (fun h => h circleGenerator) (map_comp (regularMeridian hr a) J 0)
    have hk := hc.symm.trans (hcircle 0 circleGenerator)
    change FundamentalGroup.map J (regularMeridian hr a 0) (regularClass hr a) = 1 at hk
    rw [hk,one_zpow]
  let j : C(RegularModel r,Ambient) := ⟨fun p => (p.1.val,p.2.val.val),by fun_prop⟩
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hrange : range (fun p => c (j p)) = Sᶜ ∩ c '' ball (0 : Ambient) r := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨havoid (p.1,p.2.val) p.2.property,⟨j p,pair_mem_ball p.1 p.2.val,rfl⟩⟩
    · rintro ⟨hx,p,hp,rfl⟩
      have hh := max_lt_iff.mp (mem_ball_zero_iff.mp hp)
      exact ⟨(⟨p.1,mem_ball_zero_iff.mpr hh.1⟩,
        ⟨⟨p.2,mem_ball_zero_iff.mpr hh.2⟩,fun he => hx ((hsheets p hp).mpr he)⟩),rfl⟩
  exact ⟨c '' ball (0 : Ambient) r,c.isOpen_image_of_subset_source isOpen_ball hsource,
    ⟨0,mem_ball_self hr,rfl⟩,
    image_nullity S c hsource j hj (fun p => pair_mem_ball p.1 p.2.val) J (fun _ => rfl) hrange hmodel⟩

/-- Two genuine Good points, one on each non-crossing axis, kill the
entire actual double-point chart. The two normal disks are literal slices
of the SAME chart, and their whole complements determine the two true
meridian classes. -/
theorem good_crossing_chart {r : ℝ} (hr : 0<r) (S : Set M)
    (c : OpenPartialHomeomorph Ambient M) (hsource : ball (0 : Ambient) r ⊆ c.source)
    (hsheets : ∀ p ∈ ball (0 : Ambient) r, c p ∈ S ↔ p.1 = 0 ∨ p.2 = 0)
    (a b : Radius r) (hgoodFirst : Good S (c (0,(b.val : ℂ))))
    (hgoodSecond : Good S (c ((a.val : ℂ),0))) :
    ∀ q ∈ c '' ball (0 : Ambient) r, Good S q := by
  let F := chartBidisk c hsource
  let A : C(ball (0 : ℂ) r,M) := F.comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (meridian b 0).val))
  let B : C(ball (0 : ℂ) r,M) := F.comp
    ((ContinuousMap.const _ (meridian a 0).val).prodMk (ContinuousMap.id _))
  have hAavoid : ∀ w : ball (0 : ℂ) r, (w : ℂ) ≠ 0 → A w ∉ S := by
    intro w hw hs
    have hh := (hsheets _ (pair_mem_ball w (meridian b 0).val)).mp hs
    exact hh.elim hw (meridian b 0).property
  have hBavoid : ∀ w : ball (0 : ℂ) r, (w : ℂ) ≠ 0 → B w ∉ S := by
    intro w hw hs
    have hh := (hsheets _ (pair_mem_ball (meridian a 0).val w)).mp hs
    exact hh.elim (meridian a 0).property hw
  have hA : Good S (A ⟨0,mem_ball_self hr⟩) := by
    change Good S (c (0,((meridian b 0).val : ℂ)))
    rw [meridian_zero]
    exact hgoodFirst
  have hB : Good S (B ⟨0,mem_ball_self hr⟩) := by
    change Good S (c (((meridian a 0).val : ℂ),0))
    rw [meridian_zero]
    exact hgoodSecond
  let JA : C(PuncturedDisk r,(Sᶜ : Set M)) := ⟨fun w => ⟨A w.val,hAavoid w.val w.property⟩,by fun_prop⟩
  let JB : C(PuncturedDisk r,(Sᶜ : Set M)) := ⟨fun w => ⟨B w.val,hBavoid w.val w.property⟩,by fun_prop⟩
  have hJA : KillsPi1 JA := normal_disk_nullity_of_good hr S A hAavoid hA
  have hJB : KillsPi1 JB := normal_disk_nullity_of_good hr S B hBavoid hB
  let J := crossingMap S c hsource hsheets
  have hfirst : KillsPi1 (J.comp (firstMeridian a b)) := hJA.precomp (meridian a)
  have hsecond : KillsPi1 (J.comp (secondMeridian a b)) := hJB.precomp (meridian b)
  let := (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨a,a.property⟩
  let : PathConnectedSpace (PuncturedDisk r) := (coordinates r).symm.pathConnectedSpace
  have hmodel : KillsPi1 J := by
    apply killsPi1_of_at J (meridian a 0,meridian b 0)
    intro g
    obtain ⟨n,m,rfl⟩ := crossing_complement_generated a b g
    rw [map_mul,map_zpow,map_zpow]
    have hc1 := congrArg (fun h => h circleGenerator) (map_comp (firstMeridian a b) J 0)
    have hc2 := congrArg (fun h => h circleGenerator) (map_comp (secondMeridian a b) J 0)
    have h1 := hc1.symm.trans (hfirst 0 circleGenerator)
    have h2 := hc2.symm.trans (hsecond 0 circleGenerator)
    change FundamentalGroup.map J (meridian a 0,meridian b 0) (firstClass a b) = 1 at h1
    change FundamentalGroup.map J (meridian a 0,meridian b 0) (secondClass a b) = 1 at h2
    rw [h1,h2,one_zpow,one_zpow,mul_one]
  let j : C(PuncturedDisk r × PuncturedDisk r,Ambient) :=
    ⟨fun p => (p.1.val.val,p.2.val.val),by fun_prop⟩
  have hj : IsEmbedding j := (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hrange : range (fun p => c (j p)) = Sᶜ ∩ c '' ball (0 : Ambient) r := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(J p).property,⟨j p,pair_mem_ball p.1.val p.2.val,rfl⟩⟩
    · rintro ⟨hx,p,hp,rfl⟩
      have hh := max_lt_iff.mp (mem_ball_zero_iff.mp hp)
      have hn : p.1≠0 ∧ p.2≠0 := not_or.mp (fun he => hx ((hsheets p hp).mpr he))
      exact ⟨(⟨⟨p.1,mem_ball_zero_iff.mpr hh.1⟩,hn.1⟩,
        ⟨⟨p.2,mem_ball_zero_iff.mpr hh.2⟩,hn.2⟩),rfl⟩
  intro q hq
  exact ⟨c '' ball (0 : Ambient) r,c.isOpen_image_of_subset_source isOpen_ball hsource,hq,
    image_nullity S c hsource j hj (fun p => pair_mem_ball p.1.val p.2.val) J (fun _ => rfl) hrange hmodel⟩

end Poincare4D.ComplementMeridians.LocalNormalMeridianNullity
