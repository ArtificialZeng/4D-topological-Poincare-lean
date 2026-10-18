import SourceDiskSide
import ActualArcDiskClearing
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Actual relative source chart on the closed disk.  The side equivalence
has already been proved from the real outward derivative.  Restriction to
the two closed sides constructs a genuine open partial homeomorphism, not
an asserted chart field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold

/-- Restrict an actual open chart to closed subspaces whose membership it
really identifies. Its source and target remain open in those subspaces. -/
def pairRestriction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    [Nonempty S] [Nonempty T]
    (hside : ∀ x∈e.source,x∈S ↔ e x∈T) : OpenPartialHomeomorph S T := by
  classical
  let F : S → T := fun x => if hx : x.val∈e.source then
    ⟨e x.val,(hside x.val hx).mp x.property⟩ else Classical.arbitrary T
  let G : T → S := fun y => if hy : y.val∈e.target then
    ⟨e.symm y.val,(hside (e.symm y.val) (e.map_target hy)).mpr
      ((e.right_inv hy).symm ▸ y.property)⟩ else Classical.arbitrary S
  exact {
    toFun := F
    invFun := G
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := by
      intro x hx
      change x.val∈e.source at hx
      change (F x).val∈e.target
      simpa only [F,dite_eq_left hx] using e.map_source hx
    map_target' := by
      intro y hy
      change y.val∈e.target at hy
      change (G y).val∈e.source
      simpa only [G,dite_eq_left hy] using e.map_target hy
    left_inv' := by
      intro x hx
      change x.val∈e.source at hx
      apply Subtype.ext
      simp only [F,dite_eq_left hx,G,dite_eq_left (e.map_source hx)]
      exact e.left_inv hx
    right_inv' := by
      intro y hy
      change y.val∈e.target at hy
      apply Subtype.ext
      simp only [G,dite_eq_left hy,F,dite_eq_left (e.map_target hy)]
      exact e.right_inv hy
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun x : (Subtype.val ⁻¹' e.source : Set S) => e x.val.val) :=
        e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)
      have he (x : (Subtype.val ⁻¹' e.source : Set S)) : e x.val.val=(F x.val).val := by
        dsimp only [F]
        rw [dite_eq_left (show x.val.val∈e.source from x.property)]
      exact (hc.congr he).subtype_mk _
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun y : (Subtype.val ⁻¹' e.target : Set T) => e.symm y.val.val) :=
        e.symm.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun y => y.property)
      have he (y : (Subtype.val ⁻¹' e.target : Set T)) : e.symm y.val.val=(G y.val).val := by
        dsimp only [G]
        rw [dite_eq_left (show y.val.val∈e.target from y.property)]
      exact (hc.congr he).subtype_mk _
  }

abbrev UnitSourceDisk := ↥(Metric.closedBall (0 : Plane) 1)
abbrev SourceHalfPlane := CoreReembedding.ActualArcDiskClearing.AuxiliaryHalfPlane

/-- The normalized source chart restricted to the actual disk has exact
inverse coordinates, including the entire boundary edge. -/
theorem exists_halfplane_chart_of_source_side
    (σ : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (V : Set Plane) (hV : IsOpen V) (hVσ : V⊆σ.source)
    (hside : ∀ z∈V,‖σ z‖≤1 ↔ z.re≤1) :
    ∃ d : OpenPartialHomeomorph UnitSourceDisk SourceHalfPlane,
      (∀ p∈d.source,σ (d p).val=p.val) ∧
      (∀ z∈V,z.re≤1 → ∃ p : UnitSourceDisk,
        p.val=σ z ∧ p∈d.source ∧ (d p).val=z) := by
  let : Nonempty ↥(closedBall (0 : Plane) 1) := ⟨⟨0,by simp⟩⟩
  let : Nonempty ↥({z : Plane | z.re≤1} : Set Plane) := ⟨⟨0,by norm_num⟩⟩
  let e := σ.toOpenPartialHomeomorph.restrOpen V hV
  have he_source : e.source=V := by
    change σ.source∩V=V
    exact inter_eq_right.mpr hVσ
  have he_side : ∀ z∈e.source,z∈({z : Plane | z.re≤1} : Set Plane) ↔
      e z∈closedBall (0 : Plane) 1 := by
    intro z hz
    have hv : z∈V := he_source ▸ hz
    change z.re≤1 ↔ dist (e z) 0≤1
    rw [dist_zero_right]
    exact (hside z hv).symm
  let q := pairRestriction e ({z : Plane | z.re≤1} : Set Plane) (closedBall (0 : Plane) 1) he_side
  refine ⟨q.symm,?_,?_⟩
  · intro p hp
    have hy : p.val∈e.target := hp
    change σ ((q.symm p).val)=p.val
    have he : (q.symm p).val=e.symm p.val := by
      change (q.invFun p).val=e.invFun p.val
      dsimp only [q,pairRestriction]
      rw [dite_eq_left hy]
      rfl
    rw [he]
    exact e.right_inv hy
  · intro z hz hzr
    let x : SourceHalfPlane := ⟨z,hzr⟩
    have hx : x∈q.source := by
      change z∈e.source
      exact he_source.symm ▸ hz
    refine ⟨q x,?_,q.map_source hx,?_⟩
    · change (q.toFun x).val=e.toFun x.val
      dsimp only [q,pairRestriction]
      rw [dite_eq_left (show x.val∈e.source from hx)]
      rfl
    · exact congrArg Subtype.val (q.left_inv hx)

/-- For the actual normalized unit disk, the half-plane chart is constructed
from the actual inside arc, literal circle boundary and nonzero actual
radial derivative. It is not supplied as a hypothesis. -/
theorem exists_normalized_disk_halfplane_chart
    (σ : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hσ : ContDiff ℝ ∞ (σ : Plane → Plane))
    (α : ℝ → Plane) (hα : ContDiff ℝ ∞ α)
    (haxis : ∀ t : ℝ,σ (t : Plane)=α t)
    (hsource : ∀ t∈Icc (0 : ℝ) 1,(t : Plane)∈σ.source)
    (hinside : ∀ t∈Ico (0 : ℝ) 1,‖α t‖<1)
    (hb : ∀ u : ℝ,‖σ (1+(u : Plane)*Complex.I)‖=1)
    (htrans : deriv (fun t : ℝ => Complex.normSq (α t)) 1≠0) :
    ∃ d : OpenPartialHomeomorph UnitSourceDisk SourceHalfPlane,
      (∀ p∈d.source,σ (d p).val=p.val) ∧
      (∀ t∈Icc (0 : ℝ) 1,∃ p : UnitSourceDisk,
        p.val=α t ∧ p∈d.source ∧ (d p).val=(t : Plane)) := by
  obtain ⟨V,hV,hVσ,hVa,hside⟩ := exists_whole_normalized_disk_side σ hσ α hα haxis hsource hinside hb htrans
  obtain ⟨d,hd,hparam⟩ := exists_halfplane_chart_of_source_side σ V hV hVσ hside
  refine ⟨d,hd,?_⟩
  intro t ht
  obtain ⟨p,hp,hpd,hpt⟩ := hparam (t : Plane) (hVa t ht) (by simpa using ht.2)
  exact ⟨p,hp.trans (haxis t),hpd,hpt⟩

end Poincare4D.CleanArcRealization
