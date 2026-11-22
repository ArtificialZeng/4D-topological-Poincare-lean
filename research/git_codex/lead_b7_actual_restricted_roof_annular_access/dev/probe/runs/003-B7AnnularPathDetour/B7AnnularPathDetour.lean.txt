import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic

/-! First and last crossing replacement with endpoint control. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
namespace Poincare4D.B7AnnularAccess

private theorem left_neighbor {V : Set ℝ} (hV : IsOpen V) {t : ℝ} (ht : t ∈ V) :
    ∃ s ∈ V, s < t := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hV t ht
  refine ⟨t-r/2,hsub ?_,by linarith⟩
  rw [mem_ball, Real.dist_eq]
  have he : t-r/2-t = -(r/2) := by ring
  rw [he, abs_neg, abs_of_pos (by linarith : 0 < r/2)]
  linarith

private theorem right_neighbor {V : Set ℝ} (hV : IsOpen V) {t : ℝ} (ht : t ∈ V) :
    ∃ s ∈ V, t < s := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hV t ht
  refine ⟨t+r/2,hsub ?_,by linarith⟩
  rw [mem_ball, Real.dist_eq]
  have he : t+r/2-t = r/2 := by ring
  rw [he, abs_of_pos (by linarith : 0 < r/2)]
  linarith

/-- Connect the given endpoints by keeping the segments before the first and after the last
meeting with the closed set, and joining those two boundary points in its frontier piece. -/
theorem joinedIn_remove_open {X : Type} [TopologicalSpace X] {S U K : Set X} {x y : X}
    (h : JoinedIn S x y) (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K)
    (hB : IsPathConnected (K \ U)) (hKS : K ⊆ S) (hx : x ∉ K) (hy : y ∉ K) :
    JoinedIn (S \ U) x y := by
  rcases h with ⟨γ,hγ⟩
  let T : Set ℝ := (Icc 0 1) ∩ γ.extend ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage γ.continuous_extend)
  by_cases hne : T.Nonempty
  · obtain ⟨a,ha⟩ := hT.exists_isLeast hne
    obtain ⟨b,hb⟩ := hT.exists_isGreatest hne
    have ha0 : 0 < a := ha.1.1.1.lt_of_ne (by
      intro he
      have haK := ha.1.2
      change γ.extend a ∈ K at haK
      rw [← he, γ.extend_zero] at haK
      exact hx haK)
    have hb1 : b < 1 := hb.1.1.2.lt_of_ne (by
      intro he
      have hbK := hb.1.2
      change γ.extend b ∈ K at hbK
      rw [he, γ.extend_one] at hbK
      exact hy hbK)
    have haU : γ.extend a ∉ U := by
      intro hu
      obtain ⟨t,ht,hta⟩ := left_neighbor
        ((hU.preimage γ.continuous_extend).inter isOpen_Ioi) (show a ∈ γ.extend ⁻¹' U ∩ Ioi 0 from ⟨hu,ha0⟩)
      exact (not_lt_of_ge (ha.2 (show t ∈ T from
        ⟨⟨ht.2.le,hta.le.trans ha.1.1.2⟩,hUK ht.1⟩))) hta
    have hbU : γ.extend b ∉ U := by
      intro hu
      obtain ⟨t,ht,hbt⟩ := right_neighbor
        ((hU.preimage γ.continuous_extend).inter isOpen_Iio) (show b ∈ γ.extend ⁻¹' U ∩ Iio 1 from ⟨hu,hb1⟩)
      exact (not_lt_of_ge (hb.2 (show t ∈ T from
        ⟨⟨hb.1.1.1.trans hbt.le,ht.2.le⟩,hUK ht.1⟩))) hbt
    let a' : I := ⟨a,ha.1.1⟩
    let b' : I := ⟨b,hb.1.1⟩
    have hpa : γ a' ∈ K \ U := by
      rw [← γ.extend_extends' a']
      exact ⟨ha.1.2,haU⟩
    have hpb : γ b' ∈ K \ U := by
      rw [← γ.extend_extends' b']
      exact ⟨hb.1.2,hbU⟩
    have hfirst : JoinedIn (S \ U) x (γ a') := by
      refine ⟨(γ.subpath 0 a').cast γ.source.symm rfl,?_⟩
      intro t
      rw [Path.cast_coe]
      have ht := mem_range_self (f := γ.subpath 0 a') t
      rw [γ.range_subpath_of_le 0 a' a'.property.1] at ht
      obtain ⟨v,hv,hev⟩ := ht
      rw [← hev]
      refine ⟨hγ v,?_⟩
      intro hU'
      have hT' : (v : ℝ) ∈ T := ⟨v.property, by
        change γ.extend v.val ∈ K
        rw [γ.extend_extends' v]
        exact hUK hU'⟩
      have he : v = a' := Subtype.ext (le_antisymm hv.2 (ha.2 hT'))
      exact hpa.2 (he ▸ hU')
    have hlast : JoinedIn (S \ U) (γ b') y := by
      refine ⟨(γ.subpath b' 1).cast rfl γ.target.symm,?_⟩
      intro t
      rw [Path.cast_coe]
      have ht := mem_range_self (f := γ.subpath b' 1) t
      rw [γ.range_subpath_of_le b' 1 b'.property.2] at ht
      obtain ⟨v,hv,hev⟩ := ht
      rw [← hev]
      refine ⟨hγ v,?_⟩
      intro hU'
      have hT' : (v : ℝ) ∈ T := ⟨v.property, by
        change γ.extend v.val ∈ K
        rw [γ.extend_extends' v]
        exact hUK hU'⟩
      have he : v = b' := Subtype.ext (le_antisymm (hb.2 hT') hv.1)
      exact hpb.2 (he ▸ hU')
    exact (hfirst.trans ((hB.joinedIn _ hpa _ hpb).mono (fun _ hq => ⟨hKS hq.1,hq.2⟩))).trans hlast
  · exact ⟨γ,fun t => ⟨hγ t,fun hu => hne ⟨t.val,t.property,by
      change γ.extend t.val ∈ K
      rw [γ.extend_extends' t]
      exact hUK hu⟩⟩⟩

/-- The replacement preserves avoidance of every earlier cut, since the closed rooms are disjoint. -/
theorem joinedIn_remove_finite {X ι : Type} [TopologicalSpace X] [Finite ι]
    (U K : ι → Set X) {x y : X} (h : Joined x y)
    (hu : ∀ i, IsOpen (U i)) (hk : ∀ i, IsClosed (K i)) (sub : ∀ i, U i ⊆ K i)
    (hb : ∀ i, IsPathConnected (K i \ U i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (hx : ∀ i, x ∉ K i) (hy : ∀ i, y ∉ K i) :
    JoinedIn (⋂ i, (U i)ᶜ) x y := by
  classical
  let := Fintype.ofFinite ι
  have step (F : Finset ι) : JoinedIn (⋂ i ∈ F, (U i)ᶜ) x y := by
    induction F using Finset.induction_on with
    | empty =>
      rcases h with ⟨p⟩
      exact ⟨p,fun t => by simp⟩
    | @insert i F hi ih =>
      have hKS : K i ⊆ ⋂ j ∈ F, (U j)ᶜ := by
        intro z hz
        refine mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_
        intro huj
        have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
        exact (disjoint_left.mp (hd hij)) hz (sub j huj)
      refine (joinedIn_remove_open ih (hu i) (hk i) (sub i) (hb i) hKS (hx i) (hy i)).mono ?_
      rintro z ⟨hold,hnew⟩
      refine mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact mem_iInter.mp (mem_iInter.mp hold j) hj
  exact (step Finset.univ).mono fun _ hm => mem_iInter.mpr fun i =>
    mem_iInter.mp (mem_iInter.mp hm i) (Finset.mem_univ _)

end Poincare4D.B7AnnularAccess
