import B7RetainedPatches
import B7RetainedFlat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped BigOperators ContDiff ContinuousMap
namespace Poincare4D.B7RetainedScale

open FiniteBranchingPlumbingTower (LevelTree)
open B7Thinning B7Theorem42Actual
open DifferentialGeometry.Topology
open B7Parent (NormalDisk)

variable {Q : LevelTree} (D : RootRooms Q)

def innerRadius (k : RootPort Q) : ℝ := (2 * delta Q k + D.radius k) / 3
def outerRadius (k : RootPort Q) : ℝ := (delta Q k + 2 * D.radius k) / 3

theorem cutoff_radii (k : RootPort Q) :
    0 < delta Q k ∧ delta Q k < innerRadius D k ∧ innerRadius D k < outerRadius D k ∧
      outerRadius D k < D.radius k := by
  have hd := (collar Q k).ε_pos.trans (collar Q k).ε_lt
  refine ⟨hd,?_,?_,?_⟩ <;> dsimp [innerRadius,outerRadius] <;> linarith [D.lower k]

def correction (k : RootPort Q) (p : RootPositive Q) : ℝ := by
  classical
  exact if h : p ∈ carrier D k then
    let z := (coords D k ⟨p,h⟩).2.val
    weight (innerRadius D k) (outerRadius D k) z * (flat (seamRadius Q k) z - (OldScale Q).scale p)
  else 0

theorem correction_on (k : RootPort Q) (p : carrier D k) :
    correction D k p.val =
      weight (innerRadius D k) (outerRadius D k) (coords D k p).2.val *
        (flat (seamRadius Q k) (coords D k p).2.val - (OldScale Q).scale p.val) := by
  classical
  rw [correction,dite_eq_left p.property]

theorem correction_off (k : RootPort Q) {p : RootPositive Q} (hp : p ∉ carrier D k) :
    correction D k p = 0 := by
  classical
  rw [correction,dite_eq_right hp]

theorem correction_zero_outer (k : RootPort Q) (p : carrier D k)
    (hp : outerRadius D k ≤ ‖(coords D k p).2.val‖) :
    correction D k p.val = 0 := by
  obtain ⟨hd,hi,ho,_⟩ := cutoff_radii D k
  rw [correction_on D k p,weight_zero (hd.trans hi).le ho hp,zero_mul]

theorem correction_zero_outside_open (k : RootPort Q) {p : RootPositive Q}
    (hp : p ∉ openCarrier D k) : correction D k p = 0 := by
  by_cases hc : p ∈ carrier D k
  · let b : carrier D k := ⟨p,hc⟩
    have hn : ¬ ‖(coords D k b).2.val‖ < D.radius k := by
      intro hr
      have h := (point_open_iff D k (coords D k b)).2 hr
      rw [point_coords D k b] at h
      exact hp h
    exact correction_zero_outer D k b ((cutoff_radii D k).2.2.2.le.trans (le_of_not_gt hn))
  · exact correction_off D k hc

theorem continuous_correction (k : RootPort Q) : Continuous (correction D k) := by
  have hS : ContinuousOn (correction D k) (carrier D k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hz : Continuous (fun p : carrier D k => (coords D k p).2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_coords D k))
    have hw := (weight_smooth (innerRadius D k) (outerRadius D k)).continuous.comp hz
    have hf := (flat_smooth (seamRadius Q k)).continuous.comp hz
    have ho := (OldScale Q).scale.continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : carrier D k → RootPositive Q))
    convert hw.mul (hf.sub ho) using 1
    funext p
    exact correction_on D k p
  have hT : ContinuousOn (correction D k) (openCarrier D k)ᶜ :=
    continuousOn_const.congr (fun _ hp => correction_zero_outside_open D k hp)
  have hu : carrier D k ∪ (openCarrier D k)ᶜ = univ := by
    ext p
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases h : p ∈ openCarrier D k
    · exact Or.inl (openCarrier_subset D k h)
    · exact Or.inr h
  have h := hS.union_of_isClosed hT (closed_carrier D k) (open_openCarrier D k).isClosed_compl
  rw [hu,continuousOn_univ] at h
  exact h

def pastedScale (p : RootPositive Q) : ℝ :=
  (OldScale Q).scale p + ∑ k : RootPort Q, correction D k p

theorem pastedScale_on (k : RootPort Q) (p : carrier D k) :
    pastedScale D p.val = (OldScale Q).scale p.val + correction D k p.val := by
  classical
  unfold pastedScale
  rw [Finset.sum_eq_single k]
  · intro j _ hne
    apply correction_off D j
    intro hj
    exact disjoint_left.mp (disjoint_carrier D hne) hj p.property
  · simp

theorem pastedScale_off {p : RootPositive Q} (hp : ∀ k, p ∉ carrier D k) :
    pastedScale D p = (OldScale Q).scale p := by
  unfold pastedScale
  rw [Finset.sum_eq_zero (fun k _ => correction_off D k (hp k)),add_zero]

theorem continuous_pastedScale : Continuous (pastedScale D) :=
  (OldScale Q).scale.continuous.add
    (continuous_finsetSum _ fun k _ => continuous_correction D k)

theorem pastedScale_bounds_and_locus (p : RootPositive Q) :
    (0 < pastedScale D p ∧ pastedScale D p ≤ 1) ∧
      (pastedScale D p = 1 ↔ p ∈ Retained Q) := by
  classical
  by_cases h : ∃ k, p ∈ carrier D k
  · obtain ⟨k,hk⟩ := h
    let u : carrier D k := ⟨p,hk⟩
    let z := (coords D k u).2.val
    let w := weight (innerRadius D k) (outerRadius D k) z
    let a := (OldScale Q).scale p
    let b := flat (seamRadius Q k) z
    have he : pastedScale D p = a + w * (b-a) :=
      (pastedScale_on D k u).trans (congrArg (a + ·) (correction_on D k u))
    have hab : a = 1 ↔ b = 1 := by
      change (OldScale Q).scale p = 1 ↔ flat (seamRadius Q k) z = 1
      have hδ : 0 < delta Q k := (cutoff_radii D k).1
      rw [(OldScale Q).eq_one,flat_eq_one (by unfold seamRadius; positivity)]
      change p ∈ Retained Q ↔ ‖(coords D k u).2.val‖ ≤ seamRadius Q k
      have h := point_retained_iff D k (coords D k u)
      rw [point_coords D k u] at h
      exact h
    have ha : 0 < a ∧ a ≤ 1 := ⟨(OldScale Q).pos p,(OldScale Q).le_one p⟩
    have hb : 0 < b ∧ b ≤ 1 := flat_bounds _ _
    have hw : 0 ≤ w ∧ w ≤ 1 := weight_bounds _ _ _
    rw [he]
    exact ⟨blend_bounds ha hb hw,(blend_eq_one ha.2 hb.2 hw hab).trans ((OldScale Q).eq_one p)⟩
  · have h' : ∀ k, p ∉ carrier D k := fun k hk => h ⟨k,hk⟩
    rw [pastedScale_off D h']
    exact ⟨⟨(OldScale Q).pos p,(OldScale Q).le_one p⟩,(OldScale Q).eq_one p⟩

/-- The replacement is continuous on the entire original positive boundary,
and its scale-one set is exactly the original retained set. -/
def replacement : RootScale Q (Retained Q) :=
  ⟨⟨pastedScale D,continuous_pastedScale D⟩,
    fun p => (pastedScale_bounds_and_locus D p).1.1,
    fun p => (pastedScale_bounds_and_locus D p).1.2,
    fun p => (pastedScale_bounds_and_locus D p).2⟩

theorem replacement_inner (k : RootPort Q) (p : loopCircle × NormalDisk (D.radius k))
    (hp : ‖p.2.val‖ ≤ innerRadius D k) :
    (replacement D).scale (point D k p) = flat (seamRadius Q k) p.2.val := by
  let q : carrier D k := ⟨point D k p,point_mem D k p⟩
  change pastedScale D q.val = _
  rw [pastedScale_on D k q,correction_on D k q]
  have hc : coords D k q = p := coords_point D k p
  rw [hc]
  obtain ⟨hδ,hi,ho,_⟩ := cutoff_radii D k
  rw [weight_one (hδ.trans hi).le ho hp,one_mul]
  ring

theorem replacement_outer (k : RootPort Q) (p : loopCircle × NormalDisk (D.radius k))
    (hp : outerRadius D k ≤ ‖p.2.val‖) :
    (replacement D).scale (point D k p) = (OldScale Q).scale (point D k p) := by
  let q : carrier D k := ⟨point D k p,point_mem D k p⟩
  change pastedScale D q.val = _
  rw [pastedScale_on D k q,correction_zero_outer D k q ?_,add_zero]
  · rwa [coords_point D k p]

end Poincare4D.B7RetainedScale
