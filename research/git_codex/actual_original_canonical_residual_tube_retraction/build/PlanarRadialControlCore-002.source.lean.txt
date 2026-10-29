import PlanarRadialHomotopyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
variable {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι)

lemma finite_positive_bound (b : ℝ) (hb : 0<b) :
    ∃ delta : ℝ,0<delta ∧ delta<b ∧ ∀ i,delta<P.radius i := by
  classical
  let : Finite ι := P.finite_index
  let : Fintype ι := Fintype.ofFinite ι
  have h : ∀ (s : Finset ι),∃ delta : ℝ,0<delta ∧ delta<b ∧ ∀ i∈s,delta<P.radius i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b/2,by linarith,by linarith,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨e,he0,heb,hes⟩ := ih
      refine ⟨min e (P.radius i/2),lt_min he0 (by linarith [P.radius_pos i]),
        (min_le_left _ _).trans_lt heb,?_⟩
      intro j hj
      obtain rfl|hj := Finset.mem_insert.mp hj
      · exact (min_le_right _ _).trans_lt (by linarith [P.radius_pos j])
      · exact (min_le_left _ _).trans_lt (hes j hj)
  obtain ⟨delta,hd0,hdb,hd⟩ := h Finset.univ
  exact ⟨delta,hd0,hdb,fun i => hd i (Finset.mem_univ _)⟩

lemma controlled_delta {W : Set ℂ} (hW : IsOpen W) (hAW : planarResidual P⊆W) :
    ∃ delta : ℝ,0<delta ∧ delta<outer/2 ∧ (∀ i,delta<P.radius i) ∧ planarCollar P delta⊆W := by
  obtain ⟨e,he0,he⟩ := (residual_compact P).exists_thickening_subset_open hW hAW
  obtain ⟨delta,hd0,hdb,hd⟩ := finite_positive_bound P (min e (outer/2))
    (lt_min he0 (by linarith [P.outer_pos]))
  have hde : delta<e := hdb.trans_le (min_le_left _ _)
  have hdo : delta<outer/2 := hdb.trans_le (min_le_right _ _)
  refine ⟨delta,hd0,hdo,hd,?_⟩
  intro z hz
  obtain ⟨hr,hdist⟩ := radial_range_distance P hd0 hd hz
  exact he (Metric.mem_thickening_iff.mpr ⟨radialRetractionV2 P z,hr,hdist.trans hde⟩)

lemma radial_continuous_on_collar {delta : ℝ} (hd : ∀ i,delta<P.radius i) :
    ContinuousOn (radialRetractionV2 P) (planarCollar P delta) := by
  classical
  unfold radialRetractionV2
  dsimp only
  apply ContinuousOn.add (outer_projection_continuous P.outer_pos).continuousOn
  apply continuousOn_finsetSum
  intro i _
  have hsub : planarCollar P delta⊆({P.center i}ᶜ:Set ℂ) :=
    fun _ hz => collar_ne_centers P hd hz i
  exact ((hole_projection_continuousOn P i).mono hsub).sub continuousOn_id

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.controlled_delta
#print axioms Poincare4D.ActualCanonicalResidualTubes.radial_continuous_on_collar
