import RoundBands
import BetaCappingConstruction

/-! Exact band preservation by the relative sphere theorem: protecting the round walls
and using preconnected complementary pieces, a sphere approximant preserves the band.
This produces `BandMarking` and then `CappedLayer` on the sphere, with no assumed field. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaCappedLayers
open Poincare4D.BetaLocalization

/-- A homeomorphism agreeing with F where F avoids the walls maps a preconnected piece
into the same piece, once one point does. -/
theorem piece_stable {S : Type} [TopologicalSpace S] (F : S → S) (hF : Continuous F)
    (H : S ≃ₜ S) (U V : Set S) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : IsPreconnected U) (hcov : ∀ x, H x ∈ U → F x ∈ U ∪ V)
    (hw : ∀ x, H x ∈ U → ∃ z, H z ∈ U ∧ F z ∈ U) :
    ∀ x, H x ∈ U → F x ∈ U := by
  intro x hx
  have hs : IsPreconnected (H ⁻¹' U) := by
    rw [← H.image_symm]; exact hc.image _ H.symm.continuous.continuousOn
  obtain ⟨z,hz1,hz2⟩ := hw x hx
  exact hs.subset_left_of_subset_union (hU.preimage hF) (hV.preimage hF)
    (hUV.preimage F) (fun y hy => hcov y hy) ⟨z,hz1,hz2⟩ hx

theorem inradius {S : Type} [MetricSpace S] (U : Set S) (hU : IsOpen U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ U, ∃ y, ball y ε ⊆ U := by
  rcases U.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · exact ⟨1,one_pos,fun x hx => by simp [h] at hx⟩
  · obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hU y hy
    exact ⟨ε,hε,fun _ _ => ⟨y,hb⟩⟩

/-- One band with three preconnected open complementary pieces: a capped layer whose
protected set contains every point mapping to C or to the walls K. -/
theorem pieces_layer (F : C(DiagramSphere,DiagramSphere)) (hs : Function.Surjective F)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues F δ).Finite)
    (hND : IsNowhereDense (SingularValues F))
    (C : Set DiagramSphere) (hC : IsClosed C) (hreg : Disjoint C (SingularValues F))
    (P1 P2 P3 L : Set DiagramSphere) (hP1 : IsOpen P1) (hP2 : IsOpen P2) (hP3 : IsOpen P3)
    (hc1 : IsPreconnected P1) (hc2 : IsPreconnected P2) (hc3 : IsPreconnected P3)
    (d12 : Disjoint P1 P2) (d13 : Disjoint P1 P3) (d23 : Disjoint P2 P3)
    (hL2 : P2 ⊆ L) (hL1 : Disjoint L P1) (hL3 : Disjoint L P3)
    (hK : Disjoint (P1 ∪ P2 ∪ P3)ᶜ (SingularValues F)) :
    Nonempty (CappedLayer F L ∅ (F ⁻¹' (C ∪ (P1 ∪ P2 ∪ P3)ᶜ))) := by
  classical
  set K := (P1 ∪ P2 ∪ P3)ᶜ with hKdef
  have hKc : IsClosed K := ((hP1.union hP2).union hP3).isClosed_compl
  obtain ⟨ε1,he1,hb1⟩ := inradius P1 hP1
  obtain ⟨ε2,he2,hb2⟩ := inradius P2 hP2
  obtain ⟨ε3,he3,hb3⟩ := inradius P3 hP3
  have hε : 0 < min ε1 (min ε2 ε3) := lt_min he1 (lt_min he2 he3)
  have hCK : Disjoint (C ∪ K) (SingularValues F) := disjoint_union_left.2 ⟨hreg,hK⟩
  obtain ⟨H,hclose,hfix⟩ := BetaSphereBridge.sphereUniform_holds F hs
    (BetaSphereBridge.beta_flat_of_countable (BetaSphereBridge.beta_countable_of_finite_large _ hn))
    hND (C ∪ K) (hC.union hKc) hCK _ hε
  have fixK : ∀ x, F x ∈ K → H x = F x := fun x hx => hfix x (Or.inr hx)
  have backK : ∀ x, H x ∈ K → F x ∈ K := by
    intro x hx
    obtain ⟨z,hz⟩ := hs (H x)
    have hzK : F z ∈ K := by rw [hz]; exact hx
    have : H z = H x := by rw [fixK z hzK, hz]
    rw [← H.injective this]; exact hzK
  have notK : ∀ y, y ∉ K → y ∈ P1 ∨ y ∈ P2 ∨ y ∈ P3 := by
    intro y hy
    simp only [K, mem_compl_iff, not_not, mem_union] at hy
    tauto
  have cov : ∀ x, H x ∉ K → F x ∈ P1 ∨ F x ∈ P2 ∨ F x ∈ P3 :=
    fun x hx => notK _ (fun h => hx (by rw [fixK x h]; exact h))
  have wit : ∀ (U : Set DiagramSphere) (ε' : ℝ), min ε1 (min ε2 ε3) ≤ ε' →
      (∀ x ∈ U, ∃ y, ball y ε' ⊆ U) → ∀ x, H x ∈ U → ∃ z, H z ∈ U ∧ F z ∈ U := by
    intro U ε' hle hb x hx
    obtain ⟨y,hy⟩ := hb _ hx
    obtain ⟨z,rfl⟩ := hs y
    refine ⟨z,hy ?_,hy (mem_ball_self (hε.trans_le hle))⟩
    rw [mem_ball,dist_comm]; exact (hclose z).trans_le hle
  have inK1 : ∀ y, y ∈ P1 → y ∉ K := fun y h hk => hk (Or.inl (Or.inl h))
  have inK2 : ∀ y, y ∈ P2 → y ∉ K := fun y h hk => hk (Or.inl (Or.inr h))
  have inK3 : ∀ y, y ∈ P3 → y ∉ K := fun y h hk => hk (Or.inr h)
  have st1 : ∀ x, H x ∈ P1 → F x ∈ P1 := piece_stable F F.continuous H P1 (P2 ∪ P3) hP1
    (hP2.union hP3) (disjoint_union_right.2 ⟨d12,d13⟩) hc1
    (fun x hx => by rcases cov x (inK1 _ hx) with h|h|h <;> simp [h])
    (wit P1 ε1 (min_le_left _ _) hb1)
  have st2 : ∀ x, H x ∈ P2 → F x ∈ P2 := piece_stable F F.continuous H P2 (P1 ∪ P3) hP2
    (hP1.union hP3) (disjoint_union_right.2 ⟨d12.symm,d23⟩) hc2
    (fun x hx => by rcases cov x (inK2 _ hx) with h|h|h <;> simp [h])
    (wit P2 ε2 (min_le_of_right_le (min_le_left _ _)) hb2)
  have st3 : ∀ x, H x ∈ P3 → F x ∈ P3 := piece_stable F F.continuous H P3 (P1 ∪ P2) hP3
    (hP1.union hP2) (disjoint_union_right.2 ⟨d13.symm,d23.symm⟩) hc3
    (fun x hx => by rcases cov x (inK3 _ hx) with h|h|h <;> simp [h])
    (wit P3 ε3 (min_le_of_right_le (min_le_right _ _)) hb3)
  have memL : ∀ y, y ∉ K → (y ∈ L ↔ y ∈ P2) := by
    intro y hy
    constructor
    · intro hyL
      rcases notK y hy with h|h|h
      · exact absurd h (disjoint_left.1 hL1 hyL)
      · exact h
      · exact absurd h (disjoint_left.1 hL3 hyL)
    · exact fun h => hL2 h
  have pres : ∀ x, F x ∈ L ↔ H x ∈ L := by
    intro x
    by_cases hx : F x ∈ K
    · rw [fixK x hx]
    · have hH : H x ∉ K := fun h => hx (backK x h)
      rw [memL _ hx, memL _ hH]
      constructor
      · intro hf
        rcases notK _ hH with h|h|h
        · exact absurd hf (disjoint_left.1 d12 (st1 x h))
        · exact h
        · exact absurd (st3 x h) (disjoint_left.1 d23 hf)
      · exact st2 x
  have frontK : frontier L ⊆ K := by
    intro y hy
    by_contra hyK
    rcases notK y hyK with h|h|h
    · exact disjoint_left.1 (hL1.symm.closure_right hP1) h hy.1
    · exact hy.2 (interior_maximal hL2 hP2 h)
    · exact disjoint_left.1 (hL3.symm.closure_right hP3) h hy.1
  let d : BandMarking F L :=
    { h := H
      preserves := by ext x; exact pres x
      seam := fun x hx => (fixK x (frontK (F.continuous.frontier_preimage_subset L hx))).symm
      regular_boundary := hK.mono_left (fun y hy => frontK ⟨subset_closure hy.1,hy.2⟩) }
  exact cappedLayer_of_marking F hs hn hND L ∅ (C ∪ K) (F ⁻¹' (C ∪ K)) (hC.union hKc) hCK
    (fun x hx => hx) (empty_subset _) d

/-- Stereographic coordinates at p, and their round pieces. -/
abbrev stereo (p : DiagramSphere) : OpenPartialHomeomorph DiagramSphere E4 := stereographic' 4 p

def piece (p : DiagramSphere) (V : Set E4) : Set DiagramSphere := (stereo p).source ∩ stereo p ⁻¹' V

theorem mem_piece (p : DiagramSphere) (V : Set E4) (y : DiagramSphere) :
    y ∈ piece p V ↔ y ≠ p ∧ stereo p y ∈ V := by
  simp [piece]

theorem piece_open (p : DiagramSphere) {V : Set E4} (hV : IsOpen V) : IsOpen (piece p V) :=
  (stereo p).isOpen_inter_preimage hV

theorem piece_preconnected (p : DiagramSphere) {V : Set E4} (hV : IsPreconnected V) :
    IsPreconnected (piece p V) := by
  rw [piece, ← (stereo p).symm_image_eq_source_inter_preimage (by simp)]
  exact hV.image _ ((stereo p).continuousOn_symm.mono (by simp))

theorem piece_disjoint (p : DiagramSphere) {V W : Set E4} (h : Disjoint V W) :
    Disjoint (piece p V) (piece p W) :=
  (h.preimage _).mono inter_subset_right inter_subset_right

theorem piece_mono (p : DiagramSphere) {V W : Set E4} (h : V ⊆ W) : piece p V ⊆ piece p W :=
  inter_subset_inter_right _ (preimage_mono h)

def inner (a : ℝ) : Set E4 := {v | ‖v‖ < a}
def shell (a b : ℝ) : Set E4 := {v | a < ‖v‖ ∧ ‖v‖ < b}
def outer (b : ℝ) : Set E4 := {v | b < ‖v‖}
def closedShell (a b : ℝ) : Set E4 := {v | a ≤ ‖v‖ ∧ ‖v‖ ≤ b}

/-- The wall set of a stereographic band: complement of its three pieces. -/
def walls (p : DiagramSphere) (a b : ℝ) : Set DiagramSphere :=
  (piece p (inner a) ∪ piece p (shell a b) ∪ piece p (outer b))ᶜ

theorem mem_walls (p : DiagramSphere) (a b : ℝ) (hab : a < b) (y : DiagramSphere) (hy : y ≠ p)
    (h : ‖stereo p y‖ = a ∨ ‖stereo p y‖ = b) : y ∈ walls p a b := by
  simp only [walls, mem_compl_iff, mem_union, mem_piece, inner, shell, outer, mem_ofPred_eq]
  rcases h with h | h <;> rw [h] <;> intro hc <;> rcases hc with (hc|hc)|hc <;> linarith [hc.2]

/-- The stereographic round band at p is a capped sphere layer whose protected set
contains every point mapping into C or onto the round walls. -/
theorem stereo_band_layer (F : C(DiagramSphere,DiagramSphere)) (hs : Function.Surjective F)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues F δ).Finite)
    (hND : IsNowhereDense (SingularValues F))
    (C : Set DiagramSphere) (hC : IsClosed C) (hreg : Disjoint C (SingularValues F))
    (p : DiagramSphere) (hp : p ∈ C) (a b : ℝ) (hab : a < b) (hb : 0 ≤ b)
    (hwall : ∀ y ∈ SingularValues F, ‖stereo p y‖ ≠ a ∧ ‖stereo p y‖ ≠ b) :
    Nonempty (CappedLayer F (piece p (closedShell a b)) ∅ (F ⁻¹' (C ∪ walls p a b))) := by
  have oS : IsOpen (shell a b) := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  apply pieces_layer F hs hn hND C hC hreg (piece p (inner a)) (piece p (shell a b))
    (piece p (outer b)) (piece p (closedShell a b))
    (piece_open p (isOpen_lt continuous_norm continuous_const))
    (piece_open p oS)
    (piece_open p (isOpen_lt continuous_const continuous_norm))
    (piece_preconnected p (isPreconnected_inner a))
    (piece_preconnected p (isPreconnected_shell a b))
    (piece_preconnected p (isPreconnected_outer b hb))
    (piece_disjoint p (disjoint_left.2 fun v h1 h2 => by
      simp only [inner, shell, mem_ofPred_eq] at h1 h2; linarith [h2.1]))
    (piece_disjoint p (disjoint_left.2 fun v h1 h2 => by
      simp only [inner, outer, mem_ofPred_eq] at h1 h2
      linarith))
    (piece_disjoint p (disjoint_left.2 fun v h1 h2 => by
      simp only [shell, outer, mem_ofPred_eq] at h1 h2; linarith [h1.2]))
    (piece_mono p fun v h => ⟨h.1.le,h.2.le⟩)
    (piece_disjoint p (disjoint_left.2 fun v h1 h2 => by
      simp only [closedShell, inner, mem_ofPred_eq] at h1 h2; linarith [h1.1]))
    (piece_disjoint p (disjoint_left.2 fun v h1 h2 => by
      simp only [closedShell, outer, mem_ofPred_eq] at h1 h2; linarith [h1.2]))
  rw [disjoint_left]
  intro y hy hsing
  by_cases hyp : y = p
  · subst hyp; exact disjoint_left.1 hreg hp hsing
  · have hy' : y ∈ walls p a b := hy
    simp only [walls, mem_compl_iff, mem_union, mem_piece, inner, shell, outer,
      mem_ofPred_eq, not_or, not_and, not_lt] at hy'
    obtain ⟨⟨h1,h2⟩,h3⟩ := hy'
    have e1 := h1 hyp
    have e3 := h3 hyp
    have hw := hwall y hsing
    rcases eq_or_lt_of_le e1 with h | h
    · exact hw.1 h.symm
    · exact hw.2 (le_antisymm e3 (h2 hyp h))
end Poincare4D.BetaCappedLayers
