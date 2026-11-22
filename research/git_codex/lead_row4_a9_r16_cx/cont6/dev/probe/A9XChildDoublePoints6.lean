import A9XDiskRegular6
import A9XLiteralContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open GlobalPlumbingCore (SmallDisk)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem localAxis_read_coincidence (s b c : Bool) (u v : SmallDisk)
    (h : GlobalPlumbingCore.localAxis s b u = GlobalPlumbingCore.localAxis s c v) :
    (b = c ∧ u = v) ∨ (b ≠ c ∧ u.val = 0 ∧ v.val = 0) := by
  have he := congrArg (KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius)) h
  rw [GlobalPlumbingCore.localAxis_realization,GlobalPlumbingCore.localAxis_realization] at he
  cases b <;> cases c
  · left
    exact ⟨rfl,Subtype.ext (congrArg Prod.fst he)⟩
  · right
    simp only [Bool.false_eq_true,ite_false,ite_true,KinkyPlumbing.signedSwap_apply,map_zero] at he
    refine ⟨by decide,congrArg Prod.fst he,?_⟩
    apply (KinkyPlumbing.planeTwist s).injective
    simpa only [map_zero] using (congrArg Prod.snd he).symm
  · right
    simp only [Bool.false_eq_true,ite_false,ite_true,KinkyPlumbing.signedSwap_apply,map_zero] at he
    refine ⟨by decide,?_,(congrArg Prod.fst he).symm⟩
    apply (KinkyPlumbing.planeTwist s).injective
    simpa only [map_zero] using congrArg Prod.snd he
  · left
    simp only [ite_true,KinkyPlumbing.signedSwap_apply,map_zero] at he
    exact ⟨rfl,Subtype.ext ((KinkyPlumbing.planeTwist s).injective (congrArg Prod.snd he))⟩

private def strictHole {n : ℕ} (a : Label n) (x : FiniteKinkCore.SourceDisk n)
    (hx : dist x.val (center a) < portRadius) : SmallDisk :=
  FiniteKinkCore.holeCoordinate a ⟨x,hx.le⟩

private theorem outsidePiece_of_no_strict_hole {n : ℕ} (x : FiniteKinkCore.SourceDisk n)
    (hx : ¬ ∃ a : Label n, dist x.val (center a) < portRadius) :
    x ∈ FiniteKinkCore.outerPiece n := by
  change x.val ∈ FiniteKinkPorts.outsideBase n
  exact ⟨x.property,fun h => by
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact hx ⟨a,mem_ball.mp ha⟩⟩

private theorem strictHole_ne_outside {n : ℕ} (sign : Fin n → Bool)
    (x y : FiniteKinkCore.SourceDisk n) (a : Label n)
    (hx : dist x.val (center a) < portRadius) (hy : y ∈ FiniteKinkCore.outerPiece n) :
    FiniteKinkCore.coreDisk sign x ≠ FiniteKinkCore.coreDisk sign y := by
  let X : FiniteKinkCore.holePiece a := ⟨x,hx.le⟩
  let Y : FiniteKinkCore.outerPiece n := ⟨y,hy⟩
  rw [show x = X.val from rfl,show y = Y.val from rfl,
    FiniteKinkCore.core_on_holePiece sign a X,FiniteKinkCore.core_on_outerPiece sign Y]
  let u := strictHole a x hx
  let q := GlobalPlumbingCore.localAxis (sign a.1) a.2 u
  have h : ‖u.val‖ < portRadius := by
    change ‖x.val-center a‖ < _
    rwa [← dist_eq_norm]
  have hn : ‖(0 : ℂ)‖ < portRadius := by norm_num [portRadius]
  apply ThreeStageSmoothAtlas.cell_ne_lower sign a.1 q _ _ _
  · change ‖(KinkyPlumbing.closedRealization (sign a.1) _ (GlobalPlumbingCore.localAxis _ _ u)).1‖ < _
    rw [GlobalPlumbingCore.localAxis_realization]
    cases a.2
    · exact h
    · simpa [KinkyPlumbing.signedSwap_apply,portRadius] using hn
  · change ‖(KinkyPlumbing.closedRealization (sign a.1) _ (GlobalPlumbingCore.localAxis _ _ u)).2‖ < _
    rw [GlobalPlumbingCore.localAxis_realization]
    cases a.2
    · exact hn
    · simpa [KinkyPlumbing.signedSwap_apply,ThreeStageSmoothAtlas.norm_planeTwist,portRadius] using h

/-- The closed child disk contains only the two port centres for each
kink as possible unordered distinct-parameter coincidences. -/
theorem childDisk_coincidence_classification {n : ℕ} (sign : Fin n → Bool)
    (x y : FiniteKinkCore.SourceDisk n) (h : FiniteKinkCore.coreDisk sign x = FiniteKinkCore.coreDisk sign y) :
    x = y ∨ ∃ k : Fin n,
      (x.val = center (k,false) ∧ y.val = center (k,true)) ∨
      (x.val = center (k,true) ∧ y.val = center (k,false)) := by
  by_cases hx : ∃ a : Label n, dist x.val (center a) < portRadius
  · obtain ⟨a,ha⟩ := hx
    by_cases hy : ∃ b : Label n, dist y.val (center b) < portRadius
    · obtain ⟨b,hb⟩ := hy
      let X : FiniteKinkCore.holePiece a := ⟨x,ha.le⟩
      let Y : FiniteKinkCore.holePiece b := ⟨y,hb.le⟩
      rw [show x = X.val from rfl,show y = Y.val from rfl,
        FiniteKinkCore.core_on_holePiece sign a X,FiniteKinkCore.core_on_holePiece sign b Y] at h
      let u := strictHole a x ha
      let v := strictHole b y hb
      have ha₀ : FiniteKinkPlumbing.localInclusion sign a.1
          (GlobalPlumbingCore.localAxis (sign a.1) a.2 u) =
          FiniteKinkPlumbing.localInclusion sign b.1
          (GlobalPlumbingCore.localAxis (sign b.1) b.2 v) := h
      have e := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective ha₀
      have hk := congrArg Sigma.fst e
      rcases a with ⟨k,j⟩
      rcases b with ⟨k',j'⟩
      change k = k' at hk
      subst k'
      have hv := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective ha₀
      obtain ⟨hj,ht⟩ | ⟨hj,hu,hv⟩ := localAxis_read_coincidence (sign k) j j' u v hv
      · left
        apply Subtype.ext
        subst j'
        have he : x.val-center (k,j) = y.val-center (k,j) := congrArg Subtype.val ht
        exact (sub_left_inj).mp he
      · have hu' : x.val = center (k,j) := sub_eq_zero.mp hu
        have hv' : y.val = center (k,j') := sub_eq_zero.mp hv
        right
        refine ⟨k,?_⟩
        cases j <;> cases j'
        · exact (hj rfl).elim
        · exact Or.inl ⟨hu',hv'⟩
        · exact Or.inr ⟨hu',hv'⟩
        · exact (hj rfl).elim
    · exact (strictHole_ne_outside sign x y a ha (outsidePiece_of_no_strict_hole y hy) h).elim
  · by_cases hy : ∃ b : Label n, dist y.val (center b) < portRadius
    · obtain ⟨b,hb⟩ := hy
      exact (strictHole_ne_outside sign y x b hb (outsidePiece_of_no_strict_hole x hx) h.symm).elim
    · let X : FiniteKinkCore.outerPiece n := ⟨x,outsidePiece_of_no_strict_hole x hx⟩
      let Y : FiniteKinkCore.outerPiece n := ⟨y,outsidePiece_of_no_strict_hole y hy⟩
      rw [show x = X.val from rfl,show y = Y.val from rfl,
        FiniteKinkCore.core_on_outerPiece sign X,FiniteKinkCore.core_on_outerPiece sign Y] at h
      have h' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
      exact Or.inl (Subtype.ext (congrArg (fun q : FiniteKinkPorts.Outside n => q.1.val) h'))

end Poincare4D.A9X
