import B1XLevel

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F
open DifferentialGeometry.Topology H2R5

section General
variable {X : Type} [TopologicalSpace X]

/-- Open cut bicollar with the nonpositive coordinate on the closed side. -/
structure CutBand (K F : Set X) where
  ε : ℝ
  pos : 0 < ε
  region : Set X
  open_region : IsOpen region
  chart : F × Ioo (-ε) ε ≃ₜ region
  zero : ∀ x (ht : (0 : ℝ) ∈ Ioo (-ε) ε), (chart (x,⟨0,ht⟩)).val = x.val
  side : ∀ p, (chart p).val ∈ K ↔ (p.2 : ℝ) ≤ 0

namespace CutBand
variable {K F : Set X} (B : CutBand K F)

theorem frontier_base_subset_region : F ⊆ B.region := by
  intro x hx
  have h0 : (0 : ℝ) ∈ Ioo (-B.ε) B.ε := ⟨by linarith [B.pos],B.pos⟩
  have h := (B.chart (⟨x,hx⟩,⟨0,h0⟩)).property
  rw [B.zero] at h
  exact h

private def negateTime (ε : ℝ) : Ioo (-ε) ε ≃ₜ Ioo (-ε) ε where
  toFun t := ⟨-(t : ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
  invFun t := ⟨-(t : ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv t := Subtype.ext (neg_neg (t : ℝ))
  right_inv t := Subtype.ext (neg_neg (t : ℝ))
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

private def emptyCutBand (K F : Set X) (he : F = ∅) : CutBand K F := by
  have eF (p : F) : False := by
    obtain ⟨x,hx⟩ := p
    rw [he] at hx
    exact hx
  exact {
    ε := 1
    pos := by norm_num
    region := ∅
    open_region := isOpen_empty
    chart :=
      { toFun := fun x => False.elim (eF x.1)
        invFun := fun x => False.elim x.property
        left_inv := fun x => False.elim (eF x.1)
        right_inv := fun x => False.elim x.property
        continuous_toFun := continuous_iff_continuousAt.mpr (fun x => False.elim (eF x.1))
        continuous_invFun := continuous_iff_continuousAt.mpr (fun x => False.elim x.property) }
    zero := fun x _ => False.elim (eF x)
    side := fun x => False.elim (eF x.1) }

end CutBand

end General

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem neat_interior {A : Set (W U)} (N : H1.NeatFrontier U A) :
    interior A = {x | N.c < N.ρ x} := by
  have hF := H1.neatLevelTarget_holds U A N
  ext x
  constructor
  · intro hx
    have ha : x ∈ A := interior_subset hx
    rw [N.eq] at ha
    exact lt_of_le_of_ne ha fun he => (hF.symm ▸ he.symm : x ∈ frontier A).2 hx
  · intro hx
    change N.c < N.ρ x at hx
    by_contra hi
    have ha : x ∈ A := by rw [N.eq]; exact hx.le
    have hfr : x ∈ frontier A := ⟨subset_closure ha,hi⟩
    rw [hF] at hfr
    exact (ne_of_gt hx) hfr

theorem shell_closed (O : AnchoredOutput seed) (n m : ℕ) :
    IsClosed (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) :=
  (tail_shell_compact O n m).isClosed

theorem shell_frontier_subset (O : AnchoredOutput seed) (n m : ℕ) :
    frontier (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) ⊆
      frontier (O.ends.raw.tail n) ∪ frontier (O.ends.raw.tail m) := by
  intro x hx
  let A := O.ends.raw.tail n
  let B := O.ends.raw.tail m
  by_contra! hn
  have hC := (shell_closed O n m).frontier_subset hx
  have hi : x ∈ interior A := by
    by_contra h
    exact hn (Or.inl ⟨subset_closure hC.1,h⟩)
  have hnB : x ∉ B := fun h => hn (Or.inr ⟨subset_closure h,hC.2⟩)
  have ho : IsOpen (interior A \ B) := isOpen_interior.sdiff (O.ends.raw.closed m)
  have hs : interior A \ B ⊆ A \ interior B :=
    fun _ h => ⟨interior_subset h.1,fun h' => h.2 (interior_subset h')⟩
  exact hx.2 (interior_maximal hs ho ⟨hi,hnB⟩)

/-- Both actual frontiers have disjoint open product bands, signed toward
the complement of the closed raw shell. The zero cut has empty band. -/
theorem shell_bands (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    ∃ C : CutBand (O.ends.raw.tail n \ interior (O.ends.raw.tail m))
        (frontier (O.ends.raw.tail n)),
      ∃ D : CutBand (O.ends.raw.tail n \ interior (O.ends.raw.tail m))
          (frontier (O.ends.raw.tail m)), Disjoint C.region D.region := by
  let T := O.ends.raw.tail
  let K := T n \ interior (T m)
  have hnest : T m ⊆ interior (T n) :=
    (tail_antitone (O := O) hnm).trans (O.ends.raw.nested n)
  have hd := tail_shell_frontiers_disjoint O hnm
  obtain ⟨V,W,hV,hW,hVn,hWm,hVW⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed
      (O.ends.raw.frontier_compact n) (O.ends.raw.frontier_compact m) isClosed_frontier hd
  have hV' : IsOpen (V ∩ (T m)ᶜ) := hV.inter (O.ends.raw.closed m).isOpen_compl
  have hW' : IsOpen (W ∩ interior (T n)) := hW.inter isOpen_interior
  have hnV : frontier (T n) ⊆ V ∩ (T m)ᶜ :=
    fun x hx => ⟨hVn hx,fun he => hx.2 (hnest he)⟩
  have hmW : frontier (T m) ⊆ W ∩ interior (T n) :=
    fun x hx => ⟨hWm hx,hnest ((O.ends.raw.closed m).frontier_subset hx)⟩
  let Nm := O.neat m (Nat.zero_lt_of_lt hnm)
  have hmEq := H1.neatLevelTarget_holds U (T m) Nm
  obtain ⟨em,hem,Gm,hGm,hGmW,emHomeo,hzm,hlm⟩ :=
    neat_level_open_product Nm (hmEq ▸ O.ends.raw.frontier_compact m) hW'
      (hmEq ▸ hmW)
  let tm := (Homeomorph.setCongr hmEq).prodCongr (Homeomorph.refl (Ioo (-em) em))
  let C_m : CutBand K (frontier (T m)) := {
    ε := em
    pos := hem
    region := Gm
    open_region := hGm
    chart := tm.trans emHomeo
    zero := fun x h0 => hzm ((Homeomorph.setCongr hmEq) x) h0
    side := by
      intro p
      change (emHomeo (tm p)).val ∈ K ↔ _
      have hT := interior_subset (hGmW (emHomeo (tm p)).property).2
      change (_ ∈ T n ∧ _ ∉ interior (T m)) ↔ _
      rw [and_iff_right hT, neat_interior Nm]
      change (¬ Nm.c < Nm.ρ (emHomeo (tm p)).val) ↔ _
      rw [hlm]
      change (¬ Nm.c < Nm.c + (p.2 : ℝ)) ↔ (p.2 : ℝ) ≤ 0
      rw [not_lt]
      constructor <;> intro h <;> linarith }
  by_cases hn : 0 < n
  · let Nn := O.neat n hn
    have hnEq := H1.neatLevelTarget_holds U (T n) Nn
    obtain ⟨en,hen,Gn,hGn,hGnV,enHomeo,hzn,hln⟩ :=
      neat_level_open_product Nn (hnEq ▸ O.ends.raw.frontier_compact n) hV'
        (hnEq ▸ hnV)
    let tn := (Homeomorph.setCongr hnEq).prodCongr (CutBand.negateTime en)
    let C_n : CutBand K (frontier (T n)) := {
      ε := en
      pos := hen
      region := Gn
      open_region := hGn
      chart := tn.trans enHomeo
      zero := by
        intro x h0
        have ht : CutBand.negateTime en ⟨0,h0⟩ = ⟨0,h0⟩ := Subtype.ext (neg_zero)
        change (enHomeo ((Homeomorph.setCongr hnEq) x,CutBand.negateTime en ⟨0,h0⟩)).val =
          x.val
        rw [ht]
        exact hzn _ h0
      side := by
        intro p
        change (enHomeo (tn p)).val ∈ K ↔ _
        have hNo : (enHomeo (tn p)).val ∉ interior (T m) :=
          fun h => (hGnV (enHomeo (tn p)).property).2 (interior_subset h)
        change (_ ∈ T n ∧ _ ∉ interior (T m)) ↔ _
        have hA : (enHomeo (tn p)).val ∈ T n ↔
            Nn.c ≤ Nn.ρ (enHomeo (tn p)).val := Set.ext_iff.mp Nn.eq _
        rw [and_iff_left hNo,hA]
        rw [hln]
        change Nn.c ≤ Nn.c + (-(p.2 : ℝ)) ↔ (p.2 : ℝ) ≤ 0
        constructor <;> intro h <;> linarith }
    exact ⟨C_n,C_m,hVW.mono (hGnV.trans inter_subset_left) (hGmW.trans inter_subset_left)⟩
  · have hz : frontier (T n) = ∅ := by
      change frontier (O.ends.raw.tail n) = ∅
      rw [Nat.eq_zero_of_not_pos hn,O.ends.raw.zero,frontier_univ]
    exact ⟨CutBand.emptyCutBand K _ hz,C_m,by simp [CutBand.emptyCutBand]⟩

end Poincare4D.B1X
