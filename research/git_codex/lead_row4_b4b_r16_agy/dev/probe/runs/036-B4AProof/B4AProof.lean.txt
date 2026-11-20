import B4AMeridian
import B4AConn
import R4DAssembly
import Mathlib.Topology.Maps.Proper.Basic

/-!
# LEAD-R16-AGY-B4B, module 4: compiled reduction of `geometricDualNegligibleTargetR2` and consumer step

Proves:
* `isClosed_movedUnion`: `movedUnion M` is closed in `Complement Q` (unconditional);
* `movedUnion_goodBasis`: local `FlatPiece` + `LoopDead` basis from the three local chart leaves;
* `movedCores_negligible_of_charts`: full path-connectedness, surjectivity (`PathPushoff`), and
  injectivity (`GridPushoff`) reducing `M.Negligible` to the three local chart leaves;
* `geometricDualNegligibleTargetR2_of_localCharts`: compiled reduction of `geometricDualNegligibleTargetR2`
  to `SimplePointChartsTarget → DualPointChartsTarget → DoublePointChartsTarget`;
* `lemma31_of_partsR2`: unconditional re-proved consumer step yielding the exact frozen `lemma31Target`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design
open Poincare4D.ActualLowSpinePi1Proof

/-- The union of the moved cores is closed in `Complement Q`. -/
theorem isClosed_movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :
    IsClosed (movedUnion M) :=
  isClosed_iUnion_of_finite fun a => (M.core_proper a).isClosedMap.isClosed_range

private theorem ball_sdiff_zero_dense (r : ℝ) (hr : 0 < r) (y : Plane) (hy : y ∈ ball (0 : Plane) r)
    (ε : ℝ) (hε : 0 < ε) : ∃ q ∈ ball (0 : Plane) r, q ≠ 0 ∧ dist q y < ε := by
  by_cases hy0 : y = 0
  · subst hy0
    let t := min (r / 2) (ε / 2)
    have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hε)
    refine ⟨(t : ℂ), ?_, Complex.ofReal_ne_zero.mpr ht0.ne', ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · exact ⟨y, hy, hy0, by simpa using hε⟩

private theorem product_dense {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Z₁ Z₂ : Set Plane) (hZ1 : Z₁ = ∅ ∨ Z₁ = {0}) (hZ2 : Z₂ = ∅ ∨ Z₂ = {0}) :
    ∀ y ∈ ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂, ∀ ε > 0,
      ∃ q ∈ ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂,
        q ∉ {p : FourSpace | p.1 ∈ Z₁ ∨ p.2 ∈ Z₂} ∧ dist q y < ε := by
  intro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ε hε
  obtain ⟨q₁, hq₁, hq1n, hd1⟩ : ∃ q₁ ∈ ball (0 : Plane) r₁, q₁ ∉ Z₁ ∧ dist q₁ y₁ < ε := by
    rcases hZ1 with rfl | rfl
    · exact ⟨y₁, hy₁, fun h => h, by simpa using hε⟩
    · exact ball_sdiff_zero_dense r₁ hr₁ y₁ hy₁ ε hε
  obtain ⟨q₂, hq₂, hq2n, hd2⟩ : ∃ q₂ ∈ ball (0 : Plane) r₂, q₂ ∉ Z₂ ∧ dist q₂ y₂ < ε := by
    rcases hZ2 with rfl | rfl
    · exact ⟨y₂, hy₂, fun h => h, by simpa using hε⟩
    · exact ball_sdiff_zero_dense r₂ hr₂ y₂ hy₂ ε hε
  refine ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, fun h => h.elim hq1n hq2n, ?_⟩
  rw [Prod.dist_eq]; exact max_lt hd1 hd2

private theorem product_conn {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Z₁ Z₂ : Set Plane) (hZ1 : Z₁ = ∅ ∨ Z₁ = {0}) (hZ2 : Z₂ = ∅ ∨ Z₂ = {0}) :
    IsPathConnected ((ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂) \
      {p : FourSpace | p.1 ∈ Z₁ ∨ p.2 ∈ Z₂}) := by
  have heq : (ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂) \ {p : FourSpace | p.1 ∈ Z₁ ∨ p.2 ∈ Z₂} =
      (ball (0 : Plane) r₁ \ Z₁) ×ˢ (ball (0 : Plane) r₂ \ Z₂) := by
    ext ⟨u, v⟩; simp only [mem_sdiff, mem_prod, mem_ofPred_eq]; tauto
  rw [heq]
  have hc1 : IsPathConnected (ball (0 : Plane) r₁ \ Z₁) := by
    rcases hZ1 with rfl | rfl
    · rw [sdiff_empty]; exact (convex_ball (0 : Plane) r₁).isPathConnected ⟨0, mem_ball_self hr₁⟩
    · exact isPathConnected_ball_diff_zero 0 hr₁ (Or.inl rfl)
  have hc2 : IsPathConnected (ball (0 : Plane) r₂ \ Z₂) := by
    rcases hZ2 with rfl | rfl
    · rw [sdiff_empty]; exact (convex_ball (0 : Plane) r₂).isPathConnected ⟨0, mem_ball_self hr₂⟩
    · exact isPathConnected_ball_diff_zero 0 hr₂ (Or.inl rfl)
  exact hc1.prod hc2

/-- A punctured disk slice whose center has `NullNbhd` is `PathRigid` in `(movedUnion M)ᶜ`. -/
private theorem slice_pathRigid_of_nullNbhd {Q : LevelTree} {E : Row3Geometry Q} {M : MovedCores E}
    {r : ℝ} (hr : 0 < r) (g : C(ball (0 : Plane) r, Complement Q))
    (hmem : ∀ v : ball (0 : Plane) r, g v ∈ movedUnion M ↔ v.val = 0)
    (hnull : NullNbhd M (g ⟨0, mem_ball_self hr⟩))
    (h : C(↥(ball (0 : Plane) r \ {0}), ↥(movedUnion M)ᶜ))
    (heq : ∀ v : ↥(ball (0 : Plane) r \ {0}), (h v).val = g ⟨v.val, v.2.1⟩) : PathRigid h := by
  obtain ⟨V, hVo, h0V, hVnull⟩ := hnull
  obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp (hVo.preimage g.continuous) ⟨0, mem_ball_self hr⟩ h0V
  let ρ := min (r / 2) (ε / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos hε)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let circV : C(sphere (0 : Plane) 1, ↥(V \ movedUnion M)) :=
    ⟨fun s =>
      let v : ball (0 : Plane) r := ⟨ρ • (s : Plane), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]
        exact hρr⟩
      ⟨g v, hε_ball (by
        rw [mem_ball, Subtype.dist_eq, dist_zero_right]
        change ‖ρ • (s : Plane)‖ < ε
        rw [norm_smul, Real.norm_of_nonneg hρ0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]; exact hρε),
      fun hc => smul_ne_zero hρ0.ne' (fun hs => by
        have := mem_sphere_zero_iff_norm.mp s.2; rw [hs, norm_zero] at this; exact zero_ne_one this)
        ((hmem v).mp hc)⟩,
      by exact (g.continuous.comp ((continuous_subtype_val.const_smul ρ).subtype_mk _)).subtype_mk _⟩
  apply PathRigid.of_nullhomotopic
  refine nullhomotopic_punctured (S := ball (0 : Plane) r \ {0}) hρ0 hρr (fun _ hw => ⟨hw.2, mem_ball_zero_iff.mp hw.1⟩)
    (fun _ hw0 hwr => ⟨mem_ball_zero_iff.mpr hwr, hw0⟩) h
    ((⟨fun y : ↥(V \ movedUnion M) => ⟨y.val, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩ :
      C(↥(V \ movedUnion M), ↥(movedUnion M)ᶜ)).comp circV)
    (hVnull.comp_left circV) (fun _ hu => Subtype.ext (heq ⟨_, hu⟩))

/-- Every point of `movedUnion M` has a neighbourhood basis of `FlatPiece` charts that are `LoopDead`. -/
theorem movedUnion_goodBasis (hsimp : SimplePointChartsTarget) (hdual : DualPointChartsTarget)
    (hdbl : DoublePointChartsTarget) {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (hoff : MovedCoresOffBoundary M) :
    ∀ x ∈ movedUnion M, ∀ U : Set (Complement Q), IsOpen U → x ∈ U →
      ∃ F : FlatPiece (movedUnion M) FourSpace, x ∈ range F.Φ ∧ range F.Φ ⊆ U ∧
        LoopDead (movedUnion M) (ContinuousMap.id ↥(movedUnion M)ᶜ) (range F.Φ) := by
  intro x hx U hU hxU
  obtain ⟨a, z₀, rfl⟩ := mem_iUnion.mp hx
  by_cases hz₀ : z₀ ∈ doublePoints M a
  · obtain ⟨i, hi⟩ : ∃ i : Fin (M.crossings a).count, M.core a ((M.crossings a).first i) = M.core a z₀ := by
      rcases hz₀ with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, congrArg (M.core a) hi⟩
      · exact ⟨i, ((M.crossings a).transverse i).incidence.trans (congrArg (M.core a) hi)⟩
    obtain ⟨C, hZ1, hZ2, h0, hsub, hax1, hax2⟩ := hdbl M hoff a i U hU (hi.symm ▸ hxU)
    have hcore : ∀ k, C.Φ k ∈ movedUnion M ↔ k.1.1 ∈ ({0} : Set Plane) ∨ k.1.2 ∈ ({0} : Set Plane) :=
      fun k => by rw [C.core k, hZ1, hZ2]
    let Fl : FlatPiece (movedUnion M) FourSpace :=
      ⟨ball (0 : Plane) C.r₁ ×ˢ ball (0 : Plane) C.r₂,
        (convex_ball 0 C.r₁).prod (convex_ball 0 C.r₂),
        {p | p.1 ∈ ({0} : Set Plane) ∨ p.2 ∈ ({0} : Set Plane)},
        C.Φ, C.emb, hcore,
        product_conn C.hr₁ C.hr₂ {0} {0} (Or.inr rfl) (Or.inr rfl),
        product_dense C.hr₁ C.hr₂ {0} {0} (Or.inr rfl) (Or.inr rfl)⟩
    refine ⟨Fl, ⟨⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩, h0.trans hi⟩, hsub, ?_⟩
    apply loopDead_of_productChart (ContinuousMap.id ↥(movedUnion M)ᶜ) C.Φ C.emb.isEmbedding hcore
    apply PathRigid.prod
    · intro v'
      obtain ⟨z, hz_s, hzeq⟩ := hax2 v'.val v'.2.1 v'.2.2
      let g : C(ball (0 : Plane) C.r₁, Complement Q) :=
        ⟨fun u => C.Φ ⟨(u.val, v'.val), u.2, v'.2.1⟩,
          by exact C.emb.continuous.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)⟩
      apply slice_pathRigid_of_nullNbhd C.hr₁ g
      · exact fun u => (hcore ⟨(u.val, v'.val), u.2, v'.2.1⟩).trans
          ⟨fun h => h.elim id (fun h2 => False.elim (v'.2.2 h2)), Or.inl⟩
      · have hn : NullNbhd M (C.Φ ⟨(0, v'.val), mem_ball_self C.hr₁, v'.2.1⟩) :=
          hzeq.symm ▸ simplePoint_nullNbhd hsimp hdual M hoff a hz_s
        exact hn
      · intro _; rfl
    · intro u'
      obtain ⟨z, hz_s, hzeq⟩ := hax1 u'.val u'.2.1 u'.2.2
      let g : C(ball (0 : Plane) C.r₂, Complement Q) :=
        ⟨fun v => C.Φ ⟨(u'.val, v.val), u'.2.1, v.2⟩,
          by exact C.emb.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)⟩
      apply slice_pathRigid_of_nullNbhd C.hr₂ g
      · exact fun v => (hcore ⟨(u'.val, v.val), u'.2.1, v.2⟩).trans
          ⟨fun h => h.elim (fun h1 => False.elim (u'.2.2 h1)) id, Or.inr⟩
      · have hn : NullNbhd M (C.Φ ⟨(u'.val, 0), u'.2.1, mem_ball_self C.hr₂⟩) :=
          hzeq.symm ▸ simplePoint_nullNbhd hsimp hdual M hoff a hz_s
        exact hn
      · intro _; rfl
  · obtain ⟨C, hZ1, hZ2, h0, hsub, hax1⟩ := hsimp M hoff a hz₀ U hU hxU
    have hcore : ∀ k, C.Φ k ∈ movedUnion M ↔ k.1.1 ∈ (∅ : Set Plane) ∨ k.1.2 ∈ ({0} : Set Plane) :=
      fun k => by rw [C.core k, hZ1, hZ2]
    let Fl : FlatPiece (movedUnion M) FourSpace :=
      ⟨ball (0 : Plane) C.r₁ ×ˢ ball (0 : Plane) C.r₂,
        (convex_ball 0 C.r₁).prod (convex_ball 0 C.r₂),
        {p | p.1 ∈ (∅ : Set Plane) ∨ p.2 ∈ ({0} : Set Plane)},
        C.Φ, C.emb, hcore,
        product_conn C.hr₁ C.hr₂ ∅ {0} (Or.inl rfl) (Or.inr rfl),
        product_dense C.hr₁ C.hr₂ ∅ {0} (Or.inl rfl) (Or.inr rfl)⟩
    refine ⟨Fl, ⟨⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩, h0⟩, hsub, ?_⟩
    apply loopDead_of_productChart (ContinuousMap.id ↥(movedUnion M)ᶜ) C.Φ C.emb.isEmbedding hcore
    apply PathRigid.prod
    · intro _
      exact convex_pathRigid (by rw [sdiff_empty]; exact convex_ball 0 C.r₁) _
    · intro u'
      obtain ⟨z, hz_s, hzeq⟩ := hax1 u'.val u'.2.1
      let g : C(ball (0 : Plane) C.r₂, Complement Q) :=
        ⟨fun v => C.Φ ⟨(u'.val, v.val), u'.2.1, v.2⟩,
          by exact C.emb.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)⟩
      apply slice_pathRigid_of_nullNbhd C.hr₂ g
      · exact fun v => (hcore ⟨(u'.val, v.val), u'.2.1, v.2⟩).trans
          ⟨fun h => h.elim False.elim id, Or.inr⟩
      · have hn : NullNbhd M (C.Φ ⟨(u'.val, 0), u'.2.1, mem_ball_self C.hr₂⟩) :=
          hzeq.symm ▸ simplePoint_nullNbhd hsimp hdual M hoff a hz_s
        exact hn
      · intro _; rfl

/-- Canonical homeomorphism `↥M.spineᶜ ≃ₜ ↥(movedUnion M)ᶜ`. -/
def spineComplHomeo {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :
    ↥M.spineᶜ ≃ₜ ↥(movedUnion M)ᶜ where
  toFun x := ⟨⟨x.val, fun h => x.property (Or.inl h)⟩, fun h => by
    obtain ⟨a, z, hz⟩ := mem_iUnion.mp h
    exact x.property (Or.inr (mem_iUnion.mpr ⟨a, ⟨M.core a z, ⟨z, rfl⟩, congrArg Subtype.val hz⟩⟩))⟩
  invFun y := ⟨y.val.val, by
    rintro (h1 | h2)
    · exact y.val.property h1
    · obtain ⟨a, _, ⟨z, rfl⟩, hz⟩ := mem_iUnion.mp h2
      exact y.property (mem_iUnion.mpr ⟨a, z, Subtype.ext hz⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Main reduction: off-boundary moved cores are π₁-negligible given the three local IFT chart leaves. -/
theorem movedCores_negligible_of_charts (hsimp : SimplePointChartsTarget) (hdual : DualPointChartsTarget)
    (hdbl : DoublePointChartsTarget) (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (E : Row3Geometry Q) (M : MovedCores E) (hoff : MovedCoresOffBoundary M) : M.Negligible := by
  have hBpc : PathConnectedSpace (Complement Q) := complement_pathConnected Q hQ
  have hcl : IsClosed (movedUnion M) := isClosed_movedUnion M
  have hbasis := movedUnion_goodBasis hsimp hdual hdbl M hoff
  have hne : (movedUnion M)ᶜ.Nonempty := by
    obtain ⟨x₀⟩ := hBpc.nonempty
    by_cases hx : x₀ ∈ movedUnion M
    · obtain ⟨F, ⟨k₀, rfl⟩, -, -⟩ := hbasis x₀ hx univ isOpen_univ trivial
      obtain ⟨p, -, hp, -⟩ := F.whisker k₀ univ isOpen_univ trivial
      exact ⟨p, hp⟩
    · exact ⟨x₀, hx⟩
  have hCpc : PathConnectedSpace ↥(movedUnion M)ᶜ := by
    refine ⟨by obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hx⟩⟩, fun a b => ?_⟩
    obtain ⟨δ', hδ', -⟩ := path_pushoff_of_flat hcl
      (fun x hx => by obtain ⟨F, hF, -, -⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨F, hF⟩)
      a.2 b.2 (PathConnectedSpace.somePath a.val b.val)
    exact ⟨liftOff δ' a.2 b.2 hδ'⟩
  have hval_bij : ∀ y : ↥(movedUnion M)ᶜ, Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(movedUnion M)ᶜ, Complement Q)) y) := by
    intro y; constructor
    · apply map_injective_of_paths
      intro γ hγ
      have h := gridPushoffTarget_holds (Complement Q) ↥(movedUnion M)ᶜ (movedUnion M)
        (ContinuousMap.id ↥(movedUnion M)ᶜ) hcl
        (fun x hx => by obtain ⟨F, hF, -, hL⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨_, F.emb.isOpen_range, hF, hL⟩)
        (fun x hx U hU hxU => by obtain ⟨F, hF, hsub, -⟩ := hbasis x hx U hU hxU; exact ⟨F, hF, hsub⟩)
        γ (Path.refl y) hγ
      rw [show γ.map (ContinuousMap.id ↥(movedUnion M)ᶜ).continuous = γ from Path.ext (funext fun _ => rfl),
        show (Path.refl y).map (ContinuousMap.id ↥(movedUnion M)ᶜ).continuous = Path.refl y from Path.ext (funext fun _ => rfl)] at h
      exact h
    · apply map_surjective_of_paths
      intro γ
      obtain ⟨δ', hδ', hh⟩ := path_pushoff_of_flat hcl
        (fun x hx => by obtain ⟨F, hF, -, -⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨F, hF⟩)
        y.2 y.2 γ
      refine ⟨liftOff δ' y.2 y.2 hδ', hh.symm⟩
  let e := spineComplHomeo M
  refine ⟨e.symm.pathConnectedSpace, fun x => ?_⟩
  let j : C(↥(movedUnion M)ᶜ, Complement Q) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : FundamentalGroup.map (complInclusion M.spine_sub) x =
      (FundamentalGroup.map j (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := e.toHomotopyEquiv.toFun) (g := j)
  change Function.Bijective (FundamentalGroup.map (complInclusion M.spine_sub) x)
  rw [hmap]
  exact (hval_bij (e x)).comp (pi1_homeomorph_bijective e x)

/-- **Compiled reduction of the repaired B4b target** to the three frozen local-chart leaves. -/
theorem geometricDualNegligibleTargetR2_of_localCharts
    (hsimp : SimplePointChartsTarget) (hdual : DualPointChartsTarget) (hdbl : DoublePointChartsTarget) :
    geometricDualNegligibleTargetR2 :=
  movedCores_negligible_of_charts hsimp hdual hdbl

/-- **Unconditional re-proved consumer step yielding the exact frozen `lemma31Target`.** -/
theorem lemma31_of_partsR2 (h1 : lemma31MovesTargetR2) (h2 : geometricDualNegligibleTargetR2) :
    lemma31Target := by
  intro Q hQ R E hN A
  obtain ⟨M, hoff⟩ := h1 Q hQ R E hN A
  exact ⟨M, h2 Q hQ E M hoff⟩

end Poincare4D.Row4Design.B4A
