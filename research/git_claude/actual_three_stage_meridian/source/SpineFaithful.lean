import SpineFaithfulTarget
import MeridianFilling

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP1b: the low spine is the standard two-stage spine, proved

We prove the frozen `cp1bTarget`.

**Injectivity of the actual SDR on the boundary (`track_injective`).** Let `x, x'` be physical-boundary
points of a finite plumbing, off the outer torus. If the parent's actual strong deformation retraction
`H` satisfies `H(t, x) = H(t', x')` with `t, t' < 1`, then `t = t'` and `x = x'`. There are three cases.
* Outside representatives `(b, v)` have `‖v‖ = normalRadius`, and `H(t, (b, v)) = (b, (1 - t) v)`.
* Local representatives are the straight line `((1-t+t c₁) z, (1-t+t c₂) w)`. A boundary point lies on a
  face: `‖w‖ = nR ≤ ‖z‖ ≤ pR`, or the symmetric one. On a face the coefficient law gives
  `c₁ ‖z‖ = 2 (‖z‖ - nR)`. Hence `‖Hᵢ‖ = (1+t) ‖xᵢ‖ - 2 t nR` for both coordinates
  (`norm_homotopy_fst/snd`). The smaller coordinate norm is `(1-t) nR`, which recovers `t`, and the
  norms then recover `x`.
* A local track meets the outside piece only on a port. Then a coordinate norm is
  `pR = 2 nR`, which forces `‖xᵢ‖ = pR`. So the starting point is itself a port point, i.e. an
  outside point (`patch_port`), and the outside case applies.

**Distinct kinks.** Every point of the generator tube of kink `k` lies in the compact single-plumbing
block `ArbitraryFinite.block sign k` (`block_tube`). The actual SDR preserves that block for all
`t ∈ [0, 1]`, bottoms included (`track_mem_block`), and distinct blocks are disjoint (`disjoint_blocks`).

**The fibre law.** With the contact laws of CP1 and `disjoint_regions`, every class of the standard
spine model has a base or cylinder-interior representative. The evaluation is injective by comparing
these representatives. It is a closed embedding because the model is compact and `BlockUnion` is
Hausdorff.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

variable {n : ℕ}

/-! ### The straight-line retraction on a boundary face -/

theorem C_eq_two : GlobalPlumbingRetraction.C = 2 := by
  norm_num [GlobalPlumbingRetraction.C, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]

theorem portRadius_eq : portRadius = 2 * normalRadius := by
  norm_num [GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]

/-- The coefficient law on a boundary face. -/
theorem coefficient_mul_face (a b : ℝ) (ha : normalRadius ≤ a)
    (hf : (a ≤ portRadius ∧ b = normalRadius) ∨ (a = normalRadius ∧ normalRadius ≤ b)) :
    LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C a b * a = 2 * (a - normalRadius) := by
  have hapos : 0 < a := lt_of_lt_of_le normalRadius_pos ha
  rcases hf with ⟨ha', rfl⟩ | ⟨rfl, hb⟩
  · have h0 : 0 ≤ 2 * (a - normalRadius) / a := div_nonneg (by linarith) hapos.le
    have h1 : 2 * (a - normalRadius) / a ≤ 1 := by
      rw [div_le_one hapos]
      rw [portRadius_eq] at ha'
      linarith
    simp only [LocalPlumbingRetraction.coefficient, C_eq_two, max_eq_right h0, min_eq_right h1]
    rw [div_mul_cancel₀ _ hapos.ne']
  · rw [LocalPlumbingRetraction.coefficient_eq_zero (by rw [C_eq_two]; norm_num) normalRadius_pos.le hb]
    ring

/-- A boundary point of the closed cross lies on one of the two faces. -/
theorem face_of_boundary (x : KinkyPlumbing.Ambient)
    (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (h1 : normalRadius ≤ ‖x.1‖) (h2 : normalRadius ≤ ‖x.2‖) :
    (‖x.1‖ ≤ portRadius ∧ ‖x.2‖ = normalRadius) ∨ (‖x.1‖ = normalRadius ∧ ‖x.2‖ ≤ portRadius) := by
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨ha, le_antisymm hb h2⟩
  · exact Or.inr ⟨le_antisymm ha h1, hb⟩

theorem norm_homotopy_fst (t : I) (x : KinkyPlumbing.Ambient)
    (h1 : normalRadius ≤ ‖x.1‖) (h2 : normalRadius ≤ ‖x.2‖)
    (hf : (‖x.1‖ ≤ portRadius ∧ ‖x.2‖ = normalRadius) ∨ (‖x.1‖ = normalRadius ∧ ‖x.2‖ ≤ portRadius)) :
    ‖(LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, x)).1‖ =
      (1 + (t : ℝ)) * ‖x.1‖ - 2 * (t : ℝ) * normalRadius := by
  have hc := coefficient_mul_face ‖x.1‖ ‖x.2‖ h1 (hf.imp id (fun h => ⟨h.1, h2⟩))
  have hc0 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x.1‖ ‖x.2‖
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [homotopyAmbient_fst, norm_smul, Real.norm_of_nonneg (by nlinarith)]
  linear_combination (t : ℝ) * hc

theorem norm_homotopy_snd (t : I) (x : KinkyPlumbing.Ambient)
    (h1 : normalRadius ≤ ‖x.1‖) (h2 : normalRadius ≤ ‖x.2‖)
    (hf : (‖x.1‖ ≤ portRadius ∧ ‖x.2‖ = normalRadius) ∨ (‖x.1‖ = normalRadius ∧ ‖x.2‖ ≤ portRadius)) :
    ‖(LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, x)).2‖ =
      (1 + (t : ℝ)) * ‖x.2‖ - 2 * (t : ℝ) * normalRadius := by
  have hc := coefficient_mul_face ‖x.2‖ ‖x.1‖ h2
    (hf.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h1⟩))
  have hc0 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x.2‖ ‖x.1‖
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [homotopyAmbient_snd, norm_smul, Real.norm_of_nonneg (by nlinarith)]
  linear_combination (t : ℝ) * hc

/-- **Joint injectivity of the straight-line retraction on the boundary faces before time one.** -/
theorem ambient_track_injective (x x' : KinkyPlumbing.Ambient)
    (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (hx' : x' ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (h1 : normalRadius ≤ ‖x.1‖) (h2 : normalRadius ≤ ‖x.2‖)
    (h1' : normalRadius ≤ ‖x'.1‖) (h2' : normalRadius ≤ ‖x'.2‖)
    (t t' : I) (ht : (t : ℝ) < 1) (ht' : (t' : ℝ) < 1)
    (h : LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t, x) =
      LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C (t', x')) :
    t = t' ∧ x = x' := by
  have hf := face_of_boundary x hx h1 h2
  have hf' := face_of_boundary x' hx' h1' h2'
  have e1 : (1 + (t : ℝ)) * ‖x.1‖ - 2 * (t : ℝ) * normalRadius =
      (1 + (t' : ℝ)) * ‖x'.1‖ - 2 * (t' : ℝ) * normalRadius := by
    rw [← norm_homotopy_fst t x h1 h2 hf, ← norm_homotopy_fst t' x' h1' h2' hf', h]
  have e2 : (1 + (t : ℝ)) * ‖x.2‖ - 2 * (t : ℝ) * normalRadius =
      (1 + (t' : ℝ)) * ‖x'.2‖ - 2 * (t' : ℝ) * normalRadius := by
    rw [← norm_homotopy_snd t x h1 h2 hf, ← norm_homotopy_snd t' x' h1' h2' hf', h]
  have hn := normalRadius_pos
  have t0 := t.2.1
  have t0' := t'.2.1
  have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : (0 : ℝ) ≤ ‖x.1‖ - normalRadius)
  have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith : (0 : ℝ) ≤ ‖x.2‖ - normalRadius)
  have m1' := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t') (by linarith : (0 : ℝ) ≤ ‖x'.1‖ - normalRadius)
  have m2' := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + t') (by linarith : (0 : ℝ) ≤ ‖x'.2‖ - normalRadius)
  have hle : (t : ℝ) ≤ t' := by
    have key : (1 - (t' : ℝ)) * normalRadius ≤ (1 - (t : ℝ)) * normalRadius := by
      rcases hf with ⟨-, hw⟩ | ⟨hz, -⟩
      · rw [hw] at e2; nlinarith
      · rw [hz] at e1; nlinarith
    nlinarith
  have hge : (t' : ℝ) ≤ t := by
    have key : (1 - (t : ℝ)) * normalRadius ≤ (1 - (t' : ℝ)) * normalRadius := by
      rcases hf' with ⟨-, hw⟩ | ⟨hz, -⟩
      · rw [hw] at e2; nlinarith
      · rw [hz] at e1; nlinarith
    nlinarith
  have htt : t = t' := Subtype.ext (le_antisymm hle hge)
  subst htt
  have hpos : (0 : ℝ) < 1 + t := by linarith
  have n1 : ‖x.1‖ = ‖x'.1‖ := by
    have : (1 + (t : ℝ)) * ‖x.1‖ = (1 + (t : ℝ)) * ‖x'.1‖ := by linarith
    exact mul_left_cancel₀ hpos.ne' this
  have n2 : ‖x.2‖ = ‖x'.2‖ := by
    have : (1 + (t : ℝ)) * ‖x.2‖ = (1 + (t : ℝ)) * ‖x'.2‖ := by linarith
    exact mul_left_cancel₀ hpos.ne' this
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  rw [homotopyAmbient_fst, homotopyAmbient_fst, n1, n2] at hfst
  rw [homotopyAmbient_snd, homotopyAmbient_snd, n1, n2] at hsnd
  have hc1 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x'.1‖ ‖x'.2‖
  have hc2 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x'.2‖ ‖x'.1‖
  exact ⟨rfl, Prod.ext (smul_right_injective Plane (factor_pos t _ hc1 ht).ne' hfst)
    (smul_right_injective Plane (factor_pos t _ hc2 ht).ne' hsnd)⟩

/-! ### Local patches -/

theorem patch_boundary_norms (negative : Bool) (q : GlobalSelfPlumbing.LocalPatch negative)
    (hb : q ∈ GlobalPlumbingBoundaryDefs.localBoundary negative) :
    normalRadius ≤ ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).1‖ ∧
      normalRadius ≤ ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q).2‖ := by
  change ¬ (‖(KinkyPlumbing.closedRealization negative _ q).1‖ < normalRadius ∨
    ‖(KinkyPlumbing.closedRealization negative _ q).2‖ < normalRadius) at hb
  push Not at hb
  exact hb

theorem patch_cross (negative : Bool) (q : GlobalSelfPlumbing.LocalPatch negative) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q ∈
      KinkyPlumbing.closedCrossSet normalRadius portRadius :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) q).2

theorem patch_track_injective (negative : Bool) (q q' : GlobalSelfPlumbing.LocalPatch negative)
    (hb : q ∈ GlobalPlumbingBoundaryDefs.localBoundary negative)
    (hb' : q' ∈ GlobalPlumbingBoundaryDefs.localBoundary negative)
    (t t' : I) (ht : (t : ℝ) < 1) (ht' : (t' : ℝ) < 1)
    (h : GlobalPlumbingRetraction.localHomotopy negative (t, q) =
      GlobalPlumbingRetraction.localHomotopy negative (t', q')) :
    t = t' ∧ q = q' := by
  have hn := patch_boundary_norms negative q hb
  have hn' := patch_boundary_norms negative q' hb'
  have hr := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) h
  rw [realization_localHomotopy, realization_localHomotopy] at hr
  obtain ⟨htt, hxx⟩ := ambient_track_injective _ _ (patch_cross negative q) (patch_cross negative q')
    hn.1 hn.2 hn'.1 hn'.2 t t' ht ht' hr
  exact ⟨htt, GlobalPlumbingCore.injective_closedRealization negative hxx⟩

theorem norm_planeTwist (negative : Bool) (z : Plane) : ‖KinkyPlumbing.planeTwist negative z‖ = ‖z‖ := by
  cases negative <;> simp [KinkyPlumbing.planeTwist]

/-- A boundary local track that reaches a port started on a port. -/
theorem patch_port (negative : Bool) (q : GlobalSelfPlumbing.LocalPatch negative)
    (hb : q ∈ GlobalPlumbingBoundaryDefs.localBoundary negative) (t : I)
    (a : GlobalSelfPlumbing.Ports)
    (h : GlobalSelfPlumbing.localPorts negative a = GlobalPlumbingRetraction.localHomotopy negative (t, q)) :
    ∃ a', q = GlobalSelfPlumbing.localPorts negative a' := by
  have hn := patch_boundary_norms negative q hb
  set x := KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q with hx
  have hf := face_of_boundary x (patch_cross negative q) hn.1 hn.2
  have hr := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) h
  rw [realization_localHomotopy, GlobalPlumbingCore.localPorts_realization, ← hx] at hr
  have hs := mem_sphere_zero_iff_norm.mp a.2.1.2
  have hpR := portRadius_eq
  have hnR := normalRadius_pos
  have t0 := t.2.1
  rcases a with ⟨b, s, v⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    have e := norm_homotopy_fst t x hn.1 hn.2 hf
    rw [← hr] at e
    change ‖(s : Plane)‖ = _ at e
    rw [hs] at e
    have hz : ‖x.1‖ = portRadius := by nlinarith
    have hw : ‖x.2‖ = normalRadius := by
      rcases hf with ⟨-, hw⟩ | ⟨hz', -⟩
      · exact hw
      · rw [hz'] at hz; linarith
    refine ⟨(false, (⟨x.1, mem_sphere_zero_iff_norm.mpr hz⟩, ⟨x.2, mem_closedBall_zero_iff.mpr hw.le⟩)), ?_⟩
    apply GlobalPlumbingCore.injective_closedRealization negative
    rw [GlobalPlumbingCore.localPorts_realization]
    rfl
  | true =>
    simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply] at hr
    have e := norm_homotopy_snd t x hn.1 hn.2 hf
    rw [← hr] at e
    change ‖KinkyPlumbing.planeTwist negative (s : Plane)‖ = _ at e
    rw [norm_planeTwist, hs] at e
    have hw : ‖x.2‖ = portRadius := by nlinarith
    have hz : ‖x.1‖ = normalRadius := by
      rcases hf with ⟨-, hw'⟩ | ⟨hz', -⟩
      · rw [hw'] at hw; linarith
      · exact hz'
    refine ⟨(true, (⟨KinkyPlumbing.planeTwist negative x.2,
        mem_sphere_zero_iff_norm.mpr ((norm_planeTwist _ _).trans hw)⟩,
      ⟨KinkyPlumbing.planeTwist negative x.1,
        mem_closedBall_zero_iff.mpr ((norm_planeTwist _ _).trans hz).le⟩)), ?_⟩
    apply GlobalPlumbingCore.injective_closedRealization negative
    rw [GlobalPlumbingCore.localPorts_realization]
    simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.planeTwist_involutive]
    rfl

/-! ### The actual SDR of the finite plumbing on its boundary -/

theorem outside_normal (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign)
    (ho : ∀ a, FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.outerMark sign a) :
    ‖(o.2 : Plane)‖ = normalRadius := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff] at hb
  have hbase : ‖(o.1 : Plane)‖ ≠ FiniteKinkPorts.outerRadius n := by
    intro h
    apply ho (⟨⟨(o.1 : Plane), mem_sphere_zero_iff_norm.mpr h⟩, o.2⟩)
    rfl
  exact hb.resolve_left hbase

theorem outside_track_injective (sign : Fin n → Bool) (o o' : FiniteKinkPorts.Outside n)
    (hb : FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign)
    (hb' : FiniteKinkPlumbing.outsideInclusion sign o' ∈ FiniteKinkBoundary.boundarySet sign)
    (ho : ∀ a, FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.outerMark sign a)
    (ho' : ∀ a, FiniteKinkPlumbing.outsideInclusion sign o' ≠ FiniteKinkPlumbing.outerMark sign a)
    (t t' : I) (ht : (t : ℝ) < 1)
    (h : FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.outsideInclusion sign o) =
      FiniteKinkRetraction.homotopyFun sign (t', FiniteKinkPlumbing.outsideInclusion sign o')) :
    t = t' ∧ FiniteKinkPlumbing.outsideInclusion sign o = FiniteKinkPlumbing.outsideInclusion sign o' := by
  rw [FiniteKinkRetraction.homotopyFun_outside, FiniteKinkRetraction.homotopyFun_outside] at h
  have he := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
  have hn := outside_normal sign o hb ho
  have hn' := outside_normal sign o' hb' ho'
  have h2 : (1 - (t : ℝ)) • (o.2 : Plane) = (1 - (t' : ℝ)) • (o'.2 : Plane) :=
    congrArg (fun y : FiniteKinkPorts.Outside n => (y.2 : Plane)) he
  have h1 : o.1 = o'.1 := by
    have h1' := congrArg (fun y : FiniteKinkPorts.Outside n => y.1) he
    exact h1'
  have hnorm := congrArg norm h2
  have t1 := t.2.2
  have t1' := t'.2.2
  rw [norm_smul, norm_smul, hn, hn', Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)] at hnorm
  have htt : t = t' := Subtype.ext (by
    have := mul_right_cancel₀ normalRadius_pos.ne' hnorm
    linarith)
  subst htt
  have hv : (o.2 : Plane) = o'.2 := smul_right_injective Plane (by linarith : (1 - (t : ℝ)) ≠ 0) h2
  have hoo : o = o' := Prod.ext h1 (Subtype.ext hv)
  exact ⟨rfl, by rw [hoo]⟩

/-- A boundary local point whose track meets the outside piece is itself an outside point. -/
theorem local_meets_outside (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hb : FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign) (t : I)
    (o : FiniteKinkPorts.Outside n)
    (h : FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingRetraction.localHomotopy (sign k) (t, q)) =
      FiniteKinkPlumbing.outsideInclusion sign o) :
    ∃ o', FiniteKinkPlumbing.localInclusion sign k q = FiniteKinkPlumbing.outsideInclusion sign o' := by
  rw [FiniteKinkBoundary.localInclusion_mem_iff] at hb
  obtain ⟨⟨⟨l, b⟩, p⟩, ha, -⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) _ o).mp h
  have hl : l = k := congrArg Sigma.fst ha
  subst hl
  have hq : GlobalSelfPlumbing.localPorts (sign l) (b, p) =
      GlobalPlumbingRetraction.localHomotopy (sign l) (t, q) := eq_of_heq (Sigma.mk.inj ha).2
  obtain ⟨a', rfl⟩ := patch_port (sign l) q hb t (b, p) hq
  exact ⟨_, FiniteKinkPlumbing.port_coherence sign ⟨(l, a'.1), a'.2⟩⟩

/-- **The actual SDR is jointly injective on `[0,1) × (boundary − outer torus)`.** -/
theorem track_injective (sign : Fin n → Bool) (x x' : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkBoundary.boundarySet sign) (hx' : x' ∈ FiniteKinkBoundary.boundarySet sign)
    (ho : ∀ a, x ≠ FiniteKinkPlumbing.outerMark sign a) (ho' : ∀ a, x' ≠ FiniteKinkPlumbing.outerMark sign a)
    (t t' : I) (ht : (t : ℝ) < 1) (ht' : (t' : ℝ) < 1)
    (h : FiniteKinkRetraction.homotopyFun sign (t, x) = FiniteKinkRetraction.homotopyFun sign (t', x')) :
    t = t' ∧ x = x' := by
  induction x using Quot.ind with
  | mk x =>
  induction x' using Quot.ind with
  | mk x' =>
  cases x with
  | inl q =>
    rcases q with ⟨k, q⟩
    change FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign at hx
    change ∀ a, FiniteKinkPlumbing.localInclusion sign k q ≠ FiniteKinkPlumbing.outerMark sign a at ho
    change t = t' ∧ FiniteKinkPlumbing.localInclusion sign k q = _
    change FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.localInclusion sign k q) = _ at h
    cases x' with
    | inl q' =>
      rcases q' with ⟨k', q'⟩
      change FiniteKinkPlumbing.localInclusion sign k' q' ∈ FiniteKinkBoundary.boundarySet sign at hx'
      change t = t' ∧ _ = FiniteKinkPlumbing.localInclusion sign k' q'
      change _ = FiniteKinkRetraction.homotopyFun sign (t', FiniteKinkPlumbing.localInclusion sign k' q') at h
      rw [FiniteKinkRetraction.homotopyFun_local, FiniteKinkRetraction.homotopyFun_local] at h
      have hs := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
      have hk : k = k' := congrArg Sigma.fst hs
      subst hk
      have hq := eq_of_heq (Sigma.mk.inj hs).2
      rw [FiniteKinkBoundary.localInclusion_mem_iff] at hx hx'
      obtain ⟨htt, rfl⟩ := patch_track_injective (sign k) q q' hx hx' t t' ht ht' hq
      exact ⟨htt, rfl⟩
    | inr o' =>
      change FiniteKinkPlumbing.outsideInclusion sign o' ∈ FiniteKinkBoundary.boundarySet sign at hx'
      change ∀ a, FiniteKinkPlumbing.outsideInclusion sign o' ≠ FiniteKinkPlumbing.outerMark sign a at ho'
      change t = t' ∧ _ = FiniteKinkPlumbing.outsideInclusion sign o'
      change _ = FiniteKinkRetraction.homotopyFun sign (t', FiniteKinkPlumbing.outsideInclusion sign o') at h
      have h2 := h
      rw [FiniteKinkRetraction.homotopyFun_local, FiniteKinkRetraction.homotopyFun_outside] at h2
      obtain ⟨o'', ho''⟩ := local_meets_outside sign k q hx t _ h2
      rw [ho''] at hx ho h ⊢
      exact outside_track_injective sign o'' o' hx hx' ho ho' t t' ht h
  | inr o =>
    change FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign at hx
    change ∀ a, FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.outerMark sign a at ho
    change t = t' ∧ FiniteKinkPlumbing.outsideInclusion sign o = _
    change FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.outsideInclusion sign o) = _ at h
    cases x' with
    | inl q' =>
      rcases q' with ⟨k', q'⟩
      change FiniteKinkPlumbing.localInclusion sign k' q' ∈ FiniteKinkBoundary.boundarySet sign at hx'
      change ∀ a, FiniteKinkPlumbing.localInclusion sign k' q' ≠ FiniteKinkPlumbing.outerMark sign a at ho'
      change t = t' ∧ _ = FiniteKinkPlumbing.localInclusion sign k' q'
      change _ = FiniteKinkRetraction.homotopyFun sign (t', FiniteKinkPlumbing.localInclusion sign k' q') at h
      have h2 := h.symm
      rw [FiniteKinkRetraction.homotopyFun_local, FiniteKinkRetraction.homotopyFun_outside] at h2
      obtain ⟨o'', ho''⟩ := local_meets_outside sign k' q' hx' t' _ h2
      rw [ho''] at hx' ho' h ⊢
      exact outside_track_injective sign o o'' hx hx' ho ho' t t' ht h
    | inr o' =>
      change FiniteKinkPlumbing.outsideInclusion sign o' ∈ FiniteKinkBoundary.boundarySet sign at hx'
      change ∀ a, FiniteKinkPlumbing.outsideInclusion sign o' ≠ FiniteKinkPlumbing.outerMark sign a at ho'
      change t = t' ∧ _ = FiniteKinkPlumbing.outsideInclusion sign o'
      change _ = FiniteKinkRetraction.homotopyFun sign (t', FiniteKinkPlumbing.outsideInclusion sign o') at h
      exact outside_track_injective sign o o' hx hx' ho ho' t t' ht h

/-! ### Distinct kinks: the SDR preserves each compact single-plumbing block -/

theorem track_mem_block (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k)) (t : I) :
    FiniteKinkRetraction.homotopyFun sign (t, CassonDesignRealization.ArbitraryFinite.block sign k y) ∈
      range (CassonDesignRealization.ArbitraryFinite.block sign k) := by
  induction y using Quot.ind with
  | mk y =>
    cases y with
    | inl p =>
      exact ⟨GlobalSelfPlumbing.localInclusion (sign k) (GlobalPlumbingRetraction.localHomotopy (sign k) (t, p)),
        rfl⟩
    | inr p =>
      exact ⟨GlobalSelfPlumbing.outsideInclusion (sign k) (p.1, GlobalPlumbingRetraction.normalContraction t p.2),
        rfl⟩

theorem explicitAttach_mem_block (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    CoreFramedTubeBridge.explicitAttachMap sign count k a ∈
      range (CassonDesignRealization.ArbitraryFinite.block sign k) :=
  ⟨_, CassonDesignRealization.ArbitraryFinite.block_tube sign k _⟩

theorem explicitTrack_mem_block (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) (t : I) :
    FiniteKinkRetraction.homotopyFun sign (t, CoreFramedTubeBridge.explicitAttachMap sign count k a) ∈
      range (CassonDesignRealization.ArbitraryFinite.block sign k) := by
  obtain ⟨y, hy⟩ := explicitAttach_mem_block sign count k a
  rw [← hy]
  exact track_mem_block sign k y t

/-! ### Cylinders in the actual quotient -/

theorem blockIn_root_injective (T : LevelTree) (u : Vertex T 0) : Injective (blockIn T 0 u) :=
  fun _ _ h => (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 u).injective
    (blockIn_eq_nodeBlock T h)

/-- **Cylinder fibres.** Equal cylinder points have equal vertices, at every time. Before time one they
have equal `(t, z)`. -/
theorem attachCylinder_eq (T : LevelTree) (w w' : Vertex T 1) (t t' : I)
    (z : ChildCircle T w) (z' : ChildCircle T w')
    (h : attachCylinder T w (t, z) = attachCylinder T w' (t', z')) :
    w = w' ∧ ((t : ℝ) < 1 → (t' : ℝ) < 1 → (⟨w, (t, z)⟩ : Cylinders T) = ⟨w', (t', z')⟩) := by
  change blockIn T 0 (T.children 0 w).1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
      (t, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
        (fun _ => T.kinkCount 1 w) (T.children 0 w).2 (z, GlobalPlumbingCore.normalZero))) =
    blockIn T 0 (T.children 0 w').1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w').1)
      (t', CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w').1)
        (fun _ => T.kinkCount 1 w') (T.children 0 w').2 (z', GlobalPlumbingCore.normalZero))) at h
  generalize hc : T.children 0 w = c at h
  generalize hc' : T.children 0 w' = c' at h
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  obtain rfl : u' = u := (rootVertex_unique T u').trans (rootVertex_unique T u).symm
  have hp := blockIn_root_injective T u' h
  have hww : w = w' := by
    by_contra hne
    have hkk : k ≠ k' := by
      rintro rfl
      exact hne ((T.children 0).injective (hc.trans hc'.symm))
    have m1 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w) k
      (z, GlobalPlumbingCore.normalZero) t
    have m2 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w') k'
      (z', GlobalPlumbingCore.normalZero) t'
    rw [← hp] at m2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryFinite.disjoint_blocks (T.sign 0 u') hkk) m1 m2
  subst hww
  refine ⟨rfl, fun ht ht' => ?_⟩
  have hkk : k = k' := by
    have := hc.symm.trans hc'
    exact eq_of_heq (Sigma.mk.inj this).2
  subst hkk
  obtain ⟨rfl, hzz⟩ := track_injective (T.sign 0 u')
    (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 u') (fun _ => T.kinkCount 1 w) k
      (z, GlobalPlumbingCore.normalZero))
    (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 u') (fun _ => T.kinkCount 1 w) k
      (z', GlobalPlumbingCore.normalZero))
    (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w) k _)
    (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w) k _)
    (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w) k _)
    (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w) k _) t t' ht ht' hp
  have hz := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (T.sign 0 u')
    (fun _ => T.kinkCount 1 w) k).injective hzz
  obtain rfl : z = z' := congrArg Prod.fst hz
  rfl

/-! ### Contact laws -/

theorem t_lt_one_of_ne {t : I} (h : (t : ℝ) ≠ 1) : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h

theorem root_core_iff (T : LevelTree) (w : Vertex T 1) (t : I) (z : ChildCircle T w) :
    attachCylinder T w (t, z) ∈ rootCore T ↔ (t : ℝ) = 1 := by
  constructor
  · intro hm
    by_contra ht
    obtain ⟨u, hu⟩ := mem_iUnion.mp hm
    obtain ⟨c, ⟨c₀, rfl⟩, he⟩ := hu
    have h' := blockIn_eq_nodeBlock T he
    obtain rfl : u = parentOf T w := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
    have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective h'
    exact attachTrack_not_core T w t z (t_lt_one_of_ne ht) ⟨c₀, hcq⟩
  · intro ht
    obtain rfl : t = 1 := Subtype.ext ht
    exact mem_iUnion.mpr ⟨parentOf T w, attachCylinder_one T w z⟩

theorem child_cores_disjoint (T : LevelTree) (w w' : Vertex T 1) (hne : w ≠ w') :
    Disjoint (coreImage T 1 w) (coreImage T 1 w') := by
  rw [disjoint_left]
  rintro _ ⟨c, ⟨c₀, rfl⟩, rfl⟩ ⟨c', ⟨c₁, rfl⟩, he⟩
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hne)
    ⟨_, rfl⟩ ⟨_, (blockIn_eq_nodeBlock T he)⟩

theorem child_core_iff (T : LevelTree) (w : Vertex T 1) (t : I) (z : ChildCircle T w) (w' : Vertex T 1) :
    attachCylinder T w (t, z) ∈ coreImage T 1 w' ↔ w' = w ∧ (t : ℝ) = 0 := by
  constructor
  · rintro ⟨c, ⟨c₀, rfl⟩, he⟩
    have ht : (t : ℝ) = 0 := by
      by_contra ht
      exact attachCylinder_ne_child T w t z (lt_of_le_of_ne t.2.1 (Ne.symm ht)) w' _ he.symm
    obtain rfl : t = 0 := Subtype.ext ht
    refine ⟨?_, rfl⟩
    by_contra hne
    rw [attachCylinder_zero] at he
    exact disjoint_left.mp (child_cores_disjoint T w' w hne) ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, he.symm⟩
  · rintro ⟨rfl, ht⟩
    obtain rfl : t = 0 := Subtype.ext ht
    rw [attachCylinder_zero]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

theorem root_child_cores_disjoint (T : LevelTree) (w : Vertex T 1) :
    Disjoint (rootCore T) (coreImage T 1 w) := by
  rw [disjoint_left]
  rintro _ hm ⟨c', ⟨c₁, rfl⟩, he⟩
  obtain ⟨u, c, ⟨c₀, rfl⟩, hc⟩ := mem_iUnion.mp hm
  apply root_point_not_core T u _ w _ (blockIn_eq_nodeBlock T (hc.trans he.symm))
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact ⟨c₀, rfl⟩

/-! ### The standard spine model -/

theorem continuous_spineRep (T : LevelTree) : Continuous (spineRep T) :=
  continuous_sum_dom.mpr ⟨continuous_sigma fun w => (attachCylinder T w).continuous,
    continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_sigma fun _ => continuous_subtype_val⟩⟩

theorem continuous_spineEval (T : LevelTree) : Continuous (spineEval T) :=
  continuous_quot_lift _ (continuous_spineRep T)

theorem isCompact_coreImage (T : LevelTree) (d : ℕ) (v : Vertex T d) : IsCompact (coreImage T d v) :=
  (isCompact_range (FiniteKinkCore.coreDisk (T.sign d v)).continuous).image (blockIn T d v).continuous

instance (T : LevelTree) : CompactSpace (rootCore T) :=
  isCompact_iff_compactSpace.mp (isCompact_iUnion fun u => isCompact_coreImage T 0 u)

instance (T : LevelTree) (w : Vertex T 1) : CompactSpace (coreImage T 1 w) :=
  isCompact_iff_compactSpace.mp (isCompact_coreImage T 1 w)

instance (T : LevelTree) (w : Vertex T 1) : CompactSpace (ChildCircle T w) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

instance (T : LevelTree) : T2Space (BlockUnion T) :=
  (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).isEmbedding.t2Space

/-- Every class of the model has a base representative or a cylinder-interior representative. -/
theorem spine_normal_form (T : LevelTree) (x : SpineModel T) :
    (∃ b : SpineBase T, x = Quot.mk _ (Sum.inr b)) ∨
      (∃ (w : Vertex T 1) (t : I) (z : ChildCircle T w), 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
        x = Quot.mk _ (Sum.inl ⟨w, (t, z)⟩)) := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inr b => exact Or.inl ⟨b, rfl⟩
    | inl c =>
      rcases c with ⟨w, t, z⟩
      by_cases h0 : (t : ℝ) = 0
      · obtain rfl : t = 0 := Subtype.ext h0
        exact Or.inl ⟨spineGlue T (Sum.inr ⟨w, z⟩), Quot.sound ⟨Sum.inr ⟨w, z⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
      · by_cases h1 : (t : ℝ) = 1
        · obtain rfl : t = 1 := Subtype.ext h1
          exact Or.inl ⟨spineGlue T (Sum.inl ⟨w, z⟩), Quot.sound ⟨Sum.inl ⟨w, z⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact Or.inr ⟨w, t, z, lt_of_le_of_ne t.2.1 (Ne.symm h0), t_lt_one_of_ne h1, rfl⟩

theorem base_cylinder_ne (T : LevelTree) (b : SpineBase T) (w : Vertex T 1) (t : I) (z : ChildCircle T w)
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    spineRep T (Sum.inr b) ≠ spineRep T (Sum.inl ⟨w, (t, z)⟩) := by
  intro h
  rcases b with r | ⟨w', c⟩
  · change (r : BlockUnion T) = attachCylinder T w (t, z) at h
    have hm : attachCylinder T w (t, z) ∈ rootCore T := h ▸ r.2
    exact h1.ne ((root_core_iff T w t z).mp hm)
  · change (c : BlockUnion T) = attachCylinder T w (t, z) at h
    have hm : attachCylinder T w (t, z) ∈ coreImage T 1 w' := h ▸ c.2
    exact h0.ne' ((child_core_iff T w t z w').mp hm).2

theorem base_injective (T : LevelTree) (b b' : SpineBase T)
    (h : spineRep T (Sum.inr b) = spineRep T (Sum.inr b')) : b = b' := by
  rcases b with r | ⟨w, c⟩ <;> rcases b' with r' | ⟨w', c'⟩
  · exact congrArg Sum.inl (Subtype.ext h)
  · change (r : BlockUnion T) = c' at h
    exact (disjoint_left.mp (root_child_cores_disjoint T w') r.2 (h ▸ c'.2)).elim
  · change (c : BlockUnion T) = r' at h
    exact (disjoint_left.mp (root_child_cores_disjoint T w) r'.2 (h ▸ c.2)).elim
  · change (c : BlockUnion T) = c' at h
    by_cases hw : w = w'
    · subst hw
      obtain rfl : c = c' := Subtype.ext h
      rfl
    · exact (disjoint_left.mp (child_cores_disjoint T w w' hw) c.2 (h ▸ c'.2)).elim

theorem spineEval_injective (T : LevelTree) : Injective (spineEval T) := by
  intro x y h
  rcases spine_normal_form T x with ⟨b, rfl⟩ | ⟨w, t, z, h0, h1, rfl⟩ <;>
    rcases spine_normal_form T y with ⟨b', rfl⟩ | ⟨w', t', z', h0', h1', rfl⟩
  · rw [base_injective T b b' h]
  · exact (base_cylinder_ne T b w' t' z' h0' h1' h).elim
  · exact (base_cylinder_ne T b' w t z h0 h1 h.symm).elim
  · rw [(attachCylinder_eq T w w' t t' z z' h).2 h1 h1']

theorem range_spineEval (T : LevelTree) : range (spineEval T) = lowSpine T := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨w, p⟩ | r | ⟨w, c⟩
      · exact Or.inr (mem_iUnion.mpr ⟨w, p, rfl⟩)
      · exact Or.inl (Or.inl r.2)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, c.2⟩))
  · rintro ((h | h) | h)
    · exact ⟨Quot.mk _ (Sum.inr (Sum.inl ⟨y, h⟩)), rfl⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.mp h
      exact ⟨Quot.mk _ (Sum.inr (Sum.inr ⟨w, ⟨y, hw⟩⟩)), rfl⟩
    · obtain ⟨w, p, rfl⟩ := mem_iUnion.mp h
      exact ⟨Quot.mk _ (Sum.inl ⟨w, p⟩), rfl⟩

theorem isClosedEmbedding_spineEval (T : LevelTree) : IsClosedEmbedding (spineEval T) :=
  (continuous_spineEval T).isClosedEmbedding (spineEval_injective T)

/-- **CP1b.** -/
theorem cp1b : cp1bTarget := fun T =>
  ⟨fun w w' t t' z z' ht ht' h => (attachCylinder_eq T w w' t t' z z' h).2 ht ht',
   fun w w' hne => disjoint_left.mpr (by
     rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨⟨t', z'⟩, h⟩
     exact hne (attachCylinder_eq T w' w t' t z' z h).1.symm),
   root_core_iff T,
   child_core_iff T,
   root_child_cores_disjoint T,
   child_cores_disjoint T,
   isClosedEmbedding_spineEval T,
   range_spineEval T⟩

/-- The low spine IS the standard two-stage spine, as a homeomorphism that is the original map on
every piece. -/
def spineHomeomorph (T : LevelTree) : SpineModel T ≃ₜ lowSpine T :=
  (isClosedEmbedding_spineEval T).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_spineEval T))

theorem spineHomeomorph_apply (T : LevelTree) (x : SpineModel T) :
    (spineHomeomorph T x : BlockUnion T) = spineEval T x := rfl

end Poincare4D.ThreeStageMeridian
