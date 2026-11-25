import A9ZInhabitantsR2
import R3v2Transfer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false

open Set Metric Topology Filter
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label outerRadius)
open ThreeStageSmoothAtlas (cdisk cdisk_out cdisk_le cReg)
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (block_not_mem_two_levels)
open Poincare4D.ActualLowSpinePi1Proof Poincare4D.ActualLowSpinePi1Next
open A9X A9Y

/-! ### Part 1: Port separation for clauses (a) and (b) -/

private def PortZone {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPlumbing.Space sign) : Prop :=
  (p ∈ range (FiniteKinkPlumbing.localInclusion sign k)) ∨
  (∃ o : FiniteKinkPorts.Outside n,
    p = FiniteKinkPlumbing.outsideInclusion sign o ∧ |(o.1 : ℂ).re - 4 * (k : ℝ)| < 3 / 2)

private theorem local_outside_re_bound {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (x : GlobalSelfPlumbing.LocalPatch (sign k)) (o : FiniteKinkPorts.Outside n)
    (h : FiniteKinkPlumbing.localInclusion sign k x = FiniteKinkPlumbing.outsideInclusion sign o) :
    |(o.1 : ℂ).re - 4 * (k : ℝ)| ≤ 5 / 4 := by
  obtain ⟨t, ht1, ht2⟩ := (DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff
    (FiniteKinkPlumbing.localPorts sign) (FiniteKinkPorts.outsidePort (n := n))
    (FiniteKinkPorts.injective_outsidePort n) ⟨k, x⟩ o).mp h
  have hk : t.1.1 = k := congrArg Sigma.fst ht1
  have ho : (o.1 : ℂ) = FiniteKinkPorts.center t.1 + (t.2.1 : ℂ) :=
    (congrArg (fun q : FiniteKinkPorts.Outside n => (q.1 : ℂ)) ht2).symm
  have hnorm : |(t.2.1 : ℂ).re| ≤ 1 / 4 := by
    have h1 := Complex.abs_re_le_norm (t.2.1 : ℂ)
    rw [mem_sphere_zero_iff_norm.mp t.2.1.property] at h1
    norm_num [portRadius] at h1; exact h1
  have hc : (FiniteKinkPorts.center t.1).re = 4 * (k : ℝ) + (if t.1.2 then -1 else 1) := by
    simp [FiniteKinkPorts.center, FiniteKinkPorts.centerReal, hk]
  rw [ho, Complex.add_re, hc]
  have h1 := abs_le.mp hnorm
  cases t.1.2 <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem portZone_disjoint {n : ℕ} (sign : Fin n → Bool) {k l : Fin n} (hkl : k ≠ l)
    {p : FiniteKinkPlumbing.Space sign} (hk : PortZone sign k p) (hl : PortZone sign l p) : False := by
  have hgap : (4 : ℝ) ≤ |4 * (k : ℝ) - 4 * (l : ℝ)| := by
    have hv : k.val ≠ l.val := fun h => hkl (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have hg : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact (by linarith : (4 : ℝ) ≤ -(4 * (k : ℝ) - 4 * (l : ℝ))).trans (neg_le_abs _)
    · have hg : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact (by linarith : (4 : ℝ) ≤ 4 * (k : ℝ) - 4 * (l : ℝ)).trans (le_abs_self _)
  rcases hk with ⟨x, rfl⟩ | ⟨o₁, rfl, ho₁⟩
  · rcases hl with ⟨y, hy⟩ | ⟨o₂, ho₂, hre₂⟩
    · exact Set.disjoint_left.mp (FiniteKinkPlumbing.disjoint_locals sign hkl) ⟨x, rfl⟩ ⟨y, hy⟩
    · have hre₁ := local_outside_re_bound sign k x o₂ ho₂
      have h1 := abs_le.mp hre₁; have h2 := abs_lt.mp hre₂
      have : |4 * (k : ℝ) - 4 * (l : ℝ)| < 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · rcases hl with ⟨y, hy⟩ | ⟨o₂, ho₂, hre₂⟩
    · have hre₂ := local_outside_re_bound sign l y o₁ hy
      have h1 := abs_lt.mp ho₁; have h2 := abs_le.mp hre₂
      have : |4 * (k : ℝ) - 4 * (l : ℝ)| < 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · have heq := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective ho₂
      subst heq
      have h1 := abs_lt.mp ho₁; have h2 := abs_lt.mp hre₂
      have : |4 * (k : ℝ) - 4 * (l : ℝ)| < 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith

private theorem cdisk_portZone {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (q : cReg ((k, j) : Label n)) : PortZone sign k (cdisk sign (k, j) q) := by
  by_cases hd : portRadius ≤ dist (q : Ambient).1 (FiniteKinkPorts.center ((k, j) : Label n))
  · right
    refine ⟨_, cdisk_out sign (k, j) q hd, ?_⟩
    have hlt : |((q : Ambient).1).re - (FiniteKinkPorts.center ((k, j) : Label n)).re| < 1 / 2 := by
      have h1 := Complex.abs_re_le_norm ((q : Ambient).1 - FiniteKinkPorts.center ((k, j) : Label n))
      rw [Complex.sub_re] at h1
      exact h1.trans_lt (by simpa [dist_eq_norm] using q.2.2.1)
    have hc : (FiniteKinkPorts.center ((k, j) : Label n)).re = 4 * (k : ℝ) + (if j then -1 else 1) := by
      simp [FiniteKinkPorts.center, FiniteKinkPorts.centerReal]
    rw [hc] at hlt
    have h1 := abs_lt.mp hlt
    cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h1 ⊢ <;>
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · left
    exact ⟨_, (cdisk_le sign (k, j) q (not_le.mp hd).le).symm⟩

private theorem collarCylRaw_portZone {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1}
    (P : CollarPortParams S a) (u τ : unitInterval) :
    ∃ p : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      P.collarCylRaw 1 u τ = blockIn Q 2 1 one_le_two a.1 p ∧
      PortZone (Q.sign 1 a.1) a.2 p := by
  unfold CollarPortParams.collarCylRaw
  split_ifs with h1 h2 h3
  · exact ⟨_, rfl, cdisk_portZone (Q.sign 1 a.1) a.2 false _⟩
  · exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩
  · exact ⟨_, rfl, cdisk_portZone (Q.sign 1 a.1) a.2 true _⟩
  · refine ⟨_, rfl, Or.inr ⟨_, rfl, ?_⟩⟩
    have hτ : τ.val ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge h3, τ.2.2⟩
    have hco := (P.outsidePoint_coords zero_le_one le_rfl u.2.1 u.2.2 hτ).1
    set t := 2 - 2 * τ.val; set s := t * (1 - t)
    have hs0 : 0 ≤ s := mul_nonneg (by dsimp [t]; linarith [hτ.2]) (by dsimp [t]; linarith [hτ.1])
    have hre2 : (BoundaryPeriodicOutside.gamma t 0).re ^ 2 ≤ 1 := by
      rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep
      rw [show 1 - 2 * (3 * t ^ 2 - 2 * t ^ 3) = (1 - 2 * t) * (1 + 2 * s) by dsimp [s]; ring,
        mul_pow, show (1 - 2 * t) ^ 2 = 1 - 4 * s by dsimp [s]; ring]
      nlinarith [sq_nonneg s]
    have hbc : (FiniteKinkGeneratorTubes.blockCenter a.2).re = 4 * (a.2 : ℝ) := rfl
    change |(P.outsidePoint 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 hτ).1.val.re - 4 * (a.2 : ℝ)| < 3 / 2
    rw [hco, Complex.add_re, hbc, add_sub_cancel_left]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private theorem blockIn_depth1_portZone_ne {Q : LevelTree} {a b : PortIndex Q 1} (hab : a ≠ b)
    {pa : FiniteKinkPlumbing.Space (Q.sign 1 a.1)} {pb : FiniteKinkPlumbing.Space (Q.sign 1 b.1)}
    (ha : PortZone (Q.sign 1 a.1) a.2 pa) (hb : PortZone (Q.sign 1 b.1) b.2 pb) :
    blockIn Q 2 1 one_le_two a.1 pa ≠ blockIn Q 2 1 one_le_two b.1 pb := fun he => by
  by_cases hv : a.1 = b.1
  · rcases a with ⟨v, ka⟩; rcases b with ⟨v', kb⟩
    dsimp only at hv; subst v'
    have hne : ka ≠ kb := fun h => hab (by subst h; rfl)
    have hp := SmoothStageLead.blockIn_injective Q 2 1 one_le_two v he
    exact portZone_disjoint (Q.sign 1 v) hne ha (hp ▸ hb)
  · have hnode : nodeBlock Q 1 a.1 pa = nodeBlock Q 1 b.1 pb := congrArg Subtype.val he
    have ha_reg : nodeBlock Q 1 a.1 pa ∈ region Q 1 a.1 := by
      rw [region_layer_cover]; exact Or.inl ⟨pa, rfl⟩
    have hb_reg : nodeBlock Q 1 b.1 pb ∈ region Q 1 b.1 := by
      rw [region_layer_cover]; exact Or.inl ⟨pb, rfl⟩
    exact Set.disjoint_left.mp (disjoint_regions Q 1 hv) ha_reg (hnode ▸ hb_reg)

private theorem collarCore_exterior_portZone {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a : PortIndex Q 1) {z : Plane} (hz : (collarPortParams S hSeam a).r ≤ ‖z‖) :
    ∃ p : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      ((collarPortParams S hSeam a).collarCore z).val = blockIn Q 2 1 one_le_two a.1 p ∧
      PortZone (Q.sign 1 a.1) a.2 p := by
  let P := collarPortParams S hSeam a
  obtain ⟨p, hp, hz'⟩ := collarCylRaw_portZone P
    ⟨P.r / ‖z‖, div_nonneg P.r_pos.le (P.r_pos.trans_le hz).le, (div_le_one (P.r_pos.trans_le hz)).mpr hz⟩
    ⟨Int.fract (seamPhaseLift 0 z), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  exact ⟨p, (P.collarCore_eq_cylRaw_fract 0 hz).trans hp, hz'⟩

private theorem collarCore_diskInterior_ne_depth1 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a : PortIndex Q 1) {z : Plane} (hz : ‖z‖ < (collarPortParams S hSeam a).r)
    (v : Vertex Q 1) (p : FiniteKinkPlumbing.Space (Q.sign 1 v)) :
    ((collarPortParams S hSeam a).collarCore z).val ≠ blockIn Q 2 1 one_le_two v p := fun he => by
  let P := collarPortParams S hSeam a
  obtain ⟨q, hq⟩ := joinedCore_diskInterior_read_child a z hz
  have h1 : (P.collarCore z).val = (joinedCore a z).val :=
    (P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz.le⟩).trans
      (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz.le⟩).symm
  have h := hq.symm.trans (h1.symm.trans he)
  have hn := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val h)
  exact (by decide : (2 : ℕ) ≠ 1) (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)

/-- Graded clause (a): distinct ports have disjoint collar cores. -/
theorem collarCore_disjoint {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a b : PortIndex Q 1) (hab : a ≠ b) :
    Disjoint (range (collarPortParams S hSeam a).collarCore)
      (range (collarPortParams S hSeam b).collarCore) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  let Pa := collarPortParams S hSeam a
  let Pb := collarPortParams S hSeam b
  have hval : (Pa.collarCore x).val = (Pb.collarCore y).val := congrArg Subtype.val hy.symm
  rcases lt_or_ge ‖x‖ Pa.r with hx | hx
  · rcases lt_or_ge ‖y‖ Pb.r with hy' | hy'
    · obtain ⟨qa, hqa⟩ := joinedCore_diskInterior_read_child a x hx
      obtain ⟨qb, hqb⟩ := joinedCore_diskInterior_read_child b y hy'
      have h1 : (Pa.collarCore x).val = (joinedCore a x).val :=
        (Pa.collarCore_disk ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩).trans
          (joinTrack_disk a 1 ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩).symm
      have h2 : (Pb.collarCore y).val = (joinedCore b y).val :=
        (Pb.collarCore_disk ⟨y, mem_closedBall_zero_iff.mpr hy'.le⟩).trans
          (joinTrack_disk b 1 ⟨y, mem_closedBall_zero_iff.mpr hy'.le⟩).symm
      have h := hqa.symm.trans (h1.symm.trans (hval.trans (h2.trans hqb)))
      have hn := SmoothStageLead.nodeBlock_eq_of_interior Q qa.property (congrArg Subtype.val h)
      have hv : (Q.children 1).symm a = (Q.children 1).symm b :=
        eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst hn)).2
      exact hab ((Q.children 1).symm.injective hv)
    · obtain ⟨pb, hpb, _⟩ := collarCore_exterior_portZone S hSeam b hy'
      exact collarCore_diskInterior_ne_depth1 S hSeam a hx b.1 pb (hval.trans hpb)
  · rcases lt_or_ge ‖y‖ Pb.r with hy' | hy'
    · obtain ⟨pa, hpa, _⟩ := collarCore_exterior_portZone S hSeam a hx
      exact collarCore_diskInterior_ne_depth1 S hSeam b hy' a.1 pa (hval.symm.trans hpa)
    · obtain ⟨pa, hpa, hza⟩ := collarCore_exterior_portZone S hSeam a hx
      obtain ⟨pb, hpb, hzb⟩ := collarCore_exterior_portZone S hSeam b hy'
      exact blockIn_depth1_portZone_ne hab hza hzb (hpa.symm.trans (hval.trans hpb))

/-- Graded clause (b): the inward torus of port `a` is disjoint from the collar core of any other port `b`. -/
theorem joinedTorus_disjoint_collarCore {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a b : PortIndex Q 1) (hab : a ≠ b) :
    Disjoint (range (joinedTorus a))
      (range (collarPortParams S hSeam b).collarCore) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨y, hy⟩
  let Pb := collarPortParams S hSeam b
  have hval : (joinedTorus a p).val = (Pb.collarCore y).val := congrArg Subtype.val hy.symm
  obtain ⟨v, hv, _, _⟩ := inwardTorus_raw_read a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds p
  have htor : (joinedTorus a p).val = blockIn Q 2 1 one_le_two a.1
      (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
        ((BlockSpineConstruction.localCoordinates (Q.sign 1 a.1 a.2)).symm v)) := hv
  rcases lt_or_ge ‖y‖ Pb.r with hy' | hy'
  · exact collarCore_diskInterior_ne_depth1 S hSeam b hy' a.1 _ (hval.symm.trans htor)
  · obtain ⟨pb, hpb, hzb⟩ := collarCore_exterior_portZone S hSeam b hy'
    exact blockIn_depth1_portZone_ne hab (Or.inl ⟨_, rfl⟩) hzb (htor.symm.trans (hval.trans hpb))

/-! ### Part 2: Clause (c) `collarCore_normalCrossings_general` -/

/-- Graded clause (c): normal crossings for `collarCoreImmersion` with arbitrary child kink count
(including `0` and `≥ 2`). -/
def collarCore_normalCrossings_general {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a : PortIndex Q 1)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    NormalCrossings ((collarPortParams S hSeam a).collarCoreImmersion C hC hcover) :=
  let P := collarPortParams S hSeam a
  have hdisk_eq : ∀ {z : Plane}, ‖z‖ ≤ P.r → P.collarCore z = joinedCore a z := fun {z} hz =>
    Subtype.ext ((P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩).trans
      (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz⟩).symm)
  have hlt_c : ∀ (k : Fin (childCount Q 1 a)) (j : Bool), ‖FiniteKinkPorts.center (k, j)‖ < P.r := fun k j => by
    have h1 := FiniteKinkPorts.norm_center_le (k, j); unfold CollarPortParams.r outerRadius; linarith
  { count := childCount Q 1 a
    first := fun k => FiniteKinkPorts.center (k, false)
    second := fun k => FiniteKinkPorts.center (k, true)
    distinct := fun k => child_centres_distinct k
    transverse := fun k => by
      have hmeet : P.collarCore (FiniteKinkPorts.center (k, false)) = P.collarCore (FiniteKinkPorts.center (k, true)) := by
        rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
        exact joinedCore_child_centres_meet a k
      refine ⟨mem_univ _, mem_univ _, hmeet, ?_⟩
      unfold intersectionDerivative
      have hsheet : ∀ j : Bool,
          sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
            (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, j)) (P.collarCore (FiniteKinkPorts.center (k, false))) =ᶠ[𝓝 (FiniteKinkPorts.center (k, j))]
          fun w : Plane => C.chart (joinedCore a (FiniteKinkPorts.center (k, false))).val.val (joinedCore a w).val.val := fun j => by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hlt_c k j)] with w hw
        change C.chart (P.collarCore (FiniteKinkPorts.center (k, false))).val.val (P.collarCore w).val.val = _
        rw [hdisk_eq (hlt_c k false).le, hdisk_eq hw.le]
      change LinearMap.det ((fderiv ℝ
        (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, false)) (P.collarCore (FiniteKinkPorts.center (k, false)))) (FiniteKinkPorts.center (k, false))).coprod
        (fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, true)) (P.collarCore (FiniteKinkPorts.center (k, false)))) (FiniteKinkPorts.center (k, true)))).toLinearMap ≠ 0
      rw [(hsheet false).fderiv_eq, (hsheet true).fderiv_eq]
      exact joinedCore_child_crossing_det S C hC hcover a k
    complete := fun x y hne => by
      constructor
      · intro hxy
        have hx : ‖x‖ ≤ P.r := le_of_not_gt fun hx => hne (P.collarCore_noExteriorDoublePoints x y (Or.inl hx) hxy)
        have hy : ‖y‖ ≤ P.r := le_of_not_gt fun hy => hne (P.collarCore_noExteriorDoublePoints x y (Or.inr hy) hxy)
        let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
        let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨y, mem_closedBall_zero_iff.mpr hy⟩
        let v := (Q.children 1).symm a
        have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
          (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hxy).trans (P.collarCore_disk Y))
        rcases childDisk_coincidence_classification (Q.sign 2 v) X Y
            (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨j, hj⟩
        · exact (hne (congrArg Subtype.val he)).elim
        · exact ⟨j, hj.imp (fun ⟨hx', hy'⟩ => ⟨hx'.symm, hy'.symm⟩) (fun ⟨hx', hy'⟩ => ⟨hy'.symm, hx'.symm⟩)⟩
      · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
          exact joinedCore_child_centres_meet a k
        · rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
          exact (joinedCore_child_centres_meet a k).symm
    simple := fun i j hij => by
      by_contra hne
      have hcn : FiniteKinkPorts.center (i, false) ≠ FiniteKinkPorts.center (j, false) := fun he => by
        have hsep := FiniteKinkPorts.center_separation (i, false) (j, false)
          (fun h => hne (congrArg Prod.fst h))
        rw [he, dist_self] at hsep; linarith
      let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨FiniteKinkPorts.center (i, false), mem_closedBall_zero_iff.mpr (hlt_c i false).le⟩
      let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨FiniteKinkPorts.center (j, false), mem_closedBall_zero_iff.mpr (hlt_c j false).le⟩
      let v := (Q.children 1).symm a
      have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
        (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hij).trans (P.collarCore_disk Y))
      rcases childDisk_coincidence_classification (Q.sign 2 v) X Y
          (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨k, ⟨_, hy⟩ | ⟨hx, _⟩⟩
      · exact hcn (congrArg Subtype.val he)
      · let k' : Fin (childCount Q 1 a) := k
        have hsep := FiniteKinkPorts.center_separation (j, false) (k', true)
          (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hy' : FiniteKinkPorts.center (j, false) = FiniteKinkPorts.center (k', true) := hy
        rw [hy', dist_self] at hsep; linarith
      · let k' : Fin (childCount Q 1 a) := k
        have hsep := FiniteKinkPorts.center_separation (i, false) (k', true)
          (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hx' : FiniteKinkPorts.center (i, false) = FiniteKinkPorts.center (k', true) := hx
        rw [hx', dist_self] at hsep; linarith }

/-! ### Part 3: Unconditional path-connectedness of `Complement Q` & clause (d) `collarCore_based` -/

private theorem block_pathConnected {n : ℕ} (sign : Fin n → Bool) :
    PathConnectedSpace (FiniteKinkPlumbing.Space sign) := by
  have : PathConnectedSpace (FiniteKinkCore.SourceDisk n) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Plane) (FiniteKinkPorts.outerRadius n)).isPathConnected
        ⟨0, mem_closedBall_self (FiniteKinkPorts.outerRadius_pos n).le⟩)
  have hcore_pc : IsPathConnected (FiniteKinkRetraction.coreSet sign) := by
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact isPathConnected_range (FiniteKinkCore.coreDisk sign).continuous
  obtain ⟨c₀, hc₀⟩ := hcore_pc.nonempty
  refine ⟨⟨c₀⟩, fun x y => ?_⟩
  have to_c₀ : ∀ p : FiniteKinkPlumbing.Space sign, Joined p c₀ := fun p => by
    let γ : Path p (FiniteKinkRetraction.homotopyFun sign (1, p)) :=
      { toFun := fun t => FiniteKinkRetraction.homotopyFun sign (t, p)
        continuous_toFun := (FiniteKinkRetraction.continuous_homotopyFun sign).comp
          (continuous_id.prodMk continuous_const)
        source' := FiniteKinkRetraction.homotopyFun_zero sign p
        target' := rfl }
    exact Joined.trans (⟨γ⟩ : Joined p _)
      (hcore_pc.joinedIn _ (FiniteKinkRetraction.homotopyFun_one_mem_core sign p) _ hc₀).joined
  exact (to_c₀ x).trans (to_c₀ y).symm

private theorem coreCompl_isPathConnected {n : ℕ} (sign : Fin n → Bool) :
    IsPathConnected (ActualPositiveRayOpenProof.coreCompl sign) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space sign) := block_pathConnected sign
  have hne : (ActualPositiveRayOpenProof.coreCompl sign).Nonempty := by
    refine ⟨FiniteKinkPlumbing.outsideInclusion sign (ThreeStageMeridian.meridianOutside n one), ?_⟩
    change _ ∉ range (FiniteKinkCore.coreDisk sign)
    rw [FiniteKinkRetraction.range_coreDisk, outside_core_iff]
    intro h0
    have hval : (ThreeStageMeridian.meridianOutside n one).2.val = ThreeStageMeridian.meridianRadius • (one : ℂ) := rfl
    rw [h0] at hval
    have hne1 : (one : ℂ) ≠ 0 := by change (1 : ℂ) ≠ 0; norm_num
    have hner : ThreeStageMeridian.meridianRadius ≠ 0 := by
      norm_num [ThreeStageMeridian.meridianRadius, GlobalSelfPlumbing.normalRadius]
    exact smul_ne_zero hner hne1 hval.symm
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have hx₀' : x₀ ∉ FiniteKinkRetraction.coreSet sign := by
    rw [← FiniteKinkRetraction.range_coreDisk]; exact hx₀
  have hy' : y ∉ FiniteKinkRetraction.coreSet sign := by
    rw [← FiniteKinkRetraction.range_coreDisk]; exact hy
  obtain ⟨p, hp, _⟩ := block_path_pushoff sign hx₀' hy' (PathConnectedSpace.somePath x₀ y)
  refine ⟨p, fun t => ?_⟩
  change p t ∉ range (FiniteKinkCore.coreDisk sign)
  rw [FiniteKinkRetraction.range_coreDisk]
  exact hp t

private def rootBase (Q : LevelTree) (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q)) :
    RootComplement Q :=
  ⟨rootBlock Q b₀.val, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, b₀.val, rfl⟩⟩,
    not_rootCore_of Q b₀.property⟩

private theorem joined_root_base (Q : LevelTree)
    (b₀ p : ActualPositiveRayOpenProof.coreCompl (rsign Q)) :
    Joined (rootBase Q p) (rootBase Q b₀) := by
  have : PathConnectedSpace (ActualPositiveRayOpenProof.coreCompl (rsign Q)) :=
    isPathConnected_iff_pathConnectedSpace.mp (coreCompl_isPathConnected (rsign Q))
  have hc : Continuous (rootBase Q) :=
    ((rootBlock Q).continuous.comp continuous_subtype_val).subtype_mk _
  exact (PathConnectedSpace.joined p b₀).map hc

private theorem joined_depth1_base (Q : LevelTree)
    (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 1) (p : FiniteKinkPlumbing.Space (Q.sign 1 v)) :
    Joined (⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
      childBlock_not_rootCore Q v p⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 1 v)) := block_pathConnected _
  let f1 : FiniteKinkPlumbing.Space (Q.sign 1 v) → RootComplement Q := fun q =>
    ⟨InfiniteCorrected.blockIn Q 1 v q, childBlock_mem_prefix Q v q, childBlock_not_rootCore Q v q⟩
  have hf1 : Continuous f1 := (InfiniteCorrected.blockIn Q 1 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 1 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v) a
  let rpt0 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 v).1)
    (fun _ => Q.kinkCount 1 v) (Q.children 0 v).2 a
  have hseam0 : InfiniteCorrected.blockIn Q 0 (Q.children 0 v).1 rpt0 =
      InfiniteCorrected.blockIn Q 1 v q₀ :=
    Quotient.sound (s := InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (InfiniteCorrected.Edge.seam 0 v a))
  obtain ⟨rpt, hrpt⟩ := vertex0_transport Q (Q.children 0 v).1 rpt0
  have hseam : InfiniteCorrected.blockIn Q 1 v q₀ = rootBlock Q rpt := hseam0.symm.trans hrpt
  have hcore : rpt ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := by
    apply mem_coreCompl_of Q; rw [← hseam]; exact childBlock_not_rootCore Q v q₀
  have h1 : Joined (f1 p) (f1 q₀) := (PathConnectedSpace.joined p q₀).map hf1
  have h2 : f1 q₀ = rootBase Q ⟨rpt, hcore⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_root_base Q b₀ ⟨rpt, hcore⟩)

private theorem joined_depth2_base (Q : LevelTree)
    (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 2) (p : FiniteKinkPlumbing.Space (Q.sign 2 v))
    (hm : InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q) :
    Joined (⟨InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 2 v)) := block_pathConnected _
  have hmem2 : ∀ q : FiniteKinkPlumbing.Space (Q.sign 2 v),
      InfiniteCorrected.blockIn Q 2 v q ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      InfiniteCorrected.blockIn Q 2 v q ∉ RootCore Q := fun q => by
    refine ⟨mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨v, q, rfl⟩⟩, ?_⟩
    rintro ⟨c, -, he⟩
    have hnode : nodeBlock Q 0 (rootVertex Q) c = nodeBlock Q 2 v q :=
      (compare_block Q 0 (rootVertex Q) c).symm.trans
        ((congrArg (compare Q) he).trans (compare_block Q 2 v q))
    have hreg : nodeBlock Q 2 v q ∈ region Q 2 v := by
      rw [region_layer_cover Q 2 v]; exact Or.inl ⟨q, rfl⟩
    exact block_not_mem_two_levels Q 0 (rootVertex Q) c
      (by rw [hnode]; exact mem_iUnion.mpr ⟨v, hreg⟩)
  let f2 : FiniteKinkPlumbing.Space (Q.sign 2 v) → RootComplement Q := fun q =>
    ⟨InfiniteCorrected.blockIn Q 2 v q, (hmem2 q).1, (hmem2 q).2⟩
  have hf2 : Continuous f2 := (InfiniteCorrected.blockIn Q 2 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 2 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 v) a
  let rpt1 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 v).1)
    (fun _ => Q.kinkCount 2 v) (Q.children 1 v).2 a
  have hseam : InfiniteCorrected.blockIn Q 2 v q₀ =
      InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1 :=
    (Quotient.sound (s := InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (InfiniteCorrected.Edge.seam 1 v a))).symm
  have h1 : Joined (f2 p) (f2 q₀) := (PathConnectedSpace.joined p q₀).map hf2
  have h2 : f2 q₀ = ⟨InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1,
      childBlock_mem_prefix Q _ _, childBlock_not_rootCore Q _ _⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_depth1_base Q b₀ (Q.children 1 v).1 rpt1)

private theorem rootComplement_pathConnected (Q : LevelTree) :
    PathConnectedSpace (RootComplement Q) := by
  obtain ⟨b₀, hb₀⟩ := (coreCompl_isPathConnected (rsign Q)).nonempty
  refine ⟨⟨rootBase Q ⟨b₀, hb₀⟩⟩, fun x y => ?_⟩
  have to_base : ∀ z : RootComplement Q, Joined z (rootBase Q ⟨b₀, hb₀⟩) := fun z => by
    obtain ⟨d, hd⟩ := mem_iUnion.mp z.2.1
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | _ | _ | k, hk⟩
    · obtain rfl := rootVertex_unique Q v
      have hc : p ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := mem_coreCompl_of Q (hp.symm ▸ z.2.2)
      have hz : z = rootBase Q ⟨p, hc⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_root_base Q ⟨b₀, hb₀⟩ ⟨p, hc⟩
    · have hz : z = ⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
          childBlock_not_rootCore Q v p⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth1_base Q ⟨b₀, hb₀⟩ v p
    · have hm : InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
          InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q := hp.symm ▸ z.property
      have hz : z = ⟨InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth2_base Q ⟨b₀, hb₀⟩ v p hm
    · omega
  exact (to_base x).trans (to_base y).symm

private theorem threeStageLowSpineComplement_joined (Q : LevelTree)
    (x y : ThreeStageMeridian.ThreeStageLowSpineComplement Q) : Joined x y := by
  have : PathConnectedSpace (RootComplement Q) := rootComplement_pathConnected Q
  let γ : Path (lowSpineRootInclusion Q x) (lowSpineRootInclusion Q y) :=
    PathConnectedSpace.somePath _ _
  let δ₀ := γ.map (pushX1 Q).continuous
  have hx_eq : pushX1 Q (lowSpineRootInclusion Q x) = lowSpineRootInclusion Q (pushY1 Q x) :=
    Subtype.ext rfl
  have hy_eq : pushX1 Q (lowSpineRootInclusion Q y) = lowSpineRootInclusion Q (pushY1 Q y) :=
    Subtype.ext rfl
  let δ := δ₀.cast hx_eq hy_eq
  have hδ : ∀ t, (δ t).val ∉ collarSet Q := fun t => pushFun_one_not_collar Q (γ t)
  let x' : CollarFree Q :=
    ⟨lowSpineRootInclusion Q (pushY1 Q x), pushFun_one_not_collar Q (lowSpineRootInclusion Q x)⟩
  let y' : CollarFree Q :=
    ⟨lowSpineRootInclusion Q (pushY1 Q y), pushFun_one_not_collar Q (lowSpineRootInclusion Q y)⟩
  let δ' : Path x' y' :=
    { toFun := fun t => ⟨δ t, hδ t⟩
      continuous_toFun := δ.continuous.subtype_mk hδ
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  have hbasis := row3CollarFreeGoodBasis Q
  obtain ⟨δ'', hδ'', _⟩ := path_pushoff_of_flat (isClosed_collarFreeSpine Q)
    (fun z hz => by
      obtain ⟨F, hF, -, -⟩ := hbasis z hz univ isOpen_univ (mem_univ z)
      exact ⟨F, hF⟩)
    (pushY1 Q x).2.2 (pushY1 Q y).2.2 δ'
  let mid : Path (pushY1 Q x) (pushY1 Q y) :=
    (liftOff δ'' (pushY1 Q x).2.2 (pushY1 Q y).2.2 hδ'').map (collarFreeInclusion Q).continuous
  exact ⟨((pushTrack Q x).trans mid).trans (pushTrack Q y).symm⟩

theorem complement_joined (Q : LevelTree) (x y : Complement Q) : Joined x y := by
  have hpc : ∀ a b : SpineComplement (carriedSpines Q 2) 1, Joined a b := fun a b => by
    let e := complementHomeomorph Q (ThreeStageMeridian.lowSpine Q) 1 (spine_pushforward Q)
    have h := (threeStageLowSpineComplement_joined Q (e.symm a) (e.symm b)).map e.continuous
    simpa only [e.apply_symm_apply] using h
  exact hpc x y

/-- Graded clause (d): every port's collar core is based at `collarCore a₀ 0` in `Complement Q`. -/
def collarCore_based {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ a : PortIndex Q 1) :
    BasedSurface (collarPortParams S hSeam a).collarCore
      ((collarPortParams S hSeam a₀).collarCore 0) :=
  ⟨0, (complement_joined Q _ _).somePath, fun z => Path.segment (0 : ℂ) z⟩

/-! ### Part 4: T1 (`generalCollarGeometryR2`) and T2 (`anyTreeGeometryR2`, `multiPortGeometryR2`) -/

def generalCollarGeometryR2 {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ : PortIndex Q 1)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    Row3GeometryR32 Q S joinSupportR2 where
  charts := C
  compatible := hC
  interior_covered := hcover
  base := (collarPortParams S hSeam a₀).collarCore 0
  core a := (collarPortParams S hSeam a).collarCore
  core_proper a := (collarPortParams S hSeam a).collarCore_proper
  core_off_boundary a z := (collarPortParams S hSeam a).collarCore_off_boundary z
  core_disjoint a b hab := collarCore_disjoint S hSeam a b hab
  core_track a := (collarPortParams S hSeam a).collarTrack
  core_track_proper a := (collarPortParams S hSeam a).collarTrack_proper
  core_track_zero a z := (collarPortParams S hSeam a).collarTrack_zero z
  core_track_one a z := (collarPortParams S hSeam a).collarTrack_one z
  bend_closed := joinSupportR2_closed
  core_track_fixed a m z hz := (collarPortParams S hSeam a).collarTrack_fixed m z hz
  core_immersion a := (collarPortParams S hSeam a).collarCoreImmersion C hC hcover
  core_regular _ := rfl
  crossings a := collarCore_normalCrossings_general S hSeam a C hC hcover
  core_based a := collarCore_based S hSeam a₀ a
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := (collarPortParams S hSeam a).collarCore_transverseSingle C hC hcover
  other_core a b hab := joinedTorus_disjoint_collarCore S hSeam a b hab

def anyTreeStageR2 (Q : LevelTree) : SmoothStage Q 2 :=
  (smoothStageWithSeamRead Q 2).choose

theorem anyTreeStageR2_seamRead (Q : LevelTree) : SeamRead (anyTreeStageR2 Q) :=
  (smoothStageWithSeamRead Q 2).choose_spec

def anyTreeAtlasR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    OrientedCharts A9Y.FourSpace (Handle Q) :=
  orientedStageInteriorAtlas (anyTreeStageR2 Q)
    (stageInteriorReference_actual (anyTreeStageR2 Q) a₀)

def anyTreeGeometryR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    Row3GeometryR32 Q (anyTreeStageR2 Q) joinSupportR2 :=
  generalCollarGeometryR2 (anyTreeStageR2 Q) (anyTreeStageR2_seamRead Q) a₀
    (anyTreeAtlasR2 Q a₀)
    (orientedStageInteriorAtlas_compatible _ _)
    (orientedStageInteriorAtlas_cover _ _)

def dualSignMultiPortTree : LevelTree where
  width
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | _ + 3 => 3
  width_zero := rfl
  kinkCount
    | 0, _ => 2
    | 1, v => if v.val = 0 then 2 else 1
    | 2, v => if v.val = 0 then 2 else if v.val = 1 then 0 else 1
    | _ + 3, _ => 1
  sign
    | 0, _, _ => false
    | 1, v, k => if v.val = 0 then (if k.val = 0 then false else true) else true
    | 2, _, _ => false
    | _ + 3, _, _ => false
  children
    | 0 =>
      { toFun := fun i => ⟨⟨0, by decide⟩, i⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v; rfl }
    | 1 =>
      { toFun := fun i =>
          if i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
          else if i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
          else ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
        invFun := fun p =>
          if p.1.val = 0 then (if p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          else ⟨2, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v <;> fin_cases k <;> rfl }
    | 2 =>
      { toFun := fun i =>
          if i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
          else if i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
          else ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
        invFun := fun p =>
          if p.1.val = 0 then (if p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          else ⟨2, by decide⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases v <;> fin_cases k <;> rfl }
    | _ + 3 =>
      { toFun := fun i => ⟨i, ⟨0, Nat.zero_lt_one⟩⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by fin_cases k; rfl }

def multiPortA : PortIndex dualSignMultiPortTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def multiPortB : PortIndex dualSignMultiPortTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
def multiPortC : PortIndex dualSignMultiPortTree 1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

theorem multiPortA_ne_multiPortB : multiPortA ≠ multiPortB := by decide
theorem multiPortA_same_block_B : multiPortA.1 = multiPortB.1 := rfl
theorem multiPortA_diff_block_C : multiPortA.1 ≠ multiPortC.1 := by decide
theorem multiPortA_sign : dualSignMultiPortTree.sign 1 multiPortA.1 multiPortA.2 = false := rfl
theorem multiPortB_sign : dualSignMultiPortTree.sign 1 multiPortB.1 multiPortB.2 = true := rfl
theorem multiPortA_childCount : childCount dualSignMultiPortTree 1 multiPortA = 2 := rfl
theorem multiPortB_childCount : childCount dualSignMultiPortTree 1 multiPortB = 0 := rfl
theorem multiPortC_childCount : childCount dualSignMultiPortTree 1 multiPortC = 1 := rfl

def multiPortStageR2 : SmoothStage dualSignMultiPortTree 2 :=
  anyTreeStageR2 dualSignMultiPortTree

def multiPortGeometryR2 :
    Row3GeometryR32 dualSignMultiPortTree multiPortStageR2 joinSupportR2 :=
  anyTreeGeometryR2 dualSignMultiPortTree multiPortA

/-! ### Exact type check against `unaryCollarGeometryR2` -/

example :
    ∀ {Q : FiniteBranchingPlumbingTower.LevelTree}
      (S : PlacementContractR3.SmoothStage Q 2)
      (_hSeam : Poincare4D.A9Y.SeamRead S)
      (_a₀ : FiniteBranchingPlumbingTower.PortIndex Q 1)
      (C : Thm51Rows34.R2.OrientedCharts Poincare4D.A9Y.FourSpace (PlacementContractR3.Handle Q)),
      Thm51Rows34.R2.RootChartsCompatible S C →
      (∀ x : PlacementContractR3.Stage Q 2, x ∉ PlacementContractR3.physicalBoundary Q 2 → x.val ∈ C.regular) →
      Poincare4D.A9X.Row3GeometryR32 Q S Poincare4D.A9Y.joinSupportR2 :=
  @Poincare4D.A9G.generalCollarGeometryR2

#print axioms Poincare4D.A9G.collarCore_disjoint
#print axioms Poincare4D.A9G.joinedTorus_disjoint_collarCore
#print axioms Poincare4D.A9G.collarCore_normalCrossings_general
#print axioms Poincare4D.A9G.collarCore_based
#print axioms Poincare4D.A9G.generalCollarGeometryR2
#print axioms Poincare4D.A9G.anyTreeGeometryR2
#print axioms Poincare4D.A9G.multiPortGeometryR2

end Poincare4D.A9G
