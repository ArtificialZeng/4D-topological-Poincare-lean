import A9ZCollarTorus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false

open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label outerRadius)
open ThreeStageSmoothAtlas (cdisk cdisk_out cdisk_le cReg)
open CassonDesignRealization.ArbitraryTree
open A9X A9Y

/-! ### Spatial separation of sibling ports inside one `FiniteKinkPlumbing` block -/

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
  exact (by decide : (2 : ℕ) ≠ 1)
    (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)

/-! ### Graded clauses (a) and (b) -/

/-- Graded clause (a): distinct ports have disjoint collar cores, including sibling ports on the
same level-1 block of either kink sign. -/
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

/-- Graded clause (b): the inward torus of port `a` is disjoint from the collar core of any other
port `b`. -/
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

end Poincare4D.A9G
