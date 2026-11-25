import A9ZInhabitantsR2
import Lean

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

open Set Metric Topology Filter
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageSmoothAtlas (jTau jPolarC jDisk cdisk cdisk_out cdisk_le patchCoord_norms_le
  realization_symm cell_ne_lower blockInterior localInclusion_interior_iff)
open CassonDesignRealization.ArbitraryTree
  (nodeBlock region region_layer_cover disjoint_regions block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (block_not_mem_two_levels)
open ActualLowSpinePi1Proof ActualLowSpinePi1Next
open A9X A9Y

/-! ## Part 1: Inter-port separation (`collarCore_disjoint` and `joinedTorus_disjoint_collarCore`) -/

private theorem same_depth_vertex_eq {Q : LevelTree} {d : ℕ} {v w : Vertex Q d}
    {p : Block (Q.sign d v)} {q : Block (Q.sign d w)}
    (h : nodeBlock Q d v p = nodeBlock Q d w q) : v = w := by
  by_contra hv
  exact disjoint_left.mp (disjoint_regions Q d hv) ⟨block _ p, rfl⟩ ⟨block _ q, h.symm⟩

private def PortPieceProp {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkPlumbing.Space sign) : Prop :=
  (∃ q : GlobalSelfPlumbing.LocalPatch (sign k),
    p = FiniteKinkPlumbing.localInclusion sign k q ∧
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1‖ < portRadius ∧
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2‖ < portRadius) ∨
  (∃ o : FiniteKinkPorts.Outside n,
    p = FiniteKinkPlumbing.outsideInclusion sign o ∧
    |(o.1 : ℂ).re - 4 * (k.val : ℝ)| < 3 / 2)

private theorem portPieceProp_disjoint {n : ℕ} (sign : Fin n → Bool) {k l : Fin n} (hkl : k ≠ l)
    {pa pb : FiniteKinkPlumbing.Space sign}
    (ha : PortPieceProp sign k pa) (hb : PortPieceProp sign l pb) : pa ≠ pb := by
  intro heq
  rcases ha with ⟨qa, rfl, ha1, ha2⟩ | ⟨oa, rfl, hoa⟩
  · rcases hb with ⟨qb, hloc, _, _⟩ | ⟨ob, hout, _⟩
    · have e := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective (heq.trans hloc)
      exact hkl (congrArg Sigma.fst e)
    · exact cell_ne_lower sign k qa ha1 ha2 ob (heq.trans hout)
  · rcases hb with ⟨qb, hloc, hb1, hb2⟩ | ⟨ob, hout, hob⟩
    · exact cell_ne_lower sign l qb hb1 hb2 oa (heq.trans hloc).symm
    · have ho := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (heq.trans hout)
      have hre : (oa.1 : ℂ).re = (ob.1 : ℂ).re := congrArg (fun x : FiniteKinkPorts.Outside n => (x.1 : ℂ).re) ho
      have hsep : (4 : ℝ) ≤ |4 * (k.val : ℝ) - 4 * (l.val : ℝ)| := by
        have hne : k.val ≠ l.val := fun e => hkl (Fin.ext e)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast (show k.val + 1 ≤ l.val by omega)
          exact (by linarith : (4 : ℝ) ≤ -(4 * (k.val : ℝ) - 4 * (l.val : ℝ))).trans (neg_le_abs _)
        · have hg : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (show l.val + 1 ≤ k.val by omega)
          exact (by linarith : (4 : ℝ) ≤ 4 * (k.val : ℝ) - 4 * (l.val : ℝ)).trans (le_abs_self _)
      rw [abs_lt] at hoa hob
      rcases le_total (4 * (k.val : ℝ) - 4 * (l.val : ℝ)) 0 with hle | hge
      · rw [abs_of_nonpos hle] at hsep; linarith
      · rw [abs_of_nonneg hge] at hsep; linarith

private theorem collarCore_strictExterior_read {Q : LevelTree} (S : SmoothStage Q 2)
    (hSeam : SeamRead S) (a : PortIndex Q 1) {z : Plane}
    (hgt : (collarPortParams S hSeam a).r < ‖z‖) :
    let P := collarPortParams S hSeam a
    ∃ p : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      (P.collarCore z).val = blockIn Q 2 1 one_le_two a.1 p ∧
      p ∈ blockInterior (Q.sign 1 a.1) ∧
      PortPieceProp (Q.sign 1 a.1) a.2 p := by
  let P := collarPortParams S hSeam a
  have hzpos : 0 < ‖z‖ := P.r_pos.trans hgt
  let u : unitInterval := ⟨P.r / ‖z‖, div_nonneg P.r_pos.le hzpos.le, (div_le_one hzpos).mpr hgt.le⟩
  let τ : unitInterval := ⟨Int.fract (seamPhaseLift 0 z), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hu0 : 0 < u.val := div_pos P.r_pos hzpos
  have hu1 : u.val < 1 := (div_lt_one hzpos).mpr hgt
  obtain ⟨p, hp_eq, hp_int_iff⟩ := P.collarCylRaw_interior_iff u τ hu0
  refine ⟨p, (P.collarCore_eq_cylRaw_fract 0 hgt.le).trans hp_eq, hp_int_iff.mpr hu1, ?_⟩
  have hcone : ∀ (j : Bool) (hτ : |τ.val - jTau j| < P.η_cone),
      P.conePiece j 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 hτ = blockIn Q 2 1 one_le_two a.1 p →
      PortPieceProp (Q.sign 1 a.1) a.2 p := fun j hτ hc => by
    have hp_c := (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hc).symm
    set qPt := jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam 1 u.val) (jPolarC P.b j (⟨τ.val, -P.dParam 1 u.val⟩, 0)))
    have hmem := P.cone_cReg_mem j zero_le_one le_rfl u.2.1 u.2.2 hτ
    rcases le_or_gt portRadius (dist qPt.1 (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))) with hd | hd
    · right
      refine ⟨_, hp_c.trans (cdisk_out (Q.sign 1 a.1) (a.2, j) ⟨qPt, hmem⟩ hd), ?_⟩
      have hdlt : dist qPt.1 (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) < 1 / 2 := hmem.2.1
      have hre_le : |qPt.1.re - (center ((a.2, j) : Label (Q.kinkCount 1 a.1))).re| ≤
          dist qPt.1 (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) := by
        rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have hcre : (center ((a.2, j) : Label (Q.kinkCount 1 a.1))).re =
          4 * (a.2.val : ℝ) + (if j then -1 else 1) := by
        unfold FiniteKinkPorts.center FiniteKinkPorts.centerReal; simp only [Complex.ofReal_re]
      change |qPt.1.re - 4 * (a.2.val : ℝ)| < 3 / 2
      rw [hcre] at hre_le
      have hlt_re : |qPt.1.re - (4 * (a.2.val : ℝ) + if j then -1 else 1)| < 1 / 2 := hre_le.trans_lt hdlt
      cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hlt_re <;>
        rw [abs_lt] at hlt_re ⊢ <;> constructor <;> linarith
    · left
      obtain ⟨hn1, hn2⟩ := patchCoord_norms_le (Q.sign 1 a.1) (a.2, j) hmem.2.2 hd
      refine ⟨_, hp_c.trans (cdisk_le (Q.sign 1 a.1) (a.2, j) ⟨qPt, hmem⟩ hd.le), ?_, ?_⟩
      · rw [realization_symm]; exact hn1
      · rw [realization_symm]; exact hn2
  unfold CollarPortParams.collarCylRaw at hp_eq
  split_ifs at hp_eq with h1 h2 h3
  · exact hcone false (by simp only [jTau, Bool.false_eq_true, ite_false, sub_zero, abs_of_nonneg τ.2.1]; linarith [P.η_cone_pos]) hp_eq
  · left
    have hτhalf : τ.val ≤ 1 / 2 := by linarith [P.η_cone_pos]
    have hp_l := (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hp_eq).symm
    have hD := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu1
    obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.2
    obtain ⟨_, _, hu1b, hu2b, _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) τ.2.1 hτhalf
    obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u.2.1 u.2.2 τ.2.1 hτhalf
    have he_loc : localArcScaled P.b (P.s1Param 1 u.val τ.val) (P.s2Param 1 u.val τ.val) (P.dParam 1 u.val) τ.val =
        localArcCoreMap P.b P.r P.D₀ (u.val, τ.val) := by
      unfold localArcCoreMap CollarPortParams.s1Param CollarPortParams.s2Param CollarPortParams.sParam
        CollarPortParams.dParam s1Prof s2Prof; simp
    have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
    refine ⟨_, hp_l, ?_, ?_⟩
    · rw [realization_symm]; dsimp only; rw [h1v, he_loc, hn1]
      exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1])
        (s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.1 u.2.2).2).trans hu1b) (by linarith [hD])
    · rw [realization_symm]; dsimp only; rw [h1v, he_loc, hn2]
      exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1])
        (s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.1 u.2.2).2).trans hu2b) (by linarith [hD])
  · exact hcone true (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos, h2, h3]) hp_eq
  · right
    have hp_o := (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hp_eq).symm
    have ho := (P.outsidePoint_coords (1 : unitInterval).2.1 (1 : unitInterval).2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1
    refine ⟨_, hp_o, ?_⟩
    set t := 2 - 2 * τ.val; set s := t * (1 - t)
    have hs0 : 0 ≤ s := mul_nonneg (by dsimp [t]; linarith [τ.2.2]) (by dsimp [t]; linarith [le_of_not_ge h3])
    have hs1 : s ≤ 1 / 4 := by dsimp [s]; nlinarith [sq_nonneg (t - 1 / 2)]
    have hre2 : (BoundaryPeriodicOutside.gamma t 0).re ^ 2 ≤ 1 := by
      rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep
      rw [show 1 - 2 * (3 * t ^ 2 - 2 * t ^ 3) = (1 - 2 * t) * (1 + 2 * s) by dsimp [s]; ring, mul_pow,
        show (1 - 2 * t) ^ 2 = 1 - 4 * s by dsimp [s]; ring]; nlinarith [sq_nonneg s]
    have hb_re : (FiniteKinkGeneratorTubes.blockCenter a.2).re = 4 * (a.2.val : ℝ) := by
      unfold FiniteKinkGeneratorTubes.blockCenter; simp
    rw [ho, Complex.add_re, hb_re, add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith

/-- Graded clause (a): distinct ports have disjoint `collarCore` images on every tree. -/
theorem collarCore_disjoint {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a b : PortIndex Q 1) (hab : a ≠ b) :
    Disjoint (range (collarPortParams S hSeam a).collarCore)
      (range (collarPortParams S hSeam b).collarCore) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
  let Pa := collarPortParams S hSeam a
  let Pb := collarPortParams S hSeam b
  have hval : (Pa.collarCore x).val = (Pb.collarCore y).val := (congrArg Subtype.val hxy).symm
  rcases le_or_gt ‖x‖ Pa.r with hx | hx
  · have hdx : (Pa.collarCore x).val = extendedCoreDiskStage Q a ⟨x, mem_closedBall_zero_iff.mpr hx⟩ :=
      Pa.collarCore_disk ⟨x, mem_closedBall_zero_iff.mpr hx⟩
    rcases le_or_gt ‖y‖ Pb.r with hy | hy
    · have hdy : (Pb.collarCore y).val = extendedCoreDiskStage Q b ⟨y, mem_closedBall_zero_iff.mpr hy⟩ :=
        Pb.collarCore_disk ⟨y, mem_closedBall_zero_iff.mpr hy⟩
      have heq := hdx.symm.trans (hval.trans hdy)
      exact hab ((Q.children 1).symm.injective (same_depth_vertex_eq (congrArg Subtype.val heq)))
    · obtain ⟨pb, hpb_eq, hpb_int, _⟩ := collarCore_strictExterior_read S hSeam b hy
      have heq := hpb_eq.symm.trans (hval.symm.trans hdx)
      have hn := SmoothStageLead.nodeBlock_eq_of_interior Q hpb_int (congrArg Subtype.val heq)
      exact (by decide : (1 : ℕ) ≠ 2)
        (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)
  · obtain ⟨pa, hpa_eq, hpa_int, hpa_prop⟩ := collarCore_strictExterior_read S hSeam a hx
    rcases le_or_gt ‖y‖ Pb.r with hy | hy
    · have hdy : (Pb.collarCore y).val = extendedCoreDiskStage Q b ⟨y, mem_closedBall_zero_iff.mpr hy⟩ :=
        Pb.collarCore_disk ⟨y, mem_closedBall_zero_iff.mpr hy⟩
      have heq := hpa_eq.symm.trans (hval.trans hdy)
      have hn := SmoothStageLead.nodeBlock_eq_of_interior Q hpa_int (congrArg Subtype.val heq)
      exact (by decide : (1 : ℕ) ≠ 2)
        (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)
    · obtain ⟨pb, hpb_eq, _, hpb_prop⟩ := collarCore_strictExterior_read S hSeam b hy
      have heq : blockIn Q 2 1 one_le_two a.1 pa = blockIn Q 2 1 one_le_two b.1 pb :=
        hpa_eq.symm.trans (hval.trans hpb_eq)
      have hv : a.1 = b.1 := same_depth_vertex_eq (congrArg Subtype.val heq)
      rcases a with ⟨va, ka⟩
      rcases b with ⟨vb, lb⟩
      dsimp only at hv hpa_prop hpb_prop heq
      subst vb
      have hkl : ka ≠ lb := fun e => hab (congrArg _ e)
      exact portPieceProp_disjoint (Q.sign 1 va) hkl hpa_prop hpb_prop
        (SmoothStageLead.blockIn_injective Q 2 1 one_le_two va heq)

/-- Graded clause (b): every inward torus misses every other port's `collarCore`. -/
theorem joinedTorus_disjoint_collarCore {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a b : PortIndex Q 1) (hab : a ≠ b) :
    Disjoint (range (joinedTorus a)) (range (collarPortParams S hSeam b).collarCore) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨z, hz_eq⟩
  let Pb := collarPortParams S hSeam b
  have hval : (joinedTorus a p).val = (Pb.collarCore z).val := (congrArg Subtype.val hz_eq).symm
  obtain ⟨v, hv, hv1, hv2⟩ := inwardTorus_raw_read a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds p
  let q_tor := (KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2) (by norm_num : normalRadius ≤ portRadius)).symm v
  let p_tor := FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 q_tor
  have htor_eq : (joinedTorus a p).val = blockIn Q 2 1 one_le_two a.1 p_tor := hv
  have htor_int : p_tor ∈ blockInterior (Q.sign 1 a.1) := by
    rw [localInclusion_interior_iff, realization_symm, hv1]
    left; norm_num [Row34R3.witnessedRadius, normalRadius]
  have htor_lt1 : ‖(KinkyPlumbing.closedRealization (Q.sign 1 a.1 a.2) (by norm_num : normalRadius ≤ portRadius) q_tor).1‖ < portRadius := by
    rw [realization_symm, hv1]; norm_num [Row34R3.witnessedRadius, normalRadius, portRadius]
  have htor_lt2 : ‖(KinkyPlumbing.closedRealization (Q.sign 1 a.1 a.2) (by norm_num : normalRadius ≤ portRadius) q_tor).2‖ < portRadius := by
    rw [realization_symm, hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]
  rcases le_or_gt ‖z‖ Pb.r with hz | hz
  · have hdz : (Pb.collarCore z).val = extendedCoreDiskStage Q b ⟨z, mem_closedBall_zero_iff.mpr hz⟩ :=
      Pb.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    have heq := htor_eq.symm.trans (hval.trans hdz)
    have hn := SmoothStageLead.nodeBlock_eq_of_interior Q htor_int (congrArg Subtype.val heq)
    exact (by decide : (1 : ℕ) ≠ 2)
      (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)
  · obtain ⟨pb, hpb_eq, _, hpb_prop⟩ := collarCore_strictExterior_read S hSeam b hz
    have heq : blockIn Q 2 1 one_le_two a.1 p_tor = blockIn Q 2 1 one_le_two b.1 pb :=
      htor_eq.symm.trans (hval.trans hpb_eq)
    have hv_eq : a.1 = b.1 := same_depth_vertex_eq (congrArg Subtype.val heq)
    rcases a with ⟨va, ka⟩
    rcases b with ⟨vb, lb⟩
    dsimp only at hv_eq hpb_prop heq p_tor q_tor htor_lt1 htor_lt2
    subst vb
    have hkl : ka ≠ lb := fun e => hab (congrArg _ e)
    exact portPieceProp_disjoint (Q.sign 1 va) hkl (Or.inl ⟨q_tor, rfl, htor_lt1, htor_lt2⟩) hpb_prop
      (SmoothStageLead.blockIn_injective Q 2 1 one_le_two va heq)

/-! ## Part 2: General `NormalCrossings` (`collarCore_normalCrossings_general`) -/

private theorem collarCore_eq_joinedCore_on_disk {Q : LevelTree} {S : SmoothStage Q 2}
    {a : PortIndex Q 1} (P : CollarPortParams S a) {z : Plane} (hz : ‖z‖ ≤ P.r) :
    P.collarCore z = joinedCore a z :=
  Subtype.ext ((P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩).trans
    (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz⟩).symm)

/-- Graded clause (c): `NormalCrossings` for `collarCoreImmersion` with arbitrary `childCount Q 1 a`. -/
def collarCore_normalCrossings_general {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) :
    NormalCrossings ((collarPortParams S hSeam a).collarCoreImmersion C hC hcover) :=
  let P := collarPortParams S hSeam a
  have hlt : ∀ (i : Fin (childCount Q 1 a)) (j : Bool), ‖center (i, j)‖ < P.r := fun i j => by
    have h1 := FiniteKinkPorts.norm_center_le (i, j)
    unfold CollarPortParams.r outerRadius; linarith
  { count := childCount Q 1 a
    first := fun i => center (i, false)
    second := fun i => center (i, true)
    distinct := fun i => child_centres_distinct i
    transverse := fun i => by
      have hmeet : P.collarCore (center (i, false)) = P.collarCore (center (i, true)) := by
        rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le,
            collarCore_eq_joinedCore_on_disk P (hlt i true).le]
        exact joinedCore_child_centres_meet a i
      refine ⟨mem_univ _, mem_univ _, hmeet, ?_⟩
      unfold intersectionDerivative
      have hsheet : ∀ j : Bool,
          sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
            (standardCharts Plane) P.collarCore (center (i, j)) (P.collarCore (center (i, false))) =ᶠ[𝓝 (center (i, j))]
          fun w : Plane => C.chart (joinedCore a (center (i, false))).val.val (joinedCore a w).val.val := fun j => by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hlt i j)] with w hw
        change C.chart (P.collarCore (center (i, false))).val.val (P.collarCore w).val.val = _
        rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le, collarCore_eq_joinedCore_on_disk P hw.le]
      change LinearMap.det ((fderiv ℝ
        (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (center (i, false)) (P.collarCore (center (i, false)))) (center (i, false))).coprod
        (fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (center (i, true)) (P.collarCore (center (i, false)))) (center (i, true)))).toLinearMap ≠ 0
      rw [(hsheet false).fderiv_eq, (hsheet true).fderiv_eq]
      exact joinedCore_child_crossing_det S C hC hcover a i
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
        rcases childDisk_coincidence_classification (Q.sign 2 v) X Y (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨j, hj⟩
        · exact (hne (congrArg Subtype.val he)).elim
        · exact ⟨j, hj.imp (fun ⟨hx', hy'⟩ => ⟨hx'.symm, hy'.symm⟩) (fun ⟨hx', hy'⟩ => ⟨hy'.symm, hx'.symm⟩)⟩
      · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le,
              collarCore_eq_joinedCore_on_disk P (hlt i true).le]
          exact joinedCore_child_centres_meet a i
        · rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le,
              collarCore_eq_joinedCore_on_disk P (hlt i true).le]
          exact (joinedCore_child_centres_meet a i).symm
    simple := fun i j hij => by
      by_contra hne
      have hsep_ij : center (i, false) ≠ center (j, false) := fun he => by
        have h := FiniteKinkPorts.center_separation (i, false) (j, false) (fun e => hne (Prod.mk.inj e).1)
        rw [he, dist_self] at h; linarith
      let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨center (i, false), mem_closedBall_zero_iff.mpr (hlt i false).le⟩
      let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨center (j, false), mem_closedBall_zero_iff.mpr (hlt j false).le⟩
      let v := (Q.children 1).symm a
      have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
        (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hij).trans (P.collarCore_disk Y))
      rcases childDisk_coincidence_classification (Q.sign 2 v) X Y (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨k, ⟨_, hy⟩ | ⟨hx, _⟩⟩
      · exact hsep_ij (congrArg Subtype.val he)
      · have hre := congrArg Complex.re hy
        simp only [X, Y, FiniteKinkPorts.center, FiniteKinkPorts.centerReal,
          Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_re] at hre
        have hz : 4 * (j.val : ℤ) + 1 = 4 * (k.val : ℤ) - 1 := by
          exact_mod_cast (by linarith : (4 * (j.val : ℝ) + 1 : ℝ) = 4 * (k.val : ℝ) - 1)
        omega
      · have hre := congrArg Complex.re hx
        simp only [X, Y, FiniteKinkPorts.center, FiniteKinkPorts.centerReal,
          Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_re] at hre
        have hz : 4 * (i.val : ℤ) + 1 = 4 * (k.val : ℤ) - 1 := by
          exact_mod_cast (by linarith : (4 * (i.val : ℝ) + 1 : ℝ) = 4 * (k.val : ℝ) - 1)
        omega }

/-! ## Part 3: Unconditional `PathConnectedSpace (Complement Q)` and `collarCore_based` -/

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
    Joined (⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v p,
      childBlock_mem_prefix Q v p, childBlock_not_rootCore Q v p⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 1 v)) := block_pathConnected _
  let f1 : FiniteKinkPlumbing.Space (Q.sign 1 v) → RootComplement Q := fun q =>
    ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q,
      childBlock_mem_prefix Q v q, childBlock_not_rootCore Q v q⟩
  have hf1 : Continuous f1 :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 1 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v) a
  let rpt0 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 v).1)
    (fun _ => Q.kinkCount 1 v) (Q.children 0 v).2 a
  have hseam0 : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 0 (Q.children 0 v).1 rpt0 =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q₀ :=
    Quotient.sound (s := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 v a))
  obtain ⟨rpt, hrpt⟩ := vertex0_transport Q (Q.children 0 v).1 rpt0
  have hseam : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q₀ = rootBlock Q rpt :=
    hseam0.symm.trans hrpt
  have hcore : rpt ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := by
    apply mem_coreCompl_of Q; rw [← hseam]; exact childBlock_not_rootCore Q v q₀
  have h1 : Joined (f1 p) (f1 q₀) := (PathConnectedSpace.joined p q₀).map hf1
  have h2 : f1 q₀ = rootBase Q ⟨rpt, hcore⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_root_base Q b₀ ⟨rpt, hcore⟩)

private theorem joined_depth2_base (Q : LevelTree)
    (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 2) (p : FiniteKinkPlumbing.Space (Q.sign 2 v))
    (hm : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∈
      ThreeStageMeridian.threeStagePrefix Q ∧
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q) :
    Joined (⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ : RootComplement Q)
      (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 2 v)) := block_pathConnected _
  have hmem2 : ∀ q : FiniteKinkPlumbing.Space (Q.sign 2 v),
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q ∉ RootCore Q := fun q => by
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
    ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q, (hmem2 q).1, (hmem2 q).2⟩
  have hf2 : Continuous f2 :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 2 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 v) a
  let rpt1 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 v).1)
    (fun _ => Q.kinkCount 2 v) (Q.children 1 v).2 a
  have hseam : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q₀ =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1 :=
    (Quotient.sound (s := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 v a))).symm
  have h1 : Joined (f2 p) (f2 q₀) := (PathConnectedSpace.joined p q₀).map hf2
  have h2 : f2 q₀ = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1,
      childBlock_mem_prefix Q _ _, childBlock_not_rootCore Q _ _⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_depth1_base Q b₀ (Q.children 1 v).1 rpt1)

private theorem rootComplement_pathConnected_general (Q : LevelTree) :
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
    · have hz : z = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v p,
          childBlock_mem_prefix Q v p, childBlock_not_rootCore Q v p⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth1_base Q ⟨b₀, hb₀⟩ v p
    · have hm : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∈
          ThreeStageMeridian.threeStagePrefix Q ∧
          CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q :=
        hp.symm ▸ z.property
      have hz : z = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ :=
        Subtype.ext hp.symm
      exact hz ▸ joined_depth2_base Q ⟨b₀, hb₀⟩ v p hm
    · omega
  exact (to_base x).trans (to_base y).symm

/-- `Complement Q` is path-connected for every `Q : LevelTree` (no `LowNonterminal` needed). -/
theorem complement_pathConnected_general (Q : LevelTree) :
    PathConnectedSpace (Complement Q) := by
  have : PathConnectedSpace (RootComplement Q) := rootComplement_pathConnected_general Q
  have hne : Nonempty (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    obtain ⟨b₀, hb₀⟩ := (coreCompl_isPathConnected (rsign Q)).nonempty
    let z₀ : CollarFree Q := ⟨pushX1 Q (rootBase Q ⟨b₀, hb₀⟩), pushFun_one_not_collar Q _⟩
    by_cases hz : z₀ ∈ collarFreeSpine Q
    · obtain ⟨F, k₀, _⟩ := collarFree_flatPiece Q z₀ hz
      obtain ⟨p, -, hp, -⟩ := F.whisker k₀ univ isOpen_univ (mem_univ _)
      exact ⟨⟨p.val.val, p.val.2.1, hp⟩⟩
    · exact ⟨⟨z₀.val.val, z₀.val.2.1, hz⟩⟩
  have : PathConnectedSpace (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    refine ⟨hne, fun x y => ?_⟩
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
    obtain ⟨δ'', hδ'', _⟩ := path_pushoff_of_flat (isClosed_collarFreeSpine Q)
      (fun z hz => collarFree_flatPiece Q z hz)
      (pushY1 Q x).2.2 (pushY1 Q y).2.2 δ'
    let mid : Path (pushY1 Q x) (pushY1 Q y) :=
      { toFun := fun t => ⟨(δ'' t).val.val, (δ'' t).val.2.1, hδ'' t⟩
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).comp δ''.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : CollarFree Q => z.val.val) δ''.source)
        target' := Subtype.ext (congrArg (fun z : CollarFree Q => z.val.val) δ''.target) }
    exact ⟨((pushTrack Q x).trans mid).trans (pushTrack Q y).symm⟩
  have hpc : PathConnectedSpace (SpineComplement (carriedSpines Q 2) 1) :=
    (complementHomeomorph Q (ThreeStageMeridian.lowSpine Q) 1 (spine_pushforward Q)).pathConnectedSpace
  change PathConnectedSpace (SpineComplement (SpinesR3Assembly.finiteSpines Q 2) 1)
  rw [← r2_spines_eq Q 2]
  exact hpc

/-- Graded clause (d): `BasedSurface` for every port's `collarCore` relative to `a₀`'s core center. -/
def collarCore_based {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ a : PortIndex Q 1) :
    BasedSurface (collarPortParams S hSeam a).collarCore
      ((collarPortParams S hSeam a₀).collarCore 0) :=
  haveI : PathConnectedSpace (Complement Q) := complement_pathConnected_general Q
  ⟨0, PathConnectedSpace.somePath _ _, fun z => Path.segment (0 : ℂ) z⟩

/-! ## Part 4: T1 (`generalCollarGeometryR2`) and T2 (`multiPortGeometryR2` + universal supplier) -/

/-- **T1 gate root**: `Row3GeometryR32 Q S joinSupportR2` on any tree `Q` without uniqueness hypotheses. -/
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
  crossings a := collarCore_normalCrossings_general S hSeam C hC hcover a
  core_based a := collarCore_based S hSeam a₀ a
  torus_radius := Row34R3.witnessedRadius
  torus_radius_mem := Row34R3.witnessedRadius_mem
  torus := joinedTorus
  torus_eq _ _ := rfl
  torus_immersion := joinedTorusImmersion S C hC hcover
  torus_regular _ := rfl
  single a := (collarPortParams S hSeam a).collarCore_transverseSingle C hC hcover
  other_core a b hab := joinedTorus_disjoint_collarCore S hSeam a b hab

/-- Canonical stage supplier for every tree `Q`. -/
def suppliedStageR2 (Q : LevelTree) : SmoothStage Q 2 :=
  (smoothStageWithSeamRead Q 2).choose

theorem suppliedStageR2_seamRead (Q : LevelTree) : SeamRead (suppliedStageR2 Q) :=
  (smoothStageWithSeamRead Q 2).choose_spec

def suppliedAtlasR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    OrientedCharts A9Y.FourSpace (Handle Q) :=
  orientedStageInteriorAtlas (suppliedStageR2 Q)
    (stageInteriorReference_actual (suppliedStageR2 Q) a₀)

theorem suppliedAtlasR2_compatible (Q : LevelTree) (a₀ : PortIndex Q 1) :
    RootChartsCompatible (suppliedStageR2 Q) (suppliedAtlasR2 Q a₀) :=
  orientedStageInteriorAtlas_compatible _ _

theorem suppliedAtlasR2_cover (Q : LevelTree) (a₀ : PortIndex Q 1)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    x.val ∈ (suppliedAtlasR2 Q a₀).regular :=
  orientedStageInteriorAtlas_cover _ _ x hx

/-- Universal inhabitant of `Row3GeometryR32` for EVERY tree `Q` possessing a level-1 port `a₀`. -/
def everyPortTreeGeometryR2 (Q : LevelTree) (a₀ : PortIndex Q 1) :
    Row3GeometryR32 Q (suppliedStageR2 Q) joinSupportR2 :=
  generalCollarGeometryR2 (suppliedStageR2 Q) (suppliedStageR2_seamRead Q) a₀
    (suppliedAtlasR2 Q a₀) (suppliedAtlasR2_compatible Q a₀) (suppliedAtlasR2_cover Q a₀)

/-! ### Explicit multi-port tree `multiPortTree` (no pattern-matching recursion) -/

private def mpWidth : ℕ → ℕ :=
  fun d => Nat.rec 1 (fun d' _ => Nat.rec 1 (fun d'' _ => Nat.rec 2 (fun _ _ => 3) d'') d') d

private def mpKinkCount : (d : ℕ) → Fin (mpWidth d) → ℕ :=
  Nat.rec (motive := fun d => Fin (mpWidth d) → ℕ)
    (fun _ => 1)
    (fun d' _ => Nat.rec (motive := fun d' => Fin (mpWidth (d' + 1)) → ℕ)
      (fun _ => 2)
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (mpWidth (d'' + 2)) → ℕ)
        (fun v => if v.val = 0 then 2 else 1)
        (fun _ _ _ => 1) d'') d')

private def mpSign : (d : ℕ) → (v : Fin (mpWidth d)) → Fin (mpKinkCount d v) → Bool :=
  Nat.rec (motive := fun d => (v : Fin (mpWidth d)) → Fin (mpKinkCount d v) → Bool)
    (fun _ _ => false)
    (fun d' _ => Nat.rec (motive := fun d' => (v : Fin (mpWidth (d' + 1))) → Fin (mpKinkCount (d' + 1) v) → Bool)
      (fun _ i => decide (i.val = 1))
      (fun d'' _ => Nat.rec (motive := fun d'' => (v : Fin (mpWidth (d'' + 2))) → Fin (mpKinkCount (d'' + 2) v) → Bool)
        (fun _ i => decide (i.val = 1))
        (fun _ _ _ _ => false) d'') d')

private def mpChildren0 : Fin 1 ≃ Σ _ : Fin 1, Fin 1 where
  toFun _ := ⟨0, 0⟩
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv p := Sigma.ext (Subsingleton.elim _ p.1) (heq_of_eq (Subsingleton.elim _ p.2))

private def mpChildren1 : Fin 2 ≃ Σ _ : Fin 1, Fin 2 where
  toFun i := ⟨0, i⟩
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Sigma.ext (Subsingleton.elim _ p.1) HEq.rfl

private def mpChildren2 : Fin 3 ≃ Σ v : Fin 2, Fin (if v.val = 0 then 2 else 1) where
  toFun i :=
    if h0 : i.val = 0 then ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    else if h1 : i.val = 1 then ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    else ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  invFun p :=
    if hv : p.1.val = 0 then
      if hp : p.2.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    else ⟨2, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, j⟩
    fin_cases v <;> fin_cases j <;> rfl

private def mpChildrenSucc (n : ℕ) : Fin n ≃ Σ _ : Fin n, Fin 1 where
  toFun v := ⟨v, 0⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ p.2))

private def mpChildren : (d : ℕ) → Fin (mpWidth (d + 1)) ≃ Σ v : Fin (mpWidth d), Fin (mpKinkCount d v) :=
  Nat.rec (motive := fun d => Fin (mpWidth (d + 1)) ≃ Σ v : Fin (mpWidth d), Fin (mpKinkCount d v))
    mpChildren0
    (fun d' _ => Nat.rec (motive := fun d' => Fin (mpWidth (d' + 2)) ≃ Σ v : Fin (mpWidth (d' + 1)), Fin (mpKinkCount (d' + 1) v))
      mpChildren1
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (mpWidth (d'' + 3)) ≃ Σ v : Fin (mpWidth (d'' + 2)), Fin (mpKinkCount (d'' + 2) v))
        mpChildren2
        (fun _ _ => mpChildrenSucc 3) d'') d')

/-- Named tree with two sibling level-1 ports of opposite kink signs (and child counts 2 and 1). -/
def multiPortTree : LevelTree where
  width := mpWidth
  width_zero := rfl
  kinkCount := mpKinkCount
  sign := mpSign
  children := mpChildren

def multiPortPos : PortIndex multiPortTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def multiPortNeg : PortIndex multiPortTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

theorem multiPortPos_ne_multiPortNeg : multiPortPos ≠ multiPortNeg := by decide

theorem multiPort_same_parent : multiPortPos.1 = multiPortNeg.1 := rfl

theorem multiPort_opposite_signs :
    multiPortTree.sign 1 multiPortPos.1 multiPortPos.2 = false ∧
    multiPortTree.sign 1 multiPortNeg.1 multiPortNeg.2 = true := ⟨rfl, rfl⟩

theorem multiPort_childCounts :
    childCount multiPortTree 1 multiPortPos = 2 ∧
    childCount multiPortTree 1 multiPortNeg = 1 := ⟨rfl, rfl⟩

theorem multiPortTree_low : LowNonterminal multiPortTree 2 := by
  intro d hd v
  interval_cases d
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_succ 1
  · fin_cases v <;> decide

abbrev multiPortStageR2 : SmoothStage multiPortTree 2 := suppliedStageR2 multiPortTree

/-- **T2 gate root (CLOSED TERM)**: inhabitant of `Row3GeometryR32` on `multiPortTree`, which has
two distinct sibling ports `multiPortPos ≠ multiPortNeg` of opposite kink signs (`false` and `true`)
and child kink counts `2` and `1`. -/
def multiPortGeometryR2 :
    Row3GeometryR32 multiPortTree multiPortStageR2 joinSupportR2 :=
  everyPortTreeGeometryR2 multiPortTree multiPortPos

/-! ### Degenerate truth test: a tree with a 0-kink child port AND a 2-kink child port -/

private def ztWidth : ℕ → ℕ :=
  fun d => Nat.rec 1 (fun d' _ => Nat.rec 1 (fun _ _ => 2) d') d

private def ztKinkCount : (d : ℕ) → Fin (ztWidth d) → ℕ :=
  Nat.rec (motive := fun d => Fin (ztWidth d) → ℕ)
    (fun _ => 1)
    (fun d' _ => Nat.rec (motive := fun d' => Fin (ztWidth (d' + 1)) → ℕ)
      (fun _ => 2)
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (ztWidth (d'' + 2)) → ℕ)
        (fun v => if v.val = 0 then 2 else 0)
        (fun _ _ _ => 1) d'') d')

private def ztSign : (d : ℕ) → (v : Fin (ztWidth d)) → Fin (ztKinkCount d v) → Bool :=
  Nat.rec (motive := fun d => (v : Fin (ztWidth d)) → Fin (ztKinkCount d v) → Bool)
    (fun _ _ => false)
    (fun d' _ => Nat.rec (motive := fun d' => (v : Fin (ztWidth (d' + 1))) → Fin (ztKinkCount (d' + 1) v) → Bool)
      (fun _ i => decide (i.val = 1))
      (fun _ _ _ _ => false) d')

private def ztChildren2 : Fin 2 ≃ Σ v : Fin 2, Fin (if v.val = 0 then 2 else 0) where
  toFun i := ⟨⟨0, by decide⟩, ⟨i.val, by simpa using i.isLt⟩⟩
  invFun p :=
    if hv : p.1.val = 0 then ⟨p.2.val, by have h := p.2.isLt; simp [hv] at h; omega⟩
    else ⟨0, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨v, j⟩
    fin_cases v
    · fin_cases j <;> rfl
    · exact Fin.elim0 j

private def ztChildren : (d : ℕ) → Fin (ztWidth (d + 1)) ≃ Σ v : Fin (ztWidth d), Fin (ztKinkCount d v) :=
  Nat.rec (motive := fun d => Fin (ztWidth (d + 1)) ≃ Σ v : Fin (ztWidth d), Fin (ztKinkCount d v))
    mpChildren0
    (fun d' _ => Nat.rec (motive := fun d' => Fin (ztWidth (d' + 2)) ≃ Σ v : Fin (ztWidth (d' + 1)), Fin (ztKinkCount (d' + 1) v))
      mpChildren1
      (fun d'' _ => Nat.rec (motive := fun d'' => Fin (ztWidth (d'' + 3)) ≃ Σ v : Fin (ztWidth (d'' + 2)), Fin (ztKinkCount (d'' + 2) v))
        ztChildren2
        (fun _ _ => mpChildrenSucc 2) d'') d')

def zeroTwoChildTree : LevelTree where
  width := ztWidth
  width_zero := rfl
  kinkCount := ztKinkCount
  sign := ztSign
  children := ztChildren

def zeroTwoPos : PortIndex zeroTwoChildTree 1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def zeroTwoNeg : PortIndex zeroTwoChildTree 1 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

theorem zeroTwo_counts :
    childCount zeroTwoChildTree 1 zeroTwoPos = 2 ∧
    childCount zeroTwoChildTree 1 zeroTwoNeg = 0 ∧
    ¬ LowNonterminal zeroTwoChildTree 2 := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have h0 := h 2 le_rfl ⟨1, by decide⟩
  exact Nat.lt_irrefl 0 h0

def zeroTwoGeometryR2 :
    Row3GeometryR32 zeroTwoChildTree (suppliedStageR2 zeroTwoChildTree) joinSupportR2 :=
  everyPortTreeGeometryR2 zeroTwoChildTree zeroTwoPos

end Poincare4D.A9G

#print axioms Poincare4D.A9G.generalCollarGeometryR2
#print axioms Poincare4D.A9G.multiPortGeometryR2
#print axioms Poincare4D.A9G.collarCore_disjoint
#print axioms Poincare4D.A9G.joinedTorus_disjoint_collarCore
#print axioms Poincare4D.A9G.collarCore_normalCrossings_general
#print axioms Poincare4D.A9G.collarCore_based

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  -- 1. Check exact syntactic type derivation of `generalCollarGeometryR2` from `unaryCollarGeometryR2`
  let uCi := (env.find? ``Poincare4D.A9Y.unaryCollarGeometryR2).get!
  let gCi := (env.find? ``Poincare4D.A9G.generalCollarGeometryR2).get!
  match uCi.type with
  | .forallE n0 t0 (.forallE n1 t1 (.forallE n2 t2 (.forallE n3 t3
      (.forallE _ _ (.forallE _ _ (.forallE _ _ rest _ ) _ ) _ ) bi3) bi2) bi1) bi0 =>
    if rest.hasLooseBVar 0 || rest.hasLooseBVar 1 || rest.hasLooseBVar 2 then
      throwError "Unexpected dependency on hport/k₀/hk!"
    let expected := Expr.forallE n0 t0 (.forallE n1 t1 (.forallE n2 t2 (.forallE n3 t3
      (rest.lowerLooseBVars 3 3) bi3) bi2) bi1) bi0
    unless expected == gCi.type do
      throwError "SYNTACTIC MISMATCH!\nExpected:\n{expected}\nActual:\n{gCi.type}"
    liftIO <| IO.println "TYPE_CHECK_EXACT_MATCH: generalCollarGeometryR2 == stripped(unaryCollarGeometryR2)"
  | _ => throwError "Unexpected binder shape of unaryCollarGeometryR2"
  -- 2. Walk all constants in current module
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut cnt : Nat := 0
  for (n, ci) in env.constants.map₂.toList do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "Forbidden axiom in {n}: {axs}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome || ci.isAxiom then
      throwError "Unsafe/partial/implementedBy/axiom in local constant: {n}"
    if n.toString.endsWith "_unsafe_rec" then
      throwError "Forbidden _unsafe_rec constant: {n}"
    cnt := cnt + 1
  liftIO <| IO.println s!"LOCAL_CONSTANTS_AUDITED: {cnt} (0 unsafe, 0 _unsafe_rec, std3 axioms only)"
