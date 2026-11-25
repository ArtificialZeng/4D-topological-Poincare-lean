import A9ZInhabitantsR2

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

open Set Metric Topology Filter
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageSmoothAtlas (jTau jPolarC jDisk cdisk cdisk_out cdisk_le patchCoord_norms_le
  realization_symm cell_ne_lower blockInterior localInclusion_interior_iff)
open CassonDesignRealization.ArbitraryTree (nodeBlock disjoint_regions block)
open A9X A9Y

/-! ### Graded clauses (a) `collarCore_disjoint` and (b) `joinedTorus_disjoint_collarCore` -/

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

/-- Graded clause (a): distinct level-1 ports have disjoint `collarCore` images on every tree. -/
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

end Poincare4D.A9G
