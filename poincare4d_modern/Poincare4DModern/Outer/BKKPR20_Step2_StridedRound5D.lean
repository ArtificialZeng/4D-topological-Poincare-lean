import Poincare4DModern.Outer.BKKPR20_Step2_ControlledStatePasting5D
import Poincare4DModern.Outer.BKKPR20_Step2_StridedZones5D
import Poincare4DModern.Outer.BKKPR20_Step2_BlockIteration5D

/-! A spatially separated locally finite round of actual finite
handle-slide blocks. Cores of *every* inactive index remain identical,
even though the tubes are simultaneously normal-shrunk before the paste. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Function Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

variable {W_hi M M₁ ι κ β : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

set_option maxHeartbeats 1800000 in
theorem exists_step2_separated_round
    (A : State)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K₀ C L D : ℝ) (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m,s)).1 - rad (A.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K₀)
    (hMidCont : Continuous (rad ∘ A.H.hi.botEmb))
    (hCompact : ∀ a b : ℝ, IsCompact ((rad ∘ A.H.hi.botEmb) ⁻¹' Icc a b))
    (hPaths : HasControlledPaths (rad ∘ A.H.hi.botEmb) C)
    (hBeltLF : LocallyFinite (fun i => Set.range (belt i).core))
    (n : β → ℕ) (e : ∀ b, Fin (n b) ↪ κ)
    (hn : ∀ b, 0 < n b) (hS : Pairwise (Disjoint on fun b => Set.range (e b)))
    (ops : ∀ b, List (ElemUnitStep (n b)))
    (bc : β → ℝ)
    (hGrade : ∀ b j, |center (e b j) - bc b| ≤ D)
    (hActive : ∀ b j x, x ∈ Set.range (A.att (e b j)).core →
      |rad (A.H.hi.botEmb x) - bc b| ≤ L)
    (hSep : ∀ b b', b ≠ b' → 2 * (L + C + 2) < |bc b - bc b'|)
    (hTend : Tendsto bc cofinite atTop) :
    ∃ B : State,
      B.H.hi.botEmb = A.H.hi.botEmb ∧
      (∀ m (s : unitInterval), 1/2 ≤ s.1 →
        (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
      (∀ j, (∀ b, j ∉ Set.range (e b)) → B.att j = A.att j) ∧
      (∀ i j, (∀ b, j ∉ Set.range (e b)) → B.alg i j = A.alg i j) ∧
      (∀ b i j, B.alg i (e b j) =
        ∑ k : Fin (n b), A.alg i (e b k) * ((ops b).map ElemUnitStep.toMatrix).prod k j) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧
        (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ K') ∧
        (∀ m (s : unitInterval),
          |rad (B.H.hi.collarHiHomeo.symm (m,s)).1 - rad (B.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K') := by
  classical
  let S : β → Finset κ := fun b => Finset.univ.map (e b)
  have hSeq (b : β) : (S b : Set κ) = Set.range (e b) := by
    ext j
    simp [S]
  have hSn (b : β) : (S b).Nonempty := ⟨e b ⟨0,hn b⟩, by simp [S]⟩
  have hSd : Pairwise (Disjoint on fun b => (S b : Set κ)) := by
    intro b b' hne
    simpa only [hSeq] using hS hne
  let core := fun j => Set.range (A.att j).core
  have hcore_cpt : ∀ j, IsCompact (core j) := by
    intro j
    letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact isCompact_range (A.att j).core.continuous
  have hcore_path : ∀ j, IsPathConnected (core j) := by
    intro j
    letI : PathConnectedSpace SphereS2 := isPathConnected_iff_pathConnectedSpace.mp (by
      change IsPathConnected (Metric.sphere (0 : Euc 3) 1)
      apply isPathConnected_sphere _ _ zero_le_one
      rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 3), finrank_euclideanSpace_fin]
      norm_num)
    exact isPathConnected_range (A.att j).core.continuous
  have hcore_disj : Pairwise (Disjoint on core) :=
    fun _ _ hne => (A.H.disjoint_hiTube hne).mono (A.core_subset_tube _) (A.core_subset_tube _)
  have hcore_lf : LocallyFinite core := A.H.locallyFinite_hiTube.subset A.core_subset_tube
  have hActive' : ∀ b j, j ∈ S b → ∀ x ∈ core j,
      |(rad ∘ A.H.hi.botEmb) x - bc b| ≤ L := by
    intro b j hj x hx
    have hj' : j ∈ Set.range (e b) := by rwa [←hSeq b]
    obtain ⟨k,rfl⟩ := hj'
    exact hActive b k x hx
  obtain ⟨U,K,hUo,hUp,hKc,hUK,hKlf,hKd,hSU,hInactive,hWin⟩ :=
    exists_step2_separated_block_zones (rad ∘ A.H.hi.botEmb) hMidCont hCompact C L hC hL hPaths
      core hcore_cpt (fun j => (A.att j).isSmooth2DTrace_core) hcore_path hcore_disj hcore_lf
      S hSn bc hActive' hSep hTend
  have hCoreEq : ∀ j (θ : SphereS2), (A.att j).core θ =
      A.H.hiTube j (θ,⟨0,mem_closedBall_self (by norm_num)⟩) :=
    step2_annularColumn_core_eq orient belt A.H A.alg A.columnData
  obtain ⟨ρ,hρ0,hρ1,hFit,hAvoid⟩ :=
    exists_simultaneous_block_tube_clearance A.H.hiTube A.H.continuous_hiTube
      (fun b => (S b : Set κ)) U K hUo (fun b => (hKc b).isClosed) hUK hKlf
      (fun b j hj θ => hCoreEq j θ ▸ hSU b j hj (mem_range_self θ))
      (fun b j hj θ ht => Set.disjoint_left.mp (hInactive b j hj) ht ⟨θ,hCoreEq j θ⟩)
  obtain ⟨A',hbot,_,_,hAtt,hAlg,_,hHigh,hTube,hH3',hCol',_⟩ :=
    exists_step2UpperBlockState_shrink A rad hrad center K₀ hK₀ hH3 hCol ρ hρ0 hρ1
  have hFit' : ∀ b j, j ∈ S b → Set.range (A'.H.hiTube j) ⊆ U b := by
    intro b j hj
    rw [hTube j]
    exact hFit b j hj
  have hAvoid' : ∀ b j, j ∉ S b → Disjoint (K b) (Set.range (A'.H.hiTube j)) := by
    intro b j hj
    rw [hTube j]
    exact hAvoid b j hj
  have hfinite (b : β) :
      ∃ B : State, Step2UpperBlockLocal (S b) (U b) (1/2) A' B ∧
      ∀ i j, B.alg i (e b j) =
        ∑ k : Fin (n b), A'.alg i (e b k) * ((ops b).map ElemUnitStep.toMatrix).prod k j := by
    obtain ⟨F,hF⟩ := exists_step2_finite_belt_cover hBeltLF (K b) (U b) (hKc b) (hUK b)
    obtain ⟨B,hlocal,hAlgB⟩ := exists_step2UpperBlock_list A' (e b) (ops b) (hUo b) (hUp b) (hFit' b)
      (fun j hj => (hAvoid' b j hj).mono_left (hUK b)) F hF (by norm_num) (by norm_num)
    refine ⟨B,hlocal,?_⟩
    intro i j
    have he := congrFun (congrFun hAlgB i) j
    simpa only [Matrix.mul_apply, Matrix.of_apply] using he
  choose Bs hLoc hAlgBs using hfinite
  have hMid' : ∀ b x, x ∈ K b → |rad (A'.H.hi.botEmb x) - bc b| ≤ L+C+2 := by
    intro b x hx
    rw [hbot]
    exact hWin b x hx
  have hGrade' : ∀ b j, j ∈ S b → |center j - bc b| ≤ D := by
    intro b j hj
    have hj' : j ∈ Set.range (e b) := by rwa [←hSeq b]
    rcases hj' with ⟨k,rfl⟩
    exact hGrade b k
  let K₁ := 9*K₀+4
  obtain ⟨B,hBotB,_,hHighB,hAttIn,hAttOut,hAlgIn,hAlgOut,hH3B,hColB⟩ :=
    exists_step2Controlled_statePaste A' S hSd U K hUo hKc hUK hKlf hKd hFit' hAvoid'
      Bs hLoc rad center bc K₁ (L+C+2) D (by dsimp [K₁]; linarith) (by linarith) hD
      hH3' hCol' hMid' hGrade'
  refine ⟨B,hBotB.trans hbot,fun m s hs => (hHighB m s hs).trans (hHigh m s hs),?_,?_,?_,
    K₁+4*(L+C+2+D+2*K₁),by dsimp [K₁]; linarith,hH3B,hColB⟩
  · intro j hj
    have hn' : ∀ b, j ∉ S b := fun b => by simpa only [←hSeq b] using hj b
    exact (hAttOut j hn').trans (congrFun hAtt j)
  · intro i j hj
    have hn' : ∀ b, j ∉ S b := fun b => by simpa only [←hSeq b] using hj b
    exact (hAlgOut i j hn').trans (congrFun (congrFun hAlg i) j)
  · intro b i j
    rw [hAlgIn b i (e b j) (by simp [S]), hAlgBs b i j]
    rw [hAlg]

#print axioms exists_step2_separated_round

end Poincare4DModern.Outer
