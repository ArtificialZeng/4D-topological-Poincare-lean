import Poincare4DModern.Outer.BKKPR20_Step2_BlockStateTransfer5D
import Poincare4DModern.Outer.BKKPR20_Step2_BlockControlTransfer5D
import Poincare4DModern.Outer.BKKPR20_Step2_GenericHalfControl5D
import Poincare4DModern.Outer.BKKPR20_Step2_MiddleRadius5D

/-! Simultaneous normal shrinking and disjoint block pasting on the
*same* upper-half state, including the actual transverse annular data.
The selected attaching spheres (not merely their matrix entries) are
preserved on every block outside this round. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Function Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

variable {W_hi M M₁ ι κ β : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

set_option maxHeartbeats 2200000 in
theorem exists_step2Controlled_statePaste
    (A : State) (S : β → Finset κ)
    (hS : Pairwise (Disjoint on fun b => (S b : Set κ)))
    (U K : β → Set M) (hU : ∀ b, IsOpen (U b))
    (hKc : ∀ b, IsCompact (K b)) (hUK : ∀ b, U b ⊆ K b)
    (hKlf : LocallyFinite K) (hKdisj : Pairwise (Disjoint on K))
    (hT : ∀ b j, j ∈ S b → Set.range (A.H.hiTube j) ⊆ U b)
    (hInactive : ∀ b j, j ∉ S b → Disjoint (K b) (Set.range (A.H.hiTube j)))
    (B : β → State) (hLocal : ∀ b, Step2UpperBlockLocal (S b) (U b) (1 / 2) A (B b))
    (rad : W_hi → ℝ) (center : κ → ℝ) (bc : β → ℝ)
    (K₀ W D : ℝ) (hK₀ : 0 ≤ K₀) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m,s)).1 - rad (A.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K₀)
    (hMid : ∀ b x, x ∈ K b → |rad (A.H.hi.botEmb x) - bc b| ≤ W)
    (hGrade : ∀ b j, j ∈ S b → |center j - bc b| ≤ D) :
    ∃ C : State,
      C.H.hi.botEmb = A.H.hi.botEmb ∧ C.H.hi_r₀ = A.H.hi_r₀ ∧
      (∀ (m : M₁) (s : unitInterval), 1/2 ≤ s.1 →
        (C.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
      (∀ b j, j ∈ S b → C.att j = (B b).att j) ∧
      (∀ j, (∀ b, j ∉ S b) → C.att j = A.att j) ∧
      (∀ b i j, j ∈ S b → C.alg i j = (B b).alg i j) ∧
      (∀ i j, (∀ b, j ∉ S b) → C.alg i j = A.alg i j) ∧
      (∀ j (q : ModelH3),
        |rad ((C.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀ + 4*(W+D+2*K₀)) ∧
      (∀ (m : M₁) (s : unitInterval),
        |rad (C.H.hi.collarHiHomeo.symm (m,s)).1 - rad (C.H.hi.collarHiHomeo.symm (m,0)).1|
          ≤ K₀ + 4*(W+D+2*K₀)) := by
  classical
  let S' := fun b => (S b : Set κ)
  obtain ⟨Ktop,Vtop,hKt_eq,hVt_eq,hKtc,hVto,hVt_sub,hKt_lf,hKt_disj,hWlf,hH3_top,hFlow,hOut⟩ :=
    exists_step2_compatible_topZones A.H S' K U (fun b => (S b).finite_toSet) hS hKc hU hUK
      hKlf hKdisj hT hInactive
  let Hs := fun b => (B b).H
  have hbot : ∀ b, (Hs b).hi.botEmb = A.H.hi.botEmb := fun b => (hLocal b).bot
  have hr0 : ∀ b, (Hs b).hi_r₀ = A.H.hi_r₀ := fun b => (hLocal b).r0
  have hinact := fun b j hj => (hLocal b).inactive j hj
  have hBelt := fun b j hj => (hLocal b).belt_inactive j hj
  have hTin : ∀ b j, j ∈ S' b → Set.range (A.H.hiTube j) ⊆ U b ∧ Set.range ((Hs b).hiTube j) ⊆ U b :=
    fun b j hj => ⟨hT b j hj,(hLocal b).active j hj⟩
  have hout := fun b m hm => (hLocal b).outside m (hOut b m hm).1 (hOut b m hm).2
  have hKcl := fun b => (hKc b).isClosed
  have hKtcl := fun b => (hKtc b).isClosed
  let H := pasteDisjointBlocksUpperHalf_5d A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
    Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
  have hTubeIn : ∀ b j, j ∈ S b → H.hiTube j = (B b).H.hiTube j :=
    fun b j hj => pasteDisjointBlocksUpperHalf_5d_hiTube_mem A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow b hj
  have hTubeOut : ∀ j, (∀ b, j ∉ S b) → H.hiTube j = A.H.hiTube j :=
    fun j hj => pasteDisjointBlocksUpperHalf_5d_hiTube_not_mem A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow hj
  let owner (j : κ) : State := if hex : ∃ b, j ∈ S b then B hex.choose else A
  have hownerIn (b : β) (j : κ) (hj : j ∈ S b) : owner j = B b := by
    let hex : ∃ b, j ∈ S b := ⟨b,hj⟩
    have heq : hex.choose = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) hex.choose_spec hj
    simp only [owner, dite_eq_left hex, heq]
  have hownerOut (j : κ) (hj : ∀ b, j ∉ S b) : owner j = A := by
    simp only [owner, dite_eq_right (show ¬ ∃ b, j ∈ S b from fun ⟨b,hb⟩ => hj b hb)]
  have hTubeOwner (j : κ) : H.hiTube j = (owner j).H.hiTube j := by
    by_cases hex : ∃ b, j ∈ S b
    · obtain ⟨b,hb⟩ := hex
      rw [hownerIn b j hb]
      exact hTubeIn b j hb
    · have h := fun b (hb : j ∈ S b) => hex ⟨b,hb⟩
      rw [hownerOut j h]
      exact hTubeOut j h
  let C : State :=
    { H := H
      att := fun j => (owner j).att j
      scale := fun j => (owner j).scale j
      scale_pos := fun j => (owner j).scale_pos j
      scale_le := fun j => (owner j).scale_le j
      tube_eq := fun j θ v => by rw [hTubeOwner j]; exact (owner j).tube_eq j θ v
      inj := fun j => (owner j).inj j
      regular := fun j => (owner j).regular j
      finite := fun i j => (owner j).finite i j
      transverse := fun i j => (owner j).transverse i j }
  have hHigh : ∀ m (s : unitInterval), 1/2 ≤ s.1 →
      (H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1 := by
    intro m s hs
    exact pasteDisjointBlocksUpperHalf_5d_collarHi_high A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
      (fun b m => (hLocal b).high m s hs) m
  have hH3win : ∀ b j, j ∈ S' b → ∀ q : ModelH3,
      |rad ((A.H.hi.h3Chart j).symm q).1 - bc b| ≤ W + D + K₀ := by
    intro b j hj q
    have h₁ := hH3 j q
    have h₂ := hGrade b j hj
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hmidWin : ∀ b x, x ∈ K b → |rad (A.H.hi.botEmb x) - bc b| ≤ W + D + K₀ :=
    fun b x hx => (hMid b x hx).trans (by linarith)
  have hWin : ∀ b w, w ∈ blockZoneCl A.H S' Ktop b → |rad w - bc b| ≤ W+D+2*K₀ := by
    rw [hKt_eq]
    intro b w hw
    have h := step2_blockZoneCl_radius_bound_of_mid_and_H3 A.H S' K rad bc hK₀ hmidWin hH3win hCol b w hw
    linarith
  obtain ⟨hShift3,hShiftC⟩ :=
    pasteDisjointBlocksUpperHalf_5d_radius_displacement A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
      rad bc (show 0 ≤ W+D+2*K₀ by linarith) hWin
  refine ⟨C,rfl,rfl,hHigh,?_,?_,?_,?_,?_,?_⟩
  · intro b j hj
    change (owner j).att j = _
    rw [hownerIn b j hj]
  · intro j hj
    change (owner j).att j = _
    rw [hownerOut j hj]
  · intro b i j hj
    change (owner j).alg i j = _
    rw [hownerIn b j hj]
  · intro i j hj
    change (owner j).alg i j = _
    rw [hownerOut j hj]
  · intro j q
    have hs := hShift3 j q
    change |rad ((H.hi.h3Chart j).symm q).1 - rad ((A.H.hi.h3Chart j).symm q).1| ≤ _ at hs
    have h₀ := hH3 j q
    change |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ _
    rw [abs_le] at hs h₀ ⊢
    constructor <;> linarith [hs.1,hs.2,h₀.1,h₀.2]
  · intro m s
    have hs := hShiftC m s
    have hz := hShiftC m 0
    change |rad (H.hi.collarHiHomeo.symm (m,s)).1 - rad (A.H.hi.collarHiHomeo.symm (m,s)).1| ≤ _ at hs
    change |rad (H.hi.collarHiHomeo.symm (m,0)).1 - rad (A.H.hi.collarHiHomeo.symm (m,0)).1| ≤ _ at hz
    have h₀ := hCol m s
    change |rad (H.hi.collarHiHomeo.symm (m,s)).1 - rad (H.hi.collarHiHomeo.symm (m,0)).1| ≤ _
    rw [abs_le] at hs hz h₀ ⊢
    constructor <;> linarith [hs.1,hs.2,hz.1,hz.2,h₀.1,h₀.2]

#print axioms exists_step2Controlled_statePaste

end Poincare4DModern.Outer
