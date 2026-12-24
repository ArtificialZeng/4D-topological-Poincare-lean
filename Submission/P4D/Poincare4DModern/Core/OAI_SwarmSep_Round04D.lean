import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Round14D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The even-round scheduling reduction.

Distinct odd shell labels are already separated at the original control
scale. Thus an even-round construction that moves only even caps need
not also modify odd caps to establish cross-odd clearance. This does not
supply the body-relative even-cap surgery itself. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- Adjacent enlarged odd bands overlap in precisely their shared even
band. This locates every possible new contact between those odd bands. -/
theorem sepOddBand_inter_succ_eq_even (δ : ControlRadius) (q : ℕ) :
    sepOddBand δ q ∩ sepOddBand δ (q+1) = sepEvenBand δ (q+1) := by
  apply Subset.antisymm
  · intro x hx
    have hl := hx.2.1
    have hu := hx.1.2
    change (sepShellPt δ (2*(q+1))).1 - sepShellWidth δ (2*(q+1))/4 < x.1 ∧
      x.1 < (sepShellPt δ (2*(q+1)+1)).1 + sepShellWidth δ (2*(q+1))/4
    refine ⟨hl,?_⟩
    have h1 : 2*(q+1)+1 = 2*q+3 := by omega
    have h2 : 2*(q+1) = 2*q+2 := by omega
    rw [h1,h2]
    exact hu
  · exact subset_inter (sepEvenBand_subset_sepOddBand_right δ q)
      (sepEvenBand_subset_sepOddBand_left δ (q+1))

section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- In particular all original prepared cap frames (including full
collars) on distinct odd shells are disjoint. -/
theorem sepV3_originalOddNhd_disjoint
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    {k l : OG.κ}
    (hk : sepGropeShell OG k % 2 = 1) (hl : sepGropeShell OG l % 2 = 1)
    (hne : sepGropeShell OG k ≠ sepGropeShell OG l) :
    Disjoint (N₀ k) (N₀ l) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h := shellIdx_diff_le_one_of_inter (hNsmall k) (hNsmall l)
    (hGW k (sepGropeAnchor_mem_carrier G_W k))
    (hGW l (sepGropeAnchor_mem_carrier G_W l)) hx hy
  change sepGropeShell OG k ≤ sepGropeShell OG l + 1 ∧
    sepGropeShell OG l ≤ sepGropeShell OG k + 1 at h
  omega

/-- Original labels which can participate in a given even round. -/
def sepEvenRoundLabels (OG : TwoScaleProp16_1Output P δ_out η_fill) (q : ℕ) : Set OG.κ :=
  {k | sepShellFirst (sepGropeShell OG k) ≤ q ∧ q ≤ sepShellLast (sepGropeShell OG k)}

theorem sepEvenRoundLabels_finite
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (q : ℕ) :
    (sepEvenRoundLabels OG q).Finite := by
  classical
  apply ((Finset.range (2*q+2)).finite_toSet.biUnion fun m _ =>
    sepGropeShell_fiber_finite hGW hNlf m).subset
  intro k hk
  have hm : sepGropeShell OG k < 2*q+2 := by
    have hh := hk.1
    unfold sepShellFirst at hh
    omega
  exact mem_iUnion₂.mpr ⟨sepGropeShell OG k,Finset.mem_range.mpr hm,rfl⟩

/-- No labels outside that finite batch can touch the even band,
even after enlargement to the canonical shell bands. -/
theorem sepEvenRoundLabels_disjoint_of_notMem
    (q : ℕ) (k : OG.κ) (h : k ∉ sepEvenRoundLabels OG q) :
    Disjoint (sepEvenBand δ_out q) (sepShellBand δ_out (sepGropeShell OG k)) := by
  have he : sepShellBand δ_out (2*q) = sepEvenBand δ_out q := by
    have h0 : (2*q) % 2 = 0 := by omega
    have h1 : (2*q) / 2 = q := by omega
    simp only [sepShellBand,h0,ite_eq_left,h1]
  have hf : sepShellFirst (2*q) = q := by unfold sepShellFirst; omega
  have hl : sepShellLast (2*q) = q := by unfold sepShellLast; omega
  rw [← he]
  by_cases hq : q < sepShellFirst (sepGropeShell OG k)
  · exact sepShellBand_disjoint_of_last_lt_first δ_out (by rwa [hl])
  · have hq' : sepShellLast (sepGropeShell OG k) < q :=
      lt_of_not_ge fun hh => h ⟨le_of_not_gt hq,hh⟩
    exact (sepShellBand_disjoint_of_last_lt_first δ_out (by rwa [hf])).symm

/-- Every intersection between two distinct enlarged odd shell packets
is in an even round's common window. Once clearance inside every
even band is achieved, all distinct odd shells are separated. -/
theorem sepOdd_cross_clear_of_evenWindows (A : OG.κ → Set M)
    (hBand : ∀ k, A k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))
    (hClear : ∀ q k l, sepGropeShell OG k % 2 = 1 →
      sepGropeShell OG l % 2 = 1 → sepGropeShell OG k ≠ sepGropeShell OG l →
      Disjoint (A k ∩ r ⁻¹' sepEvenBand δ_out q) (A l ∩ r ⁻¹' sepEvenBand δ_out q))
    {k l : OG.κ} (hk : sepGropeShell OG k % 2 = 1) (hl : sepGropeShell OG l % 2 = 1)
    (hne : sepGropeShell OG k ≠ sepGropeShell OG l) :
    Disjoint (A k) (A l) := by
  suffices haux : ∀ i j : OG.κ, sepGropeShell OG i % 2 = 1 →
      sepGropeShell OG j % 2 = 1 → sepGropeShell OG i < sepGropeShell OG j →
      Disjoint (A i) (A j) by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact haux k l hk hl hlt
    · exact (haux l k hl hk hgt).symm
  intro i j hi hj hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  let a := sepGropeShell OG i / 2
  let b := sepGropeShell OG j / 2
  have ha : sepGropeShell OG i = 2*a+1 := by dsimp [a]; omega
  have hb : sepGropeShell OG j = 2*b+1 := by dsimp [b]; omega
  have hab : a < b := by omega
  by_cases hn : b = a+1
  · have hzi := hBand i hxi
    have hzj := hBand j hxj
    change r x ∈ sepShellBand δ_out (sepGropeShell OG i) at hzi
    change r x ∈ sepShellBand δ_out (sepGropeShell OG j) at hzj
    have h1 : sepShellBand δ_out (sepGropeShell OG i) = sepOddBand δ_out a := by
      simp [sepShellBand,hi,a]
    have h2 : sepShellBand δ_out (sepGropeShell OG j) = sepOddBand δ_out b := by
      simp [sepShellBand,hj,b]
    rw [h1] at hzi
    rw [h2,hn] at hzj
    have hz : r x ∈ sepEvenBand δ_out (a+1) := by
      rw [← sepOddBand_inter_succ_eq_even]
      exact ⟨hzi,hzj⟩
    exact Set.disjoint_left.mp (hClear (a+1) i j hi hj hij.ne) ⟨hxi,hz⟩ ⟨hxj,hz⟩
  · have hfar : sepShellLast (sepGropeShell OG i) < sepShellFirst (sepGropeShell OG j) := by
      unfold sepShellLast sepShellFirst
      omega
    exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out hfar)
      (hBand i hxi) (hBand j hxj)

/-- Exact second-round handoff for a first round which modifies only
even caps. If its closed output misses the original odd frames, the
original compact packets already have all cross-odd clearance; no
additional cross-odd surgery premise is required. -/
theorem sepOdd_roundOneOpen_after_evenOnly
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (Z₀ : Set M) (hZc : IsClosed Z₀)
    (hClear : ∀ k, sepGropeShell OG k % 2 = 1 → ∀ i,
      Disjoint (range ((Cgen k).cap i).disc.framing) Z₀) :
    ∃ (a : ∀ k, Height2CapIndex (G_W k) → ℝ) (A : OG.κ → Set M) (V : ℕ → Set M),
      (∀ k i, 0 < a k i ∧ a k i < 1) ∧
      (∀ k, A k = ⋃ i, sepTruncatedFrame ((Cgen k).cap i) (a k i)) ∧
      (∀ k l, k ≠ l → ∀ i j,
        range ((Cgen k).cap i).disc.framing ∩ range ((Cgen l).cap j).disc.framing ⊆ A k ∩ A l) ∧
      (∀ q, IsOpen (V q)) ∧ (∀ q, sepOddCarrier OG A q ⊆ V q) ∧
      (∀ q, V q ⊆ r ⁻¹' sepOddBand δ_out q) ∧
      (∀ q, Disjoint (V q) OG.obstacleWExt) ∧
      (∀ q k, Disjoint (V q) (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ q k, Disjoint (V q) (range (Q.dual k).framing)) ∧
      (∀ q, Disjoint (V q) Z₀) ∧
      Pairwise (fun q q' => Disjoint (V q) (V q')) ∧
      (∀ q, HasControlDiameter r δ_out (V q)) := by
  obtain ⟨a,A,ha,hA,hAc,hLF,hSub,hCross⟩ :=
    sepV3_compactInteriorPackets Q Cgen hNsmall hGW hNlf hBody
  have hAN (k : OG.κ) : A k ⊆ N₀ k := by
    rw [hA k]
    exact iUnion_subset fun i => (image_subset_range _ _).trans ((Cgen k).cap_sub i)
  have hAZ (k : OG.κ) (hk : sepGropeShell OG k % 2 = 1) : Disjoint (A k) Z₀ := by
    rw [hA k]
    exact disjoint_iUnion_left.mpr fun i => (hClear k hk i).mono_left (image_subset_range _ _)
  obtain ⟨V,hVo,hAV,hBand,hObs,hB,hD,hZ,hPw,hSmall⟩ :=
    sepOdd_roundOneOpen_of_clearInteriorPackets Q hGW hNlf A hAc hLF hSub Z₀ hZc hAZ
      (fun k l hk hl hne =>
        (sepV3_originalOddNhd_disjoint hNsmall hGW hk hl hne).mono (hAN k) (hAN l))
  exact ⟨a,A,V,ha,hA,hCross,hVo,hAV,hBand,hObs,hB,hD,hZ,hPw,hSmall⟩

/-- A finite family of caps per even label, controlled in a locally
finite neighborhood family, has closed total full-frame output. -/
theorem sepEvenOutput_isClosed
    (N : OG.κ → Set M) (hNlf : LocallyFinite N)
    (E : ∀ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
      ∀ i : Height2CapIndex (G_W k.1), SmoothCap4D (height2CapBoundary (G_W k.1) i))
    (hEN : ∀ k i, range (E k i).disc.framing ⊆ N k.1) :
    IsClosed (⋃ k, ⋃ i, range (E k i).disc.framing) := by
  let L (k : {k : OG.κ // sepGropeShell OG k % 2 = 0}) : Set M :=
    ⋃ i, range (E k i).disc.framing
  have hL (k : {k : OG.κ // sepGropeShell OG k % 2 = 0}) : L k ⊆ N k.1 :=
    iUnion_subset (hEN k)
  have hLc (k : {k : OG.κ // sepGropeShell OG k % 2 = 0}) : IsCompact (L k) :=
    isCompact_iUnion fun i => isCompact_range (E k i).disc.framing.continuous
  exact ((hNlf.comp_injective Subtype.val_injective).subset hL).isClosed_iUnion
    fun k => (hLc k).isClosed

end V3
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepOddBand_inter_succ_eq_even
#print axioms Poincare4DModern.Core.sepV3_originalOddNhd_disjoint
#print axioms Poincare4DModern.Core.sepEvenRoundLabels_finite
#print axioms Poincare4DModern.Core.sepEvenRoundLabels_disjoint_of_notMem
#print axioms Poincare4DModern.Core.sepOdd_cross_clear_of_evenWindows

#print axioms Poincare4DModern.Core.sepOdd_roundOneOpen_after_evenOnly
#print axioms Poincare4DModern.Core.sepEvenOutput_isClosed
