import Poincare4DModern.Outer.BKKPR20_Step2_StridedRound5D
import Poincare4DModern.Outer.BKKPR20_Step2_StridedMatrixScheduler5D

/-! A finite sequence of locally finite rounds realizes an entire infinite
graded family of block elementary operations on the actual upper half.
The stride is chosen before any geometry is modified, from the original
core bounds and the prescribed shell constant. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Function Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

variable {W_hi M M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

private theorem step2_center_tendsto {P : ℕ → Prop}
    (D : ℕ) (hD : 0 < D) :
    Tendsto (fun k : {k : ℕ // P k} => (D : ℝ) * (k.1 : ℝ)) cofinite atTop := by
  classical
  rw [tendsto_atTop]
  intro R
  rw [Filter.eventually_cofinite]
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hf : {k : {k : ℕ // P k} | k.1 < n}.Finite :=
    (Set.finite_lt_nat n).preimage (Subtype.val_injective)
  apply hf.subset
  intro k hk
  by_contra h
  have hn' : (n : ℝ) ≤ k.1 := by exact_mod_cast Nat.le_of_not_gt h
  have hK : (k.1 : ℝ) ≤ (D : ℝ) * k.1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
  exact hk (by change R ≤ (D : ℝ) * k.1; linarith)

set_option maxHeartbeats 1800000 in
theorem exists_step2_controlled_block_family
    (A : State)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K C D : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m,s)).1 - rad (A.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K)
    (hCompact : ∀ a b : ℝ, IsCompact ((rad ∘ A.H.hi.botEmb) ⁻¹' Icc a b))
    (hPaths : HasControlledPaths (rad ∘ A.H.hi.botEmb) C)
    (hBeltLF : LocallyFinite (fun i => Set.range (belt i).core))
    (rank : ℕ → ℕ) (e : (Σ k : ℕ, Fin (rank k)) ≃ κ)
    (ops : ∀ k, List (ElemUnitStep (rank k)))
    (d : ℕ) (hd : 0 < d)
    (hGrade : ∀ k r, |center (e ⟨k,r⟩) - (d : ℝ) * (k : ℝ)| ≤ D) :
    ∃ B : State,
      B.H.hi.botEmb = A.H.hi.botEmb ∧
      (∀ m (s : unitInterval), 1/2 ≤ s.1 →
        (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
      (∀ i k r, B.alg i (e ⟨k,r⟩) =
        ∑ q : Fin (rank k), A.alg i (e ⟨k,q⟩) * ((ops k).map ElemUnitStep.toMatrix).prod q r) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧
        (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ K') ∧
        (∀ m (s : unitInterval),
          |rad (B.H.hi.collarHiHomeo.symm (m,s)).1 - rad (B.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K') := by
  classical
  let L := K + D
  have hL : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (L+C+2))
  have hNpos : 0 < N := by
    by_contra hn
    have he : N = 0 := by omega
    rw [he] at hN
    push_cast at hN
    linarith
  let Q := fun k => ((ops k).map ElemUnitStep.toMatrix).prod
  let Good : ℕ → State → Prop := fun _ B =>
    B.H.hi.botEmb = A.H.hi.botEmb ∧
    (∀ m (s : unitInterval), 1/2 ≤ s.1 →
      (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
    ∃ K' : ℝ, 0 ≤ K' ∧
      (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ K') ∧
      (∀ m (s : unitInterval),
        |rad (B.H.hi.collarHiHomeo.symm (m,s)).1 - rad (B.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K')
  have hGood : Good 0 A := ⟨rfl,fun _ _ _ => rfl,K,hK,hH3,hCol⟩
  have hColor : ∀ c, c < N → ∀ S, Good c S →
      Step2StridedInvariant e Step2UpperBlockState.att Step2UpperBlockState.alg Q N c A S →
      ∃ B, Good (c+1) B ∧
        (∀ k r, k % N ≠ c → B.att (e ⟨k,r⟩) = S.att (e ⟨k,r⟩)) ∧
        (∀ k r i, k % N ≠ c → B.alg i (e ⟨k,r⟩) = S.alg i (e ⟨k,r⟩)) ∧
        (∀ k r i, k % N = c → B.alg i (e ⟨k,r⟩) =
          step2BlockTargetEntry e Step2UpperBlockState.alg Q S i k r) := by
    intro c hc S hS hInv
    obtain ⟨hSbot,hShigh,Ks,hKs,hS3,hSC⟩ := hS
    let β := {k : ℕ // k % N = c ∧ 0 < rank k}
    let es : ∀ b : β, Fin (rank b.1) ↪ κ := fun b =>
      ⟨fun r => e ⟨b.1,r⟩,fun i j h => by
        have he := e.injective h
        exact (Sigma.mk.inj he).2 |> eq_of_heq⟩
    have hSepIdx : Pairwise (Disjoint on fun b : β => Set.range (es b)) := by
      intro b b' hne
      apply Set.disjoint_left.mpr
      rintro _ ⟨r,rfl⟩ ⟨r',he⟩
      have hf := congrArg Sigma.fst (e.injective he)
      exact hne (Subtype.ext hf.symm)
    have hScompact : ∀ a b : ℝ, IsCompact ((rad ∘ S.H.hi.botEmb) ⁻¹' Icc a b) := by
      rw [hSbot]
      exact hCompact
    have hSpath : HasControlledPaths (rad ∘ S.H.hi.botEmb) C := by
      rw [hSbot]
      exact hPaths
    let bc : β → ℝ := fun b => (d : ℝ) * b.1
    have hSgrade : ∀ b r, |center (es b r) - bc b| ≤ D := fun b r => hGrade b.1 r
    have hSactive : ∀ b r x, x ∈ range (S.att (es b r)).core →
        |rad (S.H.hi.botEmb x) - bc b| ≤ L := by
      intro b r x hx
      have he : S.att (es b r) = A.att (es b r) := hInv.1 b.1 r (le_of_eq b.2.1.symm)
      rw [he] at hx
      rw [hSbot]
      have h₁ := step2_annularColumn_core_radius orient belt A.H A.alg A.columnData
        rad center K hH3 (es b r) x hx
      have h₂ := hSgrade b r
      rw [abs_le] at h₁ h₂ ⊢
      dsimp only [L]
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    have hSep : ∀ b b', b ≠ b' → 2 * (L+C+2) < |bc b - bc b'| := by
      intro b b' hne
      exact step2_stride_separates d N hd hNpos (L+C+2) hN
        (fun h => hne (Subtype.ext h)) (b.2.1.trans b'.2.1.symm)
    obtain ⟨B,hBbot,hBhigh,hBAtt,hBalg,hBactive,Kb,hKb,hB3,hBC⟩ :=
      exists_step2_separated_round S rad hrad center Ks C L D hKs hC hL hD hS3 hSC
        (hrad.comp S.H.hi.continuous_botEmb) hScompact hSpath hBeltLF
        (fun b => rank b.1) es (fun b => b.2.2) hSepIdx (fun b => ops b.1) bc hSgrade
        hSactive hSep (step2_center_tendsto d hd)
    refine ⟨B,⟨hBbot.trans hSbot,fun m s hs => (hBhigh m s hs).trans (hShigh m s hs),
      Kb,hKb,hB3,hBC⟩,?_,?_,?_⟩
    · intro k r hk
      apply hBAtt
      intro b hb
      obtain ⟨r',hr'⟩ := hb
      have he := congrArg Sigma.fst (e.injective hr')
      exact hk (he ▸ b.2.1)
    · intro k r i hk
      apply hBalg
      intro b hb
      obtain ⟨r',hr'⟩ := hb
      have he := congrArg Sigma.fst (e.injective hr')
      exact hk (he ▸ b.2.1)
    · intro k r i hk
      let b : β := ⟨k,hk,Nat.zero_lt_of_lt r.2⟩
      exact hBactive b i r
  obtain ⟨B,hB,hAlg⟩ := exists_step2_strided_schedule e Step2UpperBlockState.att Step2UpperBlockState.alg
    Q N hNpos A Good hGood hColor
  exact ⟨B,hB.1,hB.2.1,hAlg,hB.2.2⟩

#print axioms exists_step2_controlled_block_family

end Poincare4DModern.Outer
