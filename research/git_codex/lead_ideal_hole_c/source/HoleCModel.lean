import HoleCQuotient
import BranchWh
import PieceSmall

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (stageT Ambient isConnected_stageT)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint closedGap)

/-- The branch ending at the selected face. -/
def holeCBranch (d : Bool) : ℕ → Bool := if d then topBranch else botBranch

def holeCFaceLevel (e : List Bool) (d : Bool) : ℝ := if d then rightEndpoint e else leftEndpoint e

/-- Model tubes in the coordinates of `p`, starting one depth below it. -/
def holeCModelIdx (P : List Bool → Set (List Step)) (e : List Bool) (p : List Step)
    (d : Bool) (k : ℕ) : Set (List Step) :=
  {r | p ++ r ∈ P (e ++ branchWord (holeCBranch d) (k + 1))}

variable {P : List Bool → Set (List Step)} {e : List Bool} {p : List Step}

theorem holeCBranchWord (d : Bool) (k : ℕ) :
    branchWord (holeCBranch d) (k + 1) = [d] ++ List.replicate k (!d) := by
  cases d
  · exact branchWord_bot_succ k
  · exact branchWord_top_succ k

theorem tube3_append (p r : List Step) : tube3 (p ++ r) = pathMap p '' tube3 r := by
  unfold tube3
  rw [pathMap_append, image_comp]

/-- The shifted system is finite, connected, compact, disjoint and nested. -/
theorem isPieceSystem_holeCModel (hP : IsPathDesign P) (hp : p ∈ P e) (d : Bool) :
    IsPieceSystem (holeCModelIdx P e p d) tube3 where
  finite := fun k => Set.Finite.preimage (List.append_right_injective p).injOn (hP.finite _)
  compact := fun _ r _ => isCompact_tube r
  connected := fun _ r _ => isConnected_stageT.image _ (pathMap_continuousOn r)
  disjoint := by
    intro k r hr r' hr' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    have hne' : p ++ r ≠ p ++ r' := fun heq => hne (List.append_cancel_left heq)
    have hd := hP.disjoint_tubes hr hr' hne'
    have hy : pathMap p x ∈ tube3 (p ++ r) := by
      rw [tube3_append]
      exact mem_image_of_mem _ hx
    have hy' : pathMap p x ∈ tube3 (p ++ r') := by
      rw [tube3_append]
      exact mem_image_of_mem _ hx'
    exact Set.disjoint_left.1 hd hy hy'
  nest := by
    intro k r hr
    change p ++ r ∈ P (e ++ branchWord (holeCBranch d) (k + 1 + 1)) at hr
    have hr' : p ++ r ∈ P ((e ++ branchWord (holeCBranch d) (k + 1)) ++ [holeCBranch d (k + 1)]) := by
      simpa only [branchWord_succ, List.append_assoc] using hr
    obtain ⟨q, hq, v, -, hrv⟩ := hP.ext _ _ _ hr'
    obtain ⟨p₀, hp₀, u, hqu, -, -⟩ := hP.ancestor e (branchWord (holeCBranch d) (k + 1)) q hq
    have hpre : p₀ <+: p ++ r := by
      rw [hrv, hqu, List.append_assoc]
      exact List.prefix_append _ _
    have hsame : p₀ = p := by
      obtain ⟨p₁, -, -, -, -, huniq⟩ := hP.ancestor e (branchWord (holeCBranch d) (k + 1 + 1)) (p ++ r) hr
      exact (huniq p₀ hp₀ hpre).trans (huniq p hp (List.prefix_append _ _)).symm
    subst p₀
    have hr_eq : r = u ++ v := by
      apply List.append_cancel_left (as := p)
      simpa only [hqu, List.append_assoc] using hrv
    refine ⟨u, ?_, ?_⟩
    · change p ++ u ∈ P (e ++ branchWord (holeCBranch d) (k + 1))
      rwa [hqu] at hq
    · rw [hr_eq]
      exact tube_append_subset u v

/-- Every model tube lies below one nonempty relative path at the first depth. -/
theorem holeCModel_firstAncestor (hP : IsPathDesign P) (hp : p ∈ P e)
    {d : Bool} {k : ℕ} {r : List Step} (hr : r ∈ holeCModelIdx P e p d k) :
    ∃ u v : List Step, u ≠ [] ∧ p ++ u ∈ P (e ++ [d]) ∧ r = u ++ v := by
  change p ++ r ∈ P (e ++ branchWord (holeCBranch d) (k + 1)) at hr
  rw [holeCBranchWord, ← List.append_assoc] at hr
  obtain ⟨q, hq, v, hrv, -, -⟩ := hP.ancestor (e ++ [d]) (List.replicate k (!d)) (p ++ r) hr
  obtain ⟨p₀, hp₀, u, hqu, hu, -⟩ := hP.ancestor e [d] q hq
  have hpre : p₀ <+: p ++ r := by
    rw [hrv, hqu, List.append_assoc]
    exact List.prefix_append _ _
  have hfull : p ++ r ∈ P (e ++ ([d] ++ List.replicate k (!d))) := by
    simpa only [List.append_assoc] using hr
  obtain ⟨p₁, -, -, -, -, huniq⟩ := hP.ancestor e ([d] ++ List.replicate k (!d)) (p ++ r) hfull
  have hsame : p₀ = p := (huniq p₀ hp₀ hpre).trans (huniq p hp (List.prefix_append _ _)).symm
  subst p₀
  refine ⟨u, v, hu (by simp), ?_, ?_⟩
  · rwa [hqu] at hq
  · apply List.append_cancel_left (as := p)
    simpa only [hqu, List.append_assoc] using hrv

/-- The single margin supplied by the cone theorem bounds every tube of the shifted model system. -/
theorem holeCModel_norm_le (hP : IsPathDesign P) (hp : p ∈ P e) {r₀ : ℝ}
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    {d : Bool} {k : ℕ} {r : List Step} (hr : r ∈ holeCModelIdx P e p d k)
    {x : Real.Angle × ℂ} (hx : x ∈ tube3 r) : ‖x.2‖ ≤ r₀ := by
  obtain ⟨u, v, hu, hpu, rfl⟩ := holeCModel_firstAncestor hP hp hr
  exact hmargin d u hu hpu x (tube_append_subset u v hx)

theorem tube3_subset_stageT (r : List Step) : tube3 r ⊆ stageT := by
  rintro _ ⟨x, hx, rfl⟩
  exact pathMap_mapsTo r hx

/-- Pulling back a tube below `p` recovers its model tube. -/
theorem holeCModel_samePiece_iff (hP : IsPathDesign P) (hp : p ∈ P e) (d : Bool) (k : ℕ)
    {x y : Real.Angle × ℂ} (hx : x ∈ stageT) (hy : y ∈ stageT) :
    SamePiece (holeCModelIdx P e p d) tube3 k x y ↔
      SamePiece (branchBelow P e p (holeCBranch d)) tube3 (k + 1) (pathMap p x) (pathMap p y) := by
  constructor
  · rintro ⟨r, hr, hxr, hyr⟩
    refine ⟨p ++ r, ⟨hr, List.prefix_append _ _⟩, ?_, ?_⟩ <;> rw [tube3_append]
    · exact mem_image_of_mem _ hxr
    · exact mem_image_of_mem _ hyr
  · rintro ⟨q, ⟨hq, v, rfl⟩, hxq, hyq⟩
    rw [tube3_append] at hxq hyq
    obtain ⟨x', hx', hxeq⟩ := hxq
    obtain ⟨y', hy', hyeq⟩ := hyq
    have heqx : x' = x := pathMap_injOn p (tube3_subset_stageT v hx') hx hxeq
    have heqy : y' = y := pathMap_injOn p (tube3_subset_stageT v hy') hy hyeq
    exact ⟨v, hq, heqx ▸ hx', heqy ▸ hy'⟩

/-- The end face has precisely the same all-stage classes as its shifted model system. -/
theorem holeCModel_all_iff (hP : IsPathDesign P) (hp : p ∈ P e) (d : Bool)
    {x y : Real.Angle × ℂ} (hx : x ∈ stageT) (hy : y ∈ stageT) :
    (∀ k : ℕ, SamePiece (holeCModelIdx P e p d) tube3 k x y) ↔
    ∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) (x.1, holeCFaceLevel e d, x.2))
      (lift4 (pathMap p) (y.1, holeCFaceLevel e d, y.2)) := by
  have hlevel : (∀ n : ℕ, SameStagePiece P n
      (lift4 (pathMap p) (x.1, holeCFaceLevel e d, x.2))
      (lift4 (pathMap p) (y.1, holeCFaceLevel e d, y.2))) ↔
      ∀ k : ℕ, SamePiece (branchIdx P e (holeCBranch d)) tube3 k (pathMap p x) (pathMap p y) := by
    cases d
    · exact (branchWh_holds P hP).2.2.1 e _ _ rfl |>.trans (and_iff_right rfl)
    · exact (branchWh_holds P hP).2.1 e _ _ rfl |>.trans (and_iff_right rfl)
  rw [hlevel]
  constructor
  · intro hs k
    have ht := (holeCModel_samePiece_iff hP hp d k hx hy).1 (hs k)
    obtain ⟨r, hr, hxr, hyr⟩ := ht
    exact ((branchWh_holds P hP).1 e (holeCBranch d)).samePiece_mono (Nat.le_succ k)
      ⟨r, hr.1, hxr, hyr⟩
  · intro hs k
    apply (holeCModel_samePiece_iff hP hp d k hx hy).2
    exact (samePiece_below_iff hP e hp (holeCBranch d) (k + 1)
      (mem_image_of_mem (pathMap p) hx)).1 (hs (k + 1))

end Poincare4D.IdealDesign
