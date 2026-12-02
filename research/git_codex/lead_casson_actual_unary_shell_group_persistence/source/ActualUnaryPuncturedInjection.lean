import ActualUnaryShellFiniteInjection
import ActualUnaryTailPuncturedCapture

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)
open ActualDesignDatum

theorem signedClosedShell_subset_signedPuncturedSource (T : LevelTree) (b : End T)
    {d n : ℕ} (hdn : d < n) : signedClosedShell T b n ⊆ signedPuncturedSource T b d := by
  rintro x ⟨hx,haway⟩
  refine ⟨signedTube_succ_interior T b d (signedTube_antitone T b hdn hx),?_⟩
  intro he
  exact haway (signedTube_succ_interior T b (n+1) (mem_iInter.mp he (n+2)))

/-- The actual deeper shell inclusion followed by the original quotient. -/
def signedClosedShellToPuncturedNeighborhood {T : LevelTree} {b : End T} {a : Parameters}
    {d n : ℕ} (ha : ∀ k, a ∈ signedTube T b k) (hu : UnarySignedTail T b d) (hdn : d < n) :
    C(signedClosedShell T b n,signedPuncturedNeighborhood T b d a) :=
  (⟨signedPuncturedHomeomorph ha hu,(signedPuncturedHomeomorph ha hu).continuous⟩ : C(_, _)).comp
    (ContinuousMap.inclusion (signedClosedShell_subset_signedPuncturedSource T b hdn))

theorem signedClosedShellToPuncturedNeighborhood_read {T : LevelTree} {b : End T} {a : Parameters}
    {d n : ℕ} (ha : ∀ k, a ∈ signedTube T b k) (hu : UnarySignedTail T b d) (hdn : d < n)
    (x : signedClosedShell T b n) :
    (signedClosedShellToPuncturedNeighborhood ha hu hdn x).val =
      Quot.mk (componentRel (standardEnds T)) x.val :=
  signedPuncturedHomeomorph_read ha hu _

/-- At every deeper original one-shell basepoint, any exterior nullhomotopy
has an actual finite capture. Finite-shell persistence then supplies the
exact based injection into the original punctured neighborhood. -/
theorem signedClosedShell_pi1_injective_in_puncturedNeighborhood
    {T : LevelTree} {b : End T} {a : Parameters} {d n : ℕ}
    (ha : ∀ k, a ∈ signedTube T b k) (hu : UnarySignedTail T b d) (hdn : d < n)
    (hleft : ∀ e, PathConnectedSpace (signedFiniteShell T b d e))
    (hright : ∀ k ≥ d, PathConnectedSpace (signedClosedShell T b k))
    (hP : ∀ e, UnaryClosedShellBasedPushout T b d e (hu (d+e) (by omega)))
    (hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0)
    (x : signedClosedShell T b n) :
    Injective (FundamentalGroup.map (signedClosedShellToPuncturedNeighborhood ha hu hdn) x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨p,hp⟩ := Quotient.mk_surjective g.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = g := by rw [hp]
  rw [← he] at hg ⊢
  let f := signedClosedShellToPuncturedNeighborhood ha hu hdn
  have heq := congrArg FundamentalGroup.toPath hg
  change ⟦p.map f.continuous⟧ = ⟦Path.refl (f x)⟧ at heq
  obtain ⟨H⟩ := Quotient.exact heq
  obtain ⟨e,G,hG⟩ := exists_finite_signedShell_lift ha hu H.toContinuousMap
  let E := max e n
  have heE : e ≤ E := le_max_left _ _
  have hnE : n ≤ d+E := (le_max_right _ _).trans (Nat.le_add_left _ _)
  let i : C(signedFiniteShell T b d e,signedFiniteShell T b d E) :=
    ContinuousMap.inclusion (finiteShell_subset_finiteShell T b heE)
  let j : C(signedClosedShell T b n,signedFiniteShell T b d E) :=
    ContinuousMap.inclusion (closedShell_subset_finiteShell T b hdn.le hnE)
  let K := i.comp G
  let qs : Parameters → StandardFrontier T := Quot.mk (componentRel (standardEnds T))
  have hK (st : unitInterval × unitInterval) : qs (K st).val = (H st).val := hG st
  have hj (y : signedClosedShell T b n) : qs (j y).val = (f y).val :=
    (signedClosedShellToPuncturedNeighborhood_read ha hu hdn y).symm
  have same (st : unitInterval × unitInterval) (y : signedClosedShell T b n)
      (hst : H st = f y) : K st = j y := by
    apply Subtype.ext
    symm
    apply signedQuot_eq_of_not_standardEnd
      (not_standardEnd_of_signedPuncturedSource hu (signedClosedShell_subset_signedPuncturedSource T b hdn y.property))
    exact (hj y).trans ((congrArg Subtype.val hst).symm.trans (hK st).symm)
  let J : (p.map j.continuous).Homotopy (.refl (j x)) :=
    { toContinuousMap := K
      map_zero_left := fun t => same (0,t) (p t) (H.apply_zero t)
      map_one_left := fun t => same (1,t) x (H.apply_one t)
      prop' := fun s t ht => by
        have h := H.eq_fst s ht
        exact same (s,t) (p t) h }
  have hm : FundamentalGroup.map j x (FundamentalGroup.fromPath ⟦p⟧) = 1 :=
    congrArg FundamentalGroup.fromPath (Quotient.sound (show (p.map j.continuous).Homotopic
      (.refl (j x)) from ⟨J⟩))
  apply signedClosedShell_pi1_injective_in_finiteShell T b d hu hleft hright hP hmer E n hdn.le hnE x
  exact hm.trans (map_one (FundamentalGroup.map j x)).symm

end Poincare4D.ActualFrontier
