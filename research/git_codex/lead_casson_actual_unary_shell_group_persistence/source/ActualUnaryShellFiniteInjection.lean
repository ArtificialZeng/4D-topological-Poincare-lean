import ActualUnaryShellBasedSquare

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Function Topology CategoryTheory
open ActualDesignDatum
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)

private def pathIso {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
  (Groupoid.isoEquivHom ..).symm ⟦p⟧

private theorem map_pi1_base_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (u : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x u) := by
  have he : (FundamentalGroupoid.map f).mapIso (pathIso p) = pathIso (p.map f.continuous) := by
    apply Iso.ext
    rfl
  change (FundamentalGroupoid.map f).mapEnd _ ((pathIso p).conj u) =
    (pathIso (p.map f.continuous)).conj ((FundamentalGroupoid.map f).mapEnd _ u)
  rw [← he]
  apply End.ext
  change (FundamentalGroupoid.map f).map ((pathIso p).inv ≫ u.asHom ≫ (pathIso p).hom) =
    (FundamentalGroupoid.map f).map (pathIso p).inv ≫
      (FundamentalGroupoid.map f).map u.asHom ≫ (FundamentalGroupoid.map f).map (pathIso p).hom
  simp only [Functor.map_comp]

private theorem map_pi1_injective_of_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y) (h : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map f y) := by
  intro a b hab
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let r := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  have ha := map_pi1_base_eq f p a
  have hb := map_pi1_base_eq f p b
  rw [ha,hb] at hab
  exact congrArg e (h (r.injective hab))

theorem unary_fundamentalGroup_map_id_apply {X : Type*} [TopologicalSpace X] (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x a = a := by
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have ha : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  rw [← ha]
  change FundamentalGroup.fromPath ⟦p.map (ContinuousMap.id X).continuous⟧ = _
  apply congrArg (fun p => FundamentalGroup.fromPath ⟦p⟧)
  apply Path.ext
  rfl

/-- All literal one-shell inclusions into a finite connected unary union
inject on fundamental groups. The input square is the actual geometric
closed-shell square at each marked torus, and the only prototype group
input is the exact original meridian condition. -/
theorem signedClosedShell_pi1_injective_in_finiteShell (T : LevelTree) (b : End T) (d : ℕ)
    (hu : UnarySignedTail T b d)
    (hleft : ∀ e, PathConnectedSpace (signedFiniteShell T b d e))
    (hright : ∀ n ≥ d, PathConnectedSpace (signedClosedShell T b n))
    (hP : ∀ e, UnaryClosedShellBasedPushout T b d e (hu (d+e) (by omega)))
    (hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0) :
    ∀ (e n : ℕ) (hd : d ≤ n) (hn : n ≤ d+e) (x : signedClosedShell T b n),
      Injective (FundamentalGroup.map
        (ContinuousMap.inclusion (closedShell_subset_finiteShell T b hd hn)) x) := by
  intro e
  induction e with
  | zero =>
    intro n hd hn x
    have hn' : n = d := by omega
    subst n
    change Injective (FundamentalGroup.map (ContinuousMap.id _) x)
    intro u v h
    rwa [unary_fundamentalGroup_map_id_apply,unary_fundamentalGroup_map_id_apply] at h
  | succ e ih =>
    let hn₀ := hu (d+e) (by omega)
    let hn₁ := hu (d+e+1) (by omega)
    let l := unaryShellLeftInclusion T b d e
    let r := unaryShellRightInclusion T b d e
    let p := unaryShellLeftMark T b d e hn₀ innerPeripheralBase
    let q := adjacentSignedShellOuterMark T b (d+e) hn₀ innerPeripheralBase
    have hLmark : Injective (FundamentalGroup.map (unaryShellLeftMark T b d e hn₀) innerPeripheralBase) := by
      intro u v h
      rw [unaryShellLeftMark,fundamentalGroup_map_comp_apply,fundamentalGroup_map_comp_apply] at h
      exact signedClosedShellInnerMark_pi1_injective T b (d+e) hn₀
        (ih (d+e) (by omega) le_rfl _ h)
    have hRmark : Injective (FundamentalGroup.map (adjacentSignedShellOuterMark T b (d+e) hn₀)
        innerPeripheralBase) :=
      (adjacentSignedShellOuterMark_pi1_injective_iff T b (d+e) hn₀ hn₁).mpr (hmer _)
    obtain ⟨hl,hr⟩ := unaryClosedShellBasedPushout_injects T b d e hn₀ (hP e) hLmark hRmark
    intro n hd hn x
    by_cases hs : n ≤ d+e
    · let j := ContinuousMap.inclusion (closedShell_subset_finiteShell T b hd hs)
      have hll : Injective (FundamentalGroup.map l (j x)) :=
        map_pi1_injective_of_path l (@PathConnectedSpace.somePath _ _ (hleft e) p (j x)) hl
      change Injective (FundamentalGroup.map (l.comp j) x)
      intro u v h
      rw [fundamentalGroup_map_comp_apply,fundamentalGroup_map_comp_apply] at h
      exact ih n hd hs x (hll h)
    · have hne : n = d+e+1 := by omega
      subst n
      change Injective (FundamentalGroup.map r x)
      exact map_pi1_injective_of_path r (@PathConnectedSpace.somePath _ _ (hright (d+e+1) (by omega)) q x) hr

end Poincare4D.ActualFrontier
