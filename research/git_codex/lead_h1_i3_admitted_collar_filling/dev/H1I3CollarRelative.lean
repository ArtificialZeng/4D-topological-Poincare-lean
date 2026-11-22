import H1I3CollarFilling

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3Collar
open I3DiskSource Section10Skeleton OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology

variable {T : Type} [TopologicalSpace T]

def pathIn {Y : Set T} {p q : Y} (γ : Path p.val q.val) (hγ : ∀ t, γ t ∈ Y) :
    Path p q :=
  ⟨⟨fun t => ⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source,Subtype.ext γ.target⟩

theorem read_trans {Y : Set T} {p q w : Y} {γ : Path p.val q.val} {δ : Path q.val w.val}
    {γY : Path p q} {δY : Path q w} (hγ : ∀ t, (γY t).val = γ t)
    (hδ : ∀ t, (δY t).val = δ t) (t : unitInterval) :
    ((γY.trans δY) t).val = (γ.trans δ) t := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

def homotopyIn {Y : Set T} {p q : Y} {γ δ : Path p.val q.val} {γY δY : Path p q}
    (H : γ.Homotopy δ) (hH : ∀ z, H z ∈ Y)
    (hγ : ∀ t, (γY t).val = γ t) (hδ : ∀ t, (δY t).val = δ t) :
    γY.Homotopy δY where
  toFun z := ⟨H z,hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext ((H.apply_zero t).trans (hγ t).symm)
  map_one_left t := Subtype.ext ((H.apply_one t).trans (hδ t).symm)
  prop' u t ht := by
    apply Subtype.ext
    rcases ht with h | h
    · subst t
      exact (H.source u).trans (congrArg Subtype.val γY.source).symm
    · have ht' : t = 1 := h
      subst t
      exact (H.target u).trans (congrArg Subtype.val γY.target).symm

def diskReadHomotopy {p' q' : T} {βL βU : Path p' q'} (F : C(ClosedDisk,T))
    (hL : ∀ t, F (lowerSemicircle t) = βL t)
    (hU : ∀ t, F (upperSemicircle t) = βU t) : βL.Homotopy βU where
  toFun z := F (diskQuotient z)
  continuous_toFun := F.continuous.comp diskQuotient.continuous
  map_zero_left t := hL t
  map_one_left t := hU t
  prop' u t ht := by
    change F (diskQuotient (u,t)) = βL t
    have h : diskQuotient (u,t) = diskQuotient (0,t) := by
      apply (diskQuotient_eq_iff _ _).mpr
      refine ⟨rfl,Or.inr ?_⟩
      rcases ht with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1
    rw [h]
    exact hL t

open Path.Homotopic.Quotient in
theorem homotopic_unwhisker {p q p' q' : T} (lPath : Path p' p) (rPath : Path q q')
    (γ : Path p q) (β : Path p' q') (H : ((lPath.trans γ).trans rPath).Homotopic β) :
    γ.Homotopic ((lPath.symm.trans β).trans rPath.symm) := by
  apply eq.mp
  rw [mk_trans,mk_trans,mk_symm,mk_symm,← eq.mpr H,mk_trans,mk_trans]
  rw [← trans_assoc (mk lPath).symm ((mk lPath).trans (mk γ)) (mk rPath),
    ← trans_assoc (mk lPath).symm (mk lPath) (mk γ),symm_trans,refl_trans,
    trans_assoc (mk γ) (mk rPath) (mk rPath).symm,trans_symm,trans_refl]

/-- The literal relative-endpoint clause for the old path, inside the new set. -/
theorem relativePi1_clause_of_disk (Y S : Set T) {p q p' q' : T}
    (γ : Path p q) (lPath : Path p' p) (rPath : Path q q') (βL βU : Path p' q')
    (ηL : ((lPath.trans γ).trans rPath).Homotopy βL)
    (F : C(ClosedDisk,T))
    (hreadL : ∀ t, F (lowerSemicircle t) = βL t)
    (hreadU : ∀ t, F (upperSemicircle t) = βU t)
    (hF : ∀ z, F z ∈ Y) (hηL : ∀ z, ηL z ∈ Y)
    (hLeft : ∀ t, lPath t ∈ Y ∩ S) (hRight : ∀ t, rPath t ∈ Y ∩ S)
    (hβU : ∀ t, βU t ∈ S) :
    let incl : C(↥(Y∩S),↥Y) := inc (Y∩S) Y inter_subset_left
    ∃ (hp : p ∈ Y ∩ S) (hq : q ∈ Y ∩ S)
      (γY : Path (incl ⟨p,hp⟩) (incl ⟨q,hq⟩)),
      (∀ t, (γY t).val = γ t) ∧
      ∃ δY : Path (⟨p,hp⟩ : ↥(Y∩S)) ⟨q,hq⟩,
        γY.Homotopic (δY.map (f := ⇑incl) incl.continuous) := by
  have hp : p ∈ Y ∩ S := lPath.target ▸ hLeft 1
  have hp' : p' ∈ Y ∩ S := lPath.source ▸ hLeft 0
  have hq : q ∈ Y ∩ S := rPath.source ▸ hRight 0
  have hq' : q' ∈ Y ∩ S := rPath.target ▸ hRight 1
  let pS : ↥(Y∩S) := ⟨p,hp⟩
  let p'S : ↥(Y∩S) := ⟨p',hp'⟩
  let qS : ↥(Y∩S) := ⟨q,hq⟩
  let q'S : ↥(Y∩S) := ⟨q',hq'⟩
  let i := inc (Y∩S) Y inter_subset_left
  let lSide : Path p'S pS := pathIn lPath hLeft
  let rSide : Path qS q'S := pathIn rPath hRight
  have hγY (t : unitInterval) : γ t ∈ Y := by
    have h : γ t ∈ range ((lPath.trans γ).trans rPath) := by
      rw [Path.trans_range,Path.trans_range]
      exact Or.inl (Or.inr ⟨t,rfl⟩)
    obtain ⟨t',ht'⟩ := h
    exact ((ηL.apply_zero t').trans ht') ▸ hηL (0,t')
  have hβLY (t : unitInterval) : βL t ∈ Y := hreadL t ▸ hF (lowerSemicircle t)
  have hβUY (t : unitInterval) : βU t ∈ Y := hreadU t ▸ hF (upperSemicircle t)
  let βUS : Path p'S q'S := pathIn βU (fun t => ⟨hβUY t,hβU t⟩)
  let βLY : Path (i p'S) (i q'S) := pathIn βL hβLY
  let γY : Path (i pS) (i qS) := pathIn γ hγY
  let lY := lSide.map i.continuous
  let rY := rSide.map i.continuous
  let βUY := βUS.map i.continuous
  have hγ : ∀ t, (γY t).val = γ t := fun _ => rfl
  have hLeft' : ∀ t, (lY t).val = lPath t := fun _ => rfl
  have hRight' : ∀ t, (rY t).val = rPath t := fun _ => rfl
  have hβL' : ∀ t, (βLY t).val = βL t := fun _ => rfl
  have hβU' : ∀ t, (βUY t).val = βU t := fun _ => rfl
  have HL : ((lY.trans γY).trans rY).Homotopy βLY :=
    homotopyIn ηL hηL (read_trans (read_trans hLeft' hγ) hRight') hβL'
  have HU : βLY.Homotopy βUY :=
    homotopyIn (diskReadHomotopy F hreadL hreadU) (fun z => hF (diskQuotient z)) hβL' hβU'
  let δS := (lSide.symm.trans βUS).trans rSide.symm
  refine ⟨hp,hq,γY,hγ,δS,?_⟩
  have h := homotopic_unwhisker lY rY γY βUY ⟨HL.trans HU⟩
  simpa only [δS,Path.map_trans,← Path.map_symm,lY,rY,βUY] using h

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Read the original path class inside the later set using the very same collar reads. -/
theorem original_path_relativePi1_clause_of_collaredDisk
    (Y : Set (W U)) (s : Side) {p q p' q' : W U} (γ δ : Path p q)
    (lPath : Path p' p) (rPath : Path q q') {r : ℝ} (hr : r ≤ 1) (A : C(CollarAnnulus r,W U))
    (hp' : A (lowerOnAnnulus hr 0) = p') (hq' : A (lowerOnAnnulus hr 1) = q')
    (ηL : ((lPath.trans γ).trans rPath).Homotopy (lowerBoundaryPath A hr hp' hq'))
    (ηU : ((lPath.trans δ).trans rPath).Homotopy (upperBoundaryPath A hr hp' hq'))
    (F : C(ClosedDisk,W U))
    (hreadL : ∀ t, F (lowerSemicircle t) = lowerBoundaryPath A hr hp' hq' t)
    (hreadU : ∀ t, F (upperSemicircle t) = upperBoundaryPath A hr hp' hq' t)
    (hF : ∀ z, F z ∈ Y) (hηL : ∀ z, ηL z ∈ Y)
    (hLeft : ∀ t, lPath t ∈ Y ∩ sideSet U s) (hRight : ∀ t, rPath t ∈ Y ∩ sideSet U s)
    (hηU : ∀ z, ηU z ∈ sideSet U s) :
    let incl : C(↥(Y∩sideSet U s),↥Y) := inc (Y∩sideSet U s) Y inter_subset_left
    ∃ (hp : p ∈ Y ∩ sideSet U s) (hq : q ∈ Y ∩ sideSet U s)
      (γY : Path (incl ⟨p,hp⟩) (incl ⟨q,hq⟩)),
      (∀ t, (γY t).val = γ t) ∧
      ∃ δY : Path (⟨p,hp⟩ : ↥(Y∩sideSet U s)) ⟨q,hq⟩,
        γY.Homotopic (δY.map (f := ⇑incl) incl.continuous) := by
  apply relativePi1_clause_of_disk Y (sideSet U s) γ lPath rPath
    (lowerBoundaryPath A hr hp' hq') (upperBoundaryPath A hr hp' hq')
    ηL F hreadL hreadU hF hηL hLeft hRight
  intro t
  have h : ηU (1,t) = upperBoundaryPath A hr hp' hq' t := ηU.apply_one t
  exact h ▸ hηU (1,t)

end Poincare4D.H1.Handle.I3Collar
