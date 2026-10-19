# Complete elaborated declaration types and axiom queries

Every `#check @...` below is actual Lean 4.35.0 output, not a hand-written replacement signature. Each group has its original `.lean`, `.out`, command/environment and receipt. Structure printer alone elides internal subtype proof terms; the appended `#check @BoundaryData.mk` expands its complete constructor and all fields.

## CanonicalRetraction

```text
@Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} : {M : Type u_1} →
  (DifferentialGeometry.Topology.Disk 4 → M) → Set.{u_1} M
'Poincare4D.PunctureCoreRetraction.diskOutside' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
@Poincare4D.PunctureCoreRetraction.exists_retraction_of_disk_filling.{u_1} : ∀ {M : Type u_1}
  [inst : TopologicalSpace.{u_1} M] (d : DifferentialGeometry.Topology.Disk 4 → M)
  (hd : Topology.IsClosedEmbedding.{0, u_1} d),
  IsOpen.{u_1} (Set.image.{0, u_1} d (DifferentialGeometry.Topology.diskInterior 4)) →
    ∀
      (F :
        ContinuousMap.{0, u_1} (DifferentialGeometry.Topology.Disk 4)
          ↑(Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} d)),
      (∀ (x : ↑(Metric.sphere.{0} 0 1)),
          Eq.{u_1 + 1} (F (Subtype.mk.{1} (↑x) (Metric.sphere_subset_closedBall.{0} (Subtype.property.{1} x))))
            ((Poincare4D.PunctureCoreRetraction.diskSphereInOutside.{u_1} d hd) x)) →
        ∃ (r : ContinuousMap.{u_1, u_1} M ↑(Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} d)),
          ∀ (x : ↑(Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} d)), Eq.{u_1 + 1} (r ↑x) x
'Poincare4D.PunctureCoreRetraction.exists_retraction_of_disk_filling' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.PunctureCoreRetraction.exists_retraction_of_diskSphere_nullhomotopic.{u_1} : ∀ {M : Type u_1}
  [inst : TopologicalSpace.{u_1} M] (d : DifferentialGeometry.Topology.Disk 4 → M)
  (hd : Topology.IsClosedEmbedding.{0, u_1} d),
  IsOpen.{u_1} (Set.image.{0, u_1} d (DifferentialGeometry.Topology.diskInterior 4)) →
    ContinuousMap.Nullhomotopic.{0, u_1} (Poincare4D.PunctureCoreRetraction.diskSphereInOutside.{u_1} d hd) →
      ∃ (r : ContinuousMap.{u_1, u_1} M ↑(Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} d)),
        ∀ (x : ↑(Poincare4D.PunctureCoreRetraction.diskOutside.{u_1} d)), Eq.{u_1 + 1} (r ↑x) x
'Poincare4D.PunctureCoreRetraction.exists_retraction_of_diskSphere_nullhomotopic' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
```

## LocalWhitney

```text
@Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_actual_whitney_move : ∀ {s : ℝ},
  LT.lt.{0} 0 s →
    ∃ (ρ : ℝ),
      LT.lt.{0} 0 ρ ∧
        LE.le.{0} ρ (1 / 4) ∧
          ∃ (C : Set.{0} Poincare4D.KinkyPlumbing.Ambient),
            IsCompact.{0} C ∧
              ∃ (Φ :
                ℝ →
                  Diffeomorph.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
                    (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) Poincare4D.KinkyPlumbing.Ambient
                    Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0}),
                (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) =>
                    (Φ p.1) p.2) ∧
                  (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) =>
                      (Diffeomorph.symm.{0, 0, 0, 0, 0, 0, 0} (Φ p.1)) p.2) ∧
                    (∀ (t : ℝ),
                        ∀ x ∉ C, Eq.{1} ((Φ t) x) x ∧ Eq.{1} ((Diffeomorph.symm.{0, 0, 0, 0, 0, 0, 0} (Φ t)) x) x) ∧
                      (∀ (t : ℝ), LE.le.{0} t 0 → ∀ (x : Poincare4D.KinkyPlumbing.Ambient), Eq.{1} ((Φ t) x) x) ∧
                        (∀ (t : ℝ),
                            LE.le.{0} 1 t → ∀ (x : Poincare4D.KinkyPlumbing.Ambient), Eq.{1} ((Φ t) x) ((Φ 1) x)) ∧
                          Disjoint.{0}
                            (Set.image.{0, 0} (⇑(Φ 1))
                              (Set.image.{0, 0}
                                (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
                                (Set.ofPred.{0} fun (z : Poincare4D.KinkyPlumbing.Plane) =>
                                  LT.lt.{0} (abs.{0} (HSub.hSub.{0, 0, 0} z.re 1)) ρ)))
                            (Set.image.{0, 0} (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
                              (Set.ofPred.{0} fun (z : Poincare4D.KinkyPlumbing.Plane) =>
                                LT.lt.{0} (abs.{0} (HAdd.hAdd.{0, 0, 0} z.re 1)) ρ))
'Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_actual_whitney_move' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_whole_connected_whitney_move : ∀ {s : ℝ},
  LT.lt.{0} 0 s →
    ∃ (L : Set.{0} Poincare4D.KinkyPlumbing.Plane),
      IsCompact.{0} L ∧
        ∃ (G : ℝ → Poincare4D.KinkyPlumbing.Plane → Poincare4D.KinkyPlumbing.Ambient),
          (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Plane) => G p.1 p.2) ∧
            (∀ (t : ℝ) (z : Poincare4D.KinkyPlumbing.Plane),
                Manifold.IsImmersionAt.{0, 0, 0, 0, 0, 0, 0}
                  (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Plane)
                  (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) (↑Top.top.{0}) (G t) z) ∧
              (∀ (t : ℝ),
                  LE.le.{0} t 0 →
                    ∀ (z : Poincare4D.KinkyPlumbing.Plane),
                      Eq.{1} (G t z) (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z)) ∧
                (∀ (t : ℝ),
                    ∀ z ∉ L,
                      Eq.{1} (G t z) (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z)) ∧
                  Topology.IsClosedEmbedding.{0, 0} (G 1)
'Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_whole_connected_whitney_move' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isClosedEmbedding_fromUnitDiskActual : ∀ {n : ℕ} {s : ℝ}
  (sign : Fin n → Bool) (hs0 : LT.lt.{0} 0 s) (hs : LE.le.{0} s (1 / 128)),
  Topology.IsClosedEmbedding.{0, 0} (Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.fromUnitDiskActual sign hs0 hs)
'Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isClosedEmbedding_fromUnitDiskActual' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.actualDisk_meets_sheets_iff_frontier : ∀ {n : ℕ} {s : ℝ}
  (sign : Fin n → Bool) (hs0 : LT.lt.{0} 0 s) (hs : LE.le.{0} s (1 / 128))
  (z : ↑(Poincare4D.CoreReembedding.FingerWhitneyDisk.lens s)),
  Membership.mem.{0, 0}
      (Union.union.{0} (Set.range.{0, 1} (Poincare4D.CoreReembedding.ActualFingerPair.fixed sign))
        (Set.range.{0, 1}
          (Poincare4D.CoreReembedding.ActualFingerPair.moving sign
            (Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.positiveTime hs0 hs))))
      (Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.actualDisk sign hs0 hs z) ↔
    Membership.mem.{0, 0} (frontier.{0} (Poincare4D.CoreReembedding.FingerWhitneyDisk.lens s)) ↑z
'Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.actualDisk_meets_sheets_iff_frontier' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isOpenEmbedding_actualNeighborhood : ∀ {n : ℕ}
  (sign : Fin n → Bool),
  Topology.IsOpenEmbedding.{0, 0} (Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.actualNeighborhood sign)
'Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isOpenEmbedding_actualNeighborhood' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.bijective_ambientFrame : ∀ (s : ℝ) (z : Poincare4D.KinkyPlumbing.Plane),
  Function.Bijective.{1, 1} ⇑(Poincare4D.CoreWhitneyFraming.ambientFrame s z)
'Poincare4D.CoreWhitneyFraming.bijective_ambientFrame' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.left_upper_tangent : ∀ (s r : ℝ),
  Eq.{1} (Poincare4D.CoreWhitneyFraming.leftVector s ↑r)
    ((fderiv.{0, 0, 0} ℝ (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
        (Poincare4D.CoreReembedding.ConnectedFinger.negativeSource r))
      1)
'Poincare4D.CoreWhitneyFraming.left_upper_tangent' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.right_lower_tangent : ∀ (s r : ℝ),
  Eq.{1}
    (Poincare4D.CoreWhitneyFraming.rightVector s
      { re := r, im := HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} r 2) (HPow.hPow.{0, 0, 0} s 2) })
    ((fderiv.{0, 0, 0} ℝ (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
        (Poincare4D.CoreReembedding.ConnectedFinger.positiveSource r))
      1)
'Poincare4D.CoreWhitneyFraming.right_lower_tangent' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.right_upper_normal : ∀ (s r : ℝ) (u : Poincare4D.KinkyPlumbing.Plane),
  Eq.{1}
    (Poincare4D.CoreWhitneyFraming.dot (Poincare4D.CoreWhitneyFraming.rightVector s ↑r)
      ((fderiv.{0, 0, 0} ℝ (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
          (Poincare4D.CoreReembedding.ConnectedFinger.negativeSource r))
        u))
    0
'Poincare4D.CoreWhitneyFraming.right_upper_normal' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.left_lower_normal : ∀ (s r : ℝ) (u : Poincare4D.KinkyPlumbing.Plane),
  Eq.{1}
    (Poincare4D.CoreWhitneyFraming.dot
      (Poincare4D.CoreWhitneyFraming.leftVector s
        { re := r, im := HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} r 2) (HPow.hPow.{0, 0, 0} s 2) })
      ((fderiv.{0, 0, 0} ℝ (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2))
          (Poincare4D.CoreReembedding.ConnectedFinger.positiveSource r))
        u))
    0
'Poincare4D.CoreWhitneyFraming.left_lower_normal' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreWhitneyFraming.frame_at_corners : ∀ (s r : ℝ),
  Eq.{1} (HPow.hPow.{0, 0, 0} r 2) (HPow.hPow.{0, 0, 0} s 2) →
    Eq.{1} (Poincare4D.CoreWhitneyFraming.leftVector s ↑r) (Poincare4D.CoreWhitneyFraming.vector (-2) 0 2 0) ∧
      Eq.{1} (Poincare4D.CoreWhitneyFraming.rightVector s ↑r) (Poincare4D.CoreWhitneyFraming.vector 2 0 2 0) ∧
        Eq.{1}
            (Poincare4D.CoreWhitneyFraming.leftVector s
              { re := r, im := HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} r 2) (HPow.hPow.{0, 0, 0} s 2) })
            (Poincare4D.CoreWhitneyFraming.vector (-2) 0 2 0) ∧
          Eq.{1}
            (Poincare4D.CoreWhitneyFraming.rightVector s
              { re := r, im := HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} r 2) (HPow.hPow.{0, 0, 0} s 2) })
            (Poincare4D.CoreWhitneyFraming.vector 2 0 2 0)
'Poincare4D.CoreWhitneyFraming.frame_at_corners' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

## WeakAndDual

```text
@Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1,
    u_2} : {X : Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} M] → Set.{u_2} M → ContinuousMap.{u_1, u_2} X M → Type (max u_1 u_2)
'Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.exists_move.{u_1,
    u_2} : ∀ {X : Type u_1} {M : Type u_2} [inst : TopologicalSpace.{u_1} X] [T2Space.{u_1} X]
  [inst_2 : TopologicalSpace.{u_2} M] {S : Set.{u_2} M} {f : ContinuousMap.{u_1, u_2} X M}
  (d : Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} S f),
  ∃ (C : Set.{u_1} X),
    IsCompact.{u_1} C ∧
      C ⊆ Set.range.{u_1, 1} (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} d) ∧
        ∃ (G : ContinuousMap.{u_1, u_2} (Prod.{0, u_1} ℝ X) M),
          (∀ (t : ℝ) (x : X), LE.le.{0} t 0 → Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (f x)) ∧
            (∀ (t : ℝ), ∀ x ∉ C, Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (f x)) ∧
              (∀ (t : ℝ) (x : X), LE.le.{0} 1 t → Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (G (Prod.mk.{0, u_1} 1 x))) ∧
                ∀ (x : X),
                  Membership.mem.{u_2, u_2} S (G (Prod.mk.{0, u_1} 1 x)) ↔
                    x ∉
                        Set.range.{u_1, 1}
                          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} d) ∧
                      Membership.mem.{u_2, u_2} S (f x)
'Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.exists_move' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_finite_moves.{u_1, u_2,
    u_3} : ∀ {X : Type u_1} {M : Type u_2} {ι : Type u_3} [inst : TopologicalSpace.{u_1} X] [T2Space.{u_1} X]
  [inst_2 : TopologicalSpace.{u_2} M] [Finite.{u_3 + 1} ι] (S : Set.{u_2} M) (f : ContinuousMap.{u_1, u_2} X M)
  (d : ι → Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} S f),
  (Pairwise.{u_3} fun (i k : ι) =>
      Disjoint.{u_1}
        (Set.range.{u_1, 1} (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d i)))
        (Set.range.{u_1, 1}
          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d k)))) →
    ∃ (C : Set.{u_1} X),
      IsCompact.{u_1} C ∧
        C ⊆
            ⋃ (i : ι),
              Set.range.{u_1, 1}
                (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d i)) ∧
          ∃ (G : ContinuousMap.{u_1, u_2} (Prod.{0, u_1} ℝ X) M),
            (∀ (t : ℝ) (x : X), LE.le.{0} t 0 → Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (f x)) ∧
              (∀ (t : ℝ), ∀ x ∉ C, Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (f x)) ∧
                (∀ (t : ℝ) (x : X),
                    LE.le.{0} 1 t → Eq.{u_2 + 1} (G (Prod.mk.{0, u_1} t x)) (G (Prod.mk.{0, u_1} 1 x))) ∧
                  ∀ (x : X),
                    Membership.mem.{u_2, u_2} S (G (Prod.mk.{0, u_1} 1 x)) ↔
                      (∀ (i : ι),
                          x ∉
                            Set.range.{u_1, 1}
                              (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2}
                                (d i))) ∧
                        Membership.mem.{u_2, u_2} S (f x)
'Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_finite_moves' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_single_intersection.{u_1, u_2,
    u_3} : ∀ {X : Type u_1} {M : Type u_2} {ι : Type u_3} [inst : TopologicalSpace.{u_1} X] [T2Space.{u_1} X]
  [inst_2 : TopologicalSpace.{u_2} M] [Finite.{u_3 + 1} ι] (S : Set.{u_2} M) (f : ContinuousMap.{u_1, u_2} X M)
  (d : ι → Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} S f),
  (Pairwise.{u_3} fun (i k : ι) =>
      Disjoint.{u_1}
        (Set.range.{u_1, 1} (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d i)))
        (Set.range.{u_1, 1}
          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d k)))) →
    ∀ (p : X),
      (∀ (x : X),
          (∀ (i : ι),
                x ∉
                  Set.range.{u_1, 1}
                    (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d i))) ∧
              Membership.mem.{u_2, u_2} S (f x) ↔
            Eq.{u_1 + 1} x p) →
        ∀ (A : Set.{u_1} X),
          (∀ (x : X),
              Membership.mem.{u_1, u_1} A x →
                ∀ (i : ι),
                  x ∉
                    Set.range.{u_1, 1}
                      (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} (d i))) →
            ∃ (g : ContinuousMap.{u_1, u_2} X M),
              Nonempty.{max (u_1 + 1) (u_2 + 1)} (ContinuousMap.HomotopyRel.{u_1, u_2} f g A) ∧
                (∀ (x : X), Membership.mem.{u_2, u_2} S (g x) ↔ Eq.{u_1 + 1} x p) ∧
                  ∀ (x : X), Membership.mem.{u_1, u_1} A x → Eq.{u_2 + 1} (g x) (f x)
'Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_single_intersection' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.GeometricDualMeridian.loop_nullhomotopic.{u_1} : ∀ {M : Type u_1}
  [inst : TopologicalSpace.{u_1} M] (S : Set.{u_1} M)
  (f : ContinuousMap.{0, u_1} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
  (p : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere)
  (h : ∀ (x : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere), Membership.mem.{u_1, u_1} S (f x) ↔ Eq.{1} x p)
  (x : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Puncture p)) (γ : Path.{0} x x),
  Path.Homotopic.{u_1}
    (Path.map.{0, u_1} γ
      (ContinuousMap.continuous.{0, u_1}
        (Poincare4D.CoreReembedding.GeometricDualMeridian.complementMap.{u_1} S f p h)))
    (Path.refl.{u_1} ((Poincare4D.CoreReembedding.GeometricDualMeridian.complementMap.{u_1} S f p h) x))
'Poincare4D.CoreReembedding.GeometricDualMeridian.loop_nullhomotopic' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.GeometricDualMeridian.chartMeridian_class_eq_one.{u_1} : ∀ {M : Type u_1}
  [inst : TopologicalSpace.{u_1} M] {r : ℝ} (hr : LT.lt.{0} 0 r)
  (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M)
  (hc :
    ∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)),
      Membership.mem.{0, 0}
        (PartialEquiv.source.{0, u_1}
          (PartialHomeomorph.toPartialEquiv.{0, u_1} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)))
        (Prod.mk.{0, 0} 0 ↑w))
  (S : Set.{u_1} M) (f : ContinuousMap.{0, u_1} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
  (σ :
    ContinuousMap.{0, 0} ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)
      ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere)
  (hσ : Function.Injective.{1, 1} ⇑σ)
  (h :
    ∀ (x : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
      Membership.mem.{u_1, u_1} S (f x) ↔ Eq.{1} x (σ (Poincare4D.CoreReembedding.GeometricDualMeridian.diskCenter hr)))
  (hpatch :
    ∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)),
      Eq.{u_1 + 1} (f (σ w)) (↑c (Prod.mk.{0, 0} 0 ↑w))),
  Eq.{u_1 + 1}
    ((FundamentalGroup.map.{0, u_1}
        (Poincare4D.CoreReembedding.GeometricDualMeridian.chartMeridian.{u_1} hr c hc S f σ hσ h hpatch) 0)
      (FundamentalGroup.fromPath.{0} ⟦Poincare4D.TwoKinkFundamentalGroup.standardCircleLoop⟧))
    1
'Poincare4D.CoreReembedding.GeometricDualMeridian.chartMeridian_class_eq_one' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.GeometricDualMeridian.tubeMeridian_last_kills.{u_1} : ∀ {M : Type u_1}
  [inst : TopologicalSpace.{u_1} M] {r : ℝ} (hr : LT.lt.{0} 0 r) (S : Set.{u_1} M)
  (F : ContinuousMap.{0, u_1} (Prod.{0, 0} ↑unitInterval ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)) M)
  (havoid :
    ∀ (t : ↑unitInterval) (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)),
      Ne.{1} (↑w) 0 → F (Prod.mk.{0, 0} t w) ∉ S)
  (f : ContinuousMap.{0, u_1} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
  (σ :
    ContinuousMap.{0, 0} ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)
      ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
  Function.Injective.{1, 1} ⇑σ →
    (∀ (x : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
        Membership.mem.{u_1, u_1} S (f x) ↔
          Eq.{1} x (σ (Poincare4D.CoreReembedding.GeometricDualMeridian.diskCenter hr))) →
      (∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk r)),
          Eq.{u_1 + 1} (F (Prod.mk.{0, 0} 0 w)) (f (σ w))) →
        ∀ (g : FundamentalGroup.{0} DifferentialGeometry.Topology.loopCircle 0),
          Eq.{u_1 + 1}
            ((FundamentalGroup.map.{0, u_1}
                (Poincare4D.CoreReembedding.GeometricDualMeridian.tubeMeridian.{u_1} hr S F havoid 1) 0)
              g)
            1
'Poincare4D.CoreReembedding.GeometricDualMeridian.tubeMeridian_last_kills' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
structure Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} {X : Type u_1} {M : Type u_2}
  [TopologicalSpace.{u_1} X] [TopologicalSpace.{u_2} M] (S : Set.{u_2} M) (f : ContinuousMap.{u_1, u_2} X M) :
  Type (max u_1 u_2)
number of parameters: 6
fields:
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} : ℝ
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.positive.{u_1,
    u_2} : LT.lt.{0} 0 (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self)
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1,
    u_2} : Set.{0}
      ↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base
          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self))
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.open_U.{u_1,
    u_2} : IsOpen.{0} (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self)
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.contains_boundary.{u_1,
    u_2} : Poincare4D.CoreReembedding.BoundaryWhitneyMove.boundaryRegion
        (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self) ⊆
      Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.disk.{u_1,
    u_2} : ContinuousMap.{0, u_2}
      (↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base
          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self)))
      M
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.collar.{u_1,
    u_2} : ContinuousMap.{0, u_2}
      (Prod.{0, 0} ↑(Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self)
        ↑(Metric.ball.{0} 0
            (HMul.hMul.{0, 0, 0} 2
              (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self))))
      M
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.zero.{u_1,
    u_2} : ∀ (p : ↑(Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self)),
      Eq.{u_2 + 1}
        ((Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.collar.{u_1, u_2} self)
          (Prod.mk.{0, 0} p (Subtype.mk.{1} 0 ⋯)))
        ((Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.disk.{u_1, u_2} self) ↑p)
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.stationary.{u_1,
    u_2} : ∀ (p : ↑(Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self))
      (z :
        ↑(Metric.ball.{0} 0
            (HMul.hMul.{0, 0, 0} 2
              (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self)))),
      Membership.mem.{u_2, u_2} S
          ((Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.collar.{u_1, u_2} self)
            (Prod.mk.{0, 0} p z)) ↔
        Membership.mem.{0, 0}
            (Poincare4D.CoreReembedding.BoundaryWhitneyMove.fixedArc
              (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self))
            ↑p ∧
          Eq.{1} (↑z).re 0
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.interior.{u_1,
    u_2} : ∀ p ∉ Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.U.{u_1, u_2} self,
      (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.disk.{u_1, u_2} self) p ∉ S
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1,
    u_2} : ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch
          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self)) →
      X
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.open_patch.{u_1,
    u_2} : Topology.IsOpenEmbedding.{0, u_1}
      (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} self)
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.moving.{u_1,
    u_2} : ∀
      (y :
        ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch
            (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.η.{u_1, u_2} self))),
      Eq.{u_2 + 1} (f (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{u_1, u_2} self y))
        ((Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.collar.{u_1, u_2} self)
          (Prod.mk.{0, 0}
            (Subtype.mk.{1} (Poincare4D.CoreReembedding.BoundaryWhitneyMove.basePoint ⋯ (Subtype.mk.{1} ↑y ⋯)) ⋯)
            (Poincare4D.CoreReembedding.BoundaryWhitneyMove.normalPoint ⋯ (Subtype.mk.{1} ↑y ⋯))))
constructor:
  Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.mk.{u_1, u_2} {X : Type u_1} {M : Type u_2}
    [TopologicalSpace.{u_1} X] [TopologicalSpace.{u_2} M] {S : Set.{u_2} M} {f : ContinuousMap.{u_1, u_2} X M} (η : ℝ)
    (positive : LT.lt.{0} 0 η) (U : Set.{0} ↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base η))
    (open_U : IsOpen.{0} U) (contains_boundary : Poincare4D.CoreReembedding.BoundaryWhitneyMove.boundaryRegion η ⊆ U)
    (disk : ContinuousMap.{0, u_2} (↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base η)) M)
    (collar : ContinuousMap.{0, u_2} (Prod.{0, 0} ↑U ↑(Metric.ball.{0} 0 (HMul.hMul.{0, 0, 0} 2 η))) M)
    (zero : ∀ (p : ↑U), Eq.{u_2 + 1} (collar (Prod.mk.{0, 0} p (Subtype.mk.{1} 0 ⋯))) (disk ↑p))
    (stationary :
      ∀ (p : ↑U) (z : ↑(Metric.ball.{0} 0 (HMul.hMul.{0, 0, 0} 2 η))),
        Membership.mem.{u_2, u_2} S (collar (Prod.mk.{0, 0} p z)) ↔
          Membership.mem.{0, 0} (Poincare4D.CoreReembedding.BoundaryWhitneyMove.fixedArc η) ↑p ∧ Eq.{1} (↑z).re 0)
    (interior : ∀ p ∉ U, disk p ∉ S) (patch : ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch η) → X)
    (open_patch : Topology.IsOpenEmbedding.{0, u_1} patch)
    (moving :
      ∀ (y : ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch η)),
        Eq.{u_2 + 1} (f (patch y))
          (collar
            (Prod.mk.{0, 0}
              (Subtype.mk.{1} (Poincare4D.CoreReembedding.BoundaryWhitneyMove.basePoint positive (Subtype.mk.{1} ↑y ⋯))
                ⋯)
              (Poincare4D.CoreReembedding.BoundaryWhitneyMove.normalPoint positive (Subtype.mk.{1} ↑y ⋯))))) :
    Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} S f
@Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.mk.{u_1,
    u_2} : {X : Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} X] →
      [inst_1 : TopologicalSpace.{u_2} M] →
        {S : Set.{u_2} M} →
          {f : ContinuousMap.{u_1, u_2} X M} →
            (η : ℝ) →
              (positive : LT.lt.{0} 0 η) →
                (U : Set.{0} ↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base η)) →
                  IsOpen.{0} U →
                    (contains_boundary : Poincare4D.CoreReembedding.BoundaryWhitneyMove.boundaryRegion η ⊆ U) →
                      (disk : ContinuousMap.{0, u_2} (↑(Poincare4D.CoreReembedding.BoundaryWhitneyMove.Base η)) M) →
                        (collar :
                            ContinuousMap.{0, u_2} (Prod.{0, 0} ↑U ↑(Metric.ball.{0} 0 (HMul.hMul.{0, 0, 0} 2 η))) M) →
                          (∀ (p : ↑U),
                              Eq.{u_2 + 1}
                                (collar
                                  (Prod.mk.{0, 0} p
                                    (Subtype.mk.{1} 0
                                      (Metric.mem_ball_self.{0}
                                        (mul_pos.{0}
                                          (Mathlib.Meta.NormNum.isNat_lt_true.{0}
                                            (Mathlib.Meta.NormNum.isNat_ofNat.{0} ℝ Nat.cast_zero.{0})
                                            (Mathlib.Meta.NormNum.isNat_ofNat.{0} ℝ (Eq.refl.{1} 2))
                                            (Eq.refl.{1} Bool.false))
                                          positive)))))
                                (disk ↑p)) →
                            (∀ (p : ↑U) (z : ↑(Metric.ball.{0} 0 (HMul.hMul.{0, 0, 0} 2 η))),
                                Membership.mem.{u_2, u_2} S (collar (Prod.mk.{0, 0} p z)) ↔
                                  Membership.mem.{0, 0} (Poincare4D.CoreReembedding.BoundaryWhitneyMove.fixedArc η) ↑p ∧
                                    Eq.{1} (↑z).re 0) →
                              (∀ p ∉ U, disk p ∉ S) →
                                (patch : ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch η) → X) →
                                  Topology.IsOpenEmbedding.{0, u_1} patch →
                                    (∀ (y : ↑(Poincare4D.CoreReembedding.SingularWhitneyMove.Patch η)),
                                        Eq.{u_2 + 1} (f (patch y))
                                          (collar
                                            (Prod.mk.{0, 0}
                                              (Subtype.mk.{1}
                                                (Poincare4D.CoreReembedding.BoundaryWhitneyMove.basePoint positive
                                                  (Subtype.mk.{1} (↑y) (Subtype.property.{1} y).right))
                                                (contains_boundary
                                                  (Poincare4D.CoreReembedding.BoundaryWhitneyMove.patch_base_mem
                                                    positive y)))
                                              (Poincare4D.CoreReembedding.BoundaryWhitneyMove.normalPoint positive
                                                (Subtype.mk.{1} (↑y) (Subtype.property.{1} y).right))))) →
                                      Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{u_1, u_2} S f
```

## GeneralPosition

```text
Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_relative_immersion : ∀
  (δ : ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient) (ρ : ℂ → ℝ),
  ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) δ →
    ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) ρ →
      HasCompactSupport.{0, 0} ρ →
        ∀ {S K : Set.{0} ℂ},
          IsClosed.{0} S →
            (∀ (z : ℂ), Membership.mem.{0, 0} S z → z ∉ K → Function.Injective.{1, 1} ⇑(fderiv.{0, 0, 0} ℝ δ z)) →
              (∀ (z : ℂ), Membership.mem.{0, 0} K z → Filter.EventuallyEq.{0, 0} (nhds.{0} z) ρ fun (x : ℂ) => 1) →
                ∀ {ε : ℝ},
                  LT.lt.{0} 0 ε →
                    ∃ (v : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient) (w :
                      Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                      LT.lt.{0} (Norm.norm.{0} v) ε ∧
                        LT.lt.{0} (Norm.norm.{0} w) ε ∧
                          ContDiff.{0, 0, 0} ℝ (↑Top.top.{0})
                              (Poincare4D.CoreReembedding.RelativeWhitneyImmersion.cutoffAffine δ ρ v w) ∧
                            (∀ (z : ℂ),
                                Membership.mem.{0, 0} S z →
                                  Function.Injective.{1, 1}
                                    ⇑(fderiv.{0, 0, 0} ℝ
                                        (Poincare4D.CoreReembedding.RelativeWhitneyImmersion.cutoffAffine δ ρ v w) z)) ∧
                              ∀ z ∉ tsupport.{0, 0} ρ,
                                Filter.EventuallyEq.{0, 0} (nhds.{0} z)
                                  (Poincare4D.CoreReembedding.RelativeWhitneyImmersion.cutoffAffine δ ρ v w) δ
'Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_relative_immersion' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.SimultaneousWhitneyPosition.exists_relative_simultaneous_filling.{u_1} : ∀ {ι : Type u_1}
  [Finite.{u_1 + 1} ι] (δ : ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient)
  (f : ι → ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
  Continuous.{0, 0} δ →
    (∀ (i : ι), ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) (f i)) →
      (∀ (i : ι), IsProperMap.{0, 0} (f i)) →
        ∀ (R : ℝ) {U N K : Set.{0} ℂ},
          IsOpen.{0} U →
            U ⊆ Metric.closedBall.{0} 0 R →
              IsCompact.{0} N →
                N ⊆ U →
                  ContDiffOn.{0, 0, 0} ℝ (↑Top.top.{0}) δ (Compl.compl.{0} N) →
                    (∀ (z : ℂ),
                        Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) z →
                          z ∉ U → Function.Injective.{1, 1} ⇑(fderiv.{0, 0, 0} ℝ δ z)) →
                      (∀ (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                          Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) p.1 →
                            Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) p.2 →
                              Ne.{1} p.1 p.2 →
                                p.1 ∉ U →
                                  p.2 ∉ U →
                                    Eq.{1} (δ p.1) (δ p.2) →
                                      Function.Bijective.{1, 1}
                                        ⇑(fderiv.{0, 0, 0} ℝ
                                            (Poincare4D.CoreReembedding.WhitneyGeneralPosition.difference δ δ) p)) →
                        IsCompact.{0} K →
                          K ⊆ U →
                            ∀ {ε : ℝ},
                              LT.lt.{0} 0 ε →
                                ∃ (g : ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                                  ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) g ∧
                                    (∀ (z : ℂ),
                                        Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) z →
                                          Function.Injective.{1, 1} ⇑(fderiv.{0, 0, 0} ℝ g z)) ∧
                                      (∀ (z : ℂ), LT.lt.{0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} (g z) (δ z))) ε) ∧
                                        (∀ (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                                            Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) p.1 →
                                              Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) p.2 →
                                                Ne.{1} p.1 p.2 →
                                                  Eq.{1} (g p.1) (g p.2) →
                                                    Function.Bijective.{1, 1}
                                                      ⇑(fderiv.{0, 0, 0} ℝ
                                                          (Poincare4D.CoreReembedding.WhitneyGeneralPosition.difference
                                                            g g)
                                                          p)) ∧
                                          (∃ (E : Set.{0} ℂ),
                                              Set.Finite.{0} E ∧
                                                E ⊆ Metric.closedBall.{0} 0 R ∧
                                                  ∀ (z : ℂ),
                                                    Membership.mem.{0, 0}
                                                        (SDiff.sdiff.{0} (Metric.closedBall.{0} 0 R) E) z →
                                                      ∀ (w : ℂ),
                                                        Membership.mem.{0, 0} (Metric.closedBall.{0} 0 R) w →
                                                          Eq.{1} (g w) (g z) → Eq.{1} w z) ∧
                                            (∀ (i : ι),
                                                Set.Finite.{0}
                                                  (Set.ofPred.{0}
                                                    fun
                                                      (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient) =>
                                                    Membership.mem.{0, 0} K p.1 ∧ Eq.{1} (g p.1) (f i p.2))) ∧
                                              (∀ (i : ι)
                                                  (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                                                  Membership.mem.{0, 0} K p.1 →
                                                    Eq.{1} (g p.1) (f i p.2) →
                                                      Function.Bijective.{1, 1}
                                                        ⇑(fderiv.{0, 0, 0} ℝ
                                                            (Poincare4D.CoreReembedding.WhitneyGeneralPosition.difference
                                                              g (f i))
                                                            p)) ∧
                                                ∃ (C : Set.{0} ℂ),
                                                  IsCompact.{0} C ∧
                                                    C ⊆ U ∧ ∀ z ∉ C, Filter.EventuallyEq.{0, 0} (nhds.{0} z) g δ
'Poincare4D.CoreReembedding.SimultaneousWhitneyPosition.exists_relative_simultaneous_filling' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
```

## Complement

```text
@Poincare4D.ComplementMeridians.WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks.{u_1, u_2, u_3,
    u_4} : ∀ {M : Type u_1} [inst : TopologicalSpace.{u_1} M] {ι : Type u_2} [Finite.{u_2 + 1} ι] [T2Space.{u_1} M]
  [ConnectedSpace.{u_1} M] [LocallyPathConnectedSpace.{u_1} M] {E : Type u_3} [inst_5 : NormedAddCommGroup.{u_3} E]
  [inst_6 : NormedSpace.{0, u_3} ℝ E] {N : Type u_4} [inst_7 : TopologicalSpace.{u_4} N] [ChartedSpace.{u_3, u_4} E N]
  [ConnectedSpace.{u_4} N],
  LT.lt.{u_3 + 1} 1 (Module.rank.{0, u_3} ℝ E) →
    ∀ (f : ContinuousMap.{u_4, u_1} N M) {D : Set.{u_4} N},
      Set.Finite.{u_4} D →
        IsClosed.{u_1} (Set.range.{u_1, u_4 + 1} ⇑f) →
          (∀ x ∉ D,
              ∃ (r : ℝ) (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M),
                LT.lt.{0} 0 r ∧
                  Metric.ball.{0} 0 r ⊆
                      PartialEquiv.source.{0, u_1}
                        (PartialHomeomorph.toPartialEquiv.{0, u_1}
                          (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)) ∧
                    (∀ (p : Prod.{0, 0} ℂ ℂ),
                        Membership.mem.{0, 0} (Metric.ball.{0} 0 r) p →
                          (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_4 + 1} ⇑f) (↑c p) ↔ Eq.{1} p.2 0)) ∧
                      Membership.mem.{u_1, u_1} (Set.image.{0, u_1} (↑c) (Metric.ball.{0} 0 r)) (f x)) →
            (∀ (x : M),
                Membership.mem.{u_1, u_1} (Set.range.{u_1, u_4 + 1} ⇑f) x →
                  ∃ (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M) (crossing : Bool),
                    Membership.mem.{0, 0}
                        (PartialEquiv.source.{0, u_1}
                          (PartialHomeomorph.toPartialEquiv.{0, u_1}
                            (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)))
                        0 ∧
                      Eq.{u_1 + 1} (↑c 0) x ∧
                        ∀ (p : Prod.{0, 0} ℂ ℂ),
                          Membership.mem.{0, 0}
                              (PartialEquiv.source.{0, u_1}
                                (PartialHomeomorph.toPartialEquiv.{0, u_1}
                                  (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)))
                              p →
                            (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_4 + 1} ⇑f) (↑c p) ↔
                              Membership.mem.{0, 0} (Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing)
                                p)) →
              ∀ q ∉ D,
                ∀ {r : ℝ},
                  LT.lt.{0} 0 r →
                    ∀ (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M),
                      Metric.ball.{0} 0 r ⊆
                          PartialEquiv.source.{0, u_1}
                            (PartialHomeomorph.toPartialEquiv.{0, u_1}
                              (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)) →
                        (∀ (p : Prod.{0, 0} ℂ ℂ),
                            Membership.mem.{0, 0} (Metric.ball.{0} 0 r) p →
                              (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_4 + 1} ⇑f) (↑c p) ↔ Eq.{1} p.2 0)) →
                          Eq.{u_1 + 1} (f q) (↑c 0) →
                            ∀ (a : ↑(Poincare4D.CoreReembedding.NormalCrossingMeridians.Radius r))
                              (dual :
                                ContinuousMap.{0, u_1} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
                              (σ :
                                ContinuousMap.{0, 0} ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)
                                  ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                              Function.Injective.{1, 1} ⇑σ →
                                ∀
                                  (d :
                                    ι →
                                      Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.{0, u_1}
                                        (Set.range.{u_1, u_4 + 1} ⇑f) dual),
                                  (Pairwise.{u_2} fun (i k : ι) =>
                                      Disjoint.{0}
                                        (Set.range.{0, 1}
                                          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{0,
                                              u_1}
                                            (d i)))
                                        (Set.range.{0, 1}
                                          (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{0,
                                              u_1}
                                            (d k)))) →
                                    (∀ (z : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                                        (∀ (i : ι),
                                              z ∉
                                                Set.range.{0, 1}
                                                  (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{0,
                                                      u_1}
                                                    (d i))) ∧
                                            Membership.mem.{u_1, u_1} (Set.range.{u_1, u_4 + 1} ⇑f) (dual z) ↔
                                          Eq.{1} z
                                            (σ
                                              (Poincare4D.CoreReembedding.GeometricDualMeridian.diskCenter
                                                (Subtype.property.{1} a).left))) →
                                      (∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)) (i : ι),
                                          σ w ∉
                                            Set.range.{0, 1}
                                              (Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.patch.{0,
                                                  u_1}
                                                (d i))) →
                                        (∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)),
                                            Eq.{u_1 + 1} (dual (σ w)) (↑c (Prod.mk.{0, 0} 0 ↑w))) →
                                          ∀ (x : ↑(Compl.compl.{u_1} (Set.range.{u_1, u_4 + 1} ⇑f))),
                                            Function.Bijective.{u_1 + 1, u_1 + 1}
                                              ⇑(FundamentalGroup.map.{u_1, u_1}
                                                  (DifferentialGeometry.Topology.VanKampen.subsetToAmbient.{u_1}
                                                    (Compl.compl.{u_1} (Set.range.{u_1, u_4 + 1} ⇑f)))
                                                  x)
'Poincare4D.ComplementMeridians.WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.ComplementMeridians.NormalImmersionComplement.complement_bijective_of_geometric_dual.{u_1, u_2,
    u_3} : ∀ {M : Type u_1} [inst : TopologicalSpace.{u_1} M] [T2Space.{u_1} M] [ConnectedSpace.{u_1} M]
  [LocallyPathConnectedSpace.{u_1} M] {E : Type u_2} [inst_4 : NormedAddCommGroup.{u_2} E]
  [inst_5 : NormedSpace.{0, u_2} ℝ E] {N : Type u_3} [inst_6 : TopologicalSpace.{u_3} N] [ChartedSpace.{u_2, u_3} E N]
  [ConnectedSpace.{u_3} N],
  LT.lt.{u_2 + 1} 1 (Module.rank.{0, u_2} ℝ E) →
    ∀ (f : ContinuousMap.{u_3, u_1} N M) {D : Set.{u_3} N},
      Set.Finite.{u_3} D →
        IsClosed.{u_1} (Set.range.{u_1, u_3 + 1} ⇑f) →
          (∀ x ∉ D,
              ∃ (r : ℝ) (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M),
                LT.lt.{0} 0 r ∧
                  Metric.ball.{0} 0 r ⊆
                      PartialEquiv.source.{0, u_1}
                        (PartialHomeomorph.toPartialEquiv.{0, u_1}
                          (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)) ∧
                    (∀ (p : Prod.{0, 0} ℂ ℂ),
                        Membership.mem.{0, 0} (Metric.ball.{0} 0 r) p →
                          (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_3 + 1} ⇑f) (↑c p) ↔ Eq.{1} p.2 0)) ∧
                      Membership.mem.{u_1, u_1} (Set.image.{0, u_1} (↑c) (Metric.ball.{0} 0 r)) (f x)) →
            (∀ (x : M),
                Membership.mem.{u_1, u_1} (Set.range.{u_1, u_3 + 1} ⇑f) x →
                  ∃ (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M) (crossing : Bool),
                    Membership.mem.{0, 0}
                        (PartialEquiv.source.{0, u_1}
                          (PartialHomeomorph.toPartialEquiv.{0, u_1}
                            (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)))
                        0 ∧
                      Eq.{u_1 + 1} (↑c 0) x ∧
                        ∀ (p : Prod.{0, 0} ℂ ℂ),
                          Membership.mem.{0, 0}
                              (PartialEquiv.source.{0, u_1}
                                (PartialHomeomorph.toPartialEquiv.{0, u_1}
                                  (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)))
                              p →
                            (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_3 + 1} ⇑f) (↑c p) ↔
                              Membership.mem.{0, 0} (Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing)
                                p)) →
              ∀ q ∉ D,
                ∀ {r : ℝ},
                  LT.lt.{0} 0 r →
                    ∀ (c : OpenPartialHomeomorph.{0, u_1} (Prod.{0, 0} ℂ ℂ) M),
                      Metric.ball.{0} 0 r ⊆
                          PartialEquiv.source.{0, u_1}
                            (PartialHomeomorph.toPartialEquiv.{0, u_1}
                              (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} c)) →
                        (∀ (p : Prod.{0, 0} ℂ ℂ),
                            Membership.mem.{0, 0} (Metric.ball.{0} 0 r) p →
                              (Membership.mem.{u_1, u_1} (Set.range.{u_1, u_3 + 1} ⇑f) (↑c p) ↔ Eq.{1} p.2 0)) →
                          Eq.{u_1 + 1} (f q) (↑c 0) →
                            ∀ (a : ↑(Poincare4D.CoreReembedding.NormalCrossingMeridians.Radius r))
                              (dual :
                                ContinuousMap.{0, u_1} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
                              (σ :
                                ContinuousMap.{0, 0} ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)
                                  ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                              Function.Injective.{1, 1} ⇑σ →
                                (∀ (z : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                                    Membership.mem.{u_1, u_1} (Set.range.{u_1, u_3 + 1} ⇑f) (dual z) ↔
                                      Eq.{1} z
                                        (σ
                                          (Poincare4D.CoreReembedding.GeometricDualMeridian.diskCenter
                                            (Subtype.property.{1} a).left))) →
                                  (∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)),
                                      Eq.{u_1 + 1} (dual (σ w)) (↑c (Prod.mk.{0, 0} 0 ↑w))) →
                                    ∀ (x : ↑(Compl.compl.{u_1} (Set.range.{u_1, u_3 + 1} ⇑f))),
                                      Function.Bijective.{u_1 + 1, u_1 + 1}
                                        ⇑(FundamentalGroup.map.{u_1, u_1}
                                            (DifferentialGeometry.Topology.VanKampen.subsetToAmbient.{u_1}
                                              (Compl.compl.{u_1} (Set.range.{u_1, u_3 + 1} ⇑f)))
                                            x)
'Poincare4D.ComplementMeridians.NormalImmersionComplement.complement_bijective_of_geometric_dual' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
```

## DifferentialDual

```text
@Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData.{u_1,
    u_2} : {N : Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} N] → [inst_1 : TopologicalSpace.{u_2} M] → ContinuousMap.{u_1, u_2} N M → M → Prop
'Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData.{u_1,
    u_2} : {N : Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} N] → [inst_1 : TopologicalSpace.{u_2} M] → ContinuousMap.{u_1, u_2} N M → M → Prop
'Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.complement_bijective_of_differential_geometric_dual.{u_1,
    u_2} : ∀ {N : Type u_1} {M : Type u_2} [inst : TopologicalSpace.{u_1} N] [inst_1 : TopologicalSpace.{u_2} M]
  [T2Space.{u_2} M] [ConnectedSpace.{u_2} M] [LocallyPathConnectedSpace.{u_2} M] [ChartedSpace.{0, u_1} ℂ N]
  [ConnectedSpace.{u_1} N] (f : ContinuousMap.{u_1, u_2} N M),
  IsProperMap.{u_1, u_2} ⇑f →
    ∀ {D : Set.{u_1} N},
      Set.Finite.{u_1} D →
        (∀ x ∉ D,
            Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData.{u_1, u_2} f
              (f x)) →
          (∀ (x : N),
              Membership.mem.{u_1, u_1} D x →
                Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData.{u_1, u_2} f
                  (f x)) →
            ∀ q ∉ D,
              ∀ {r : ℝ},
                LT.lt.{0} 0 r →
                  ∀ (c : OpenPartialHomeomorph.{0, u_2} Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.Ambient M),
                    Metric.ball.{0} 0 r ⊆
                        PartialEquiv.source.{0, u_2}
                          (PartialHomeomorph.toPartialEquiv.{0, u_2}
                            (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_2} c)) →
                      (∀ (p : Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.Ambient),
                          Membership.mem.{0, 0} (Metric.ball.{0} 0 r) p →
                            (Membership.mem.{u_2, u_2} (Set.range.{u_2, u_1 + 1} ⇑f) (↑c p) ↔ Eq.{1} p.2 0)) →
                        Eq.{u_2 + 1} (f q) (↑c 0) →
                          ∀ (a : ↑(Poincare4D.CoreReembedding.NormalCrossingMeridians.Radius r))
                            (dual : ContinuousMap.{0, u_2} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
                            (σ :
                              ContinuousMap.{0, 0} ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)
                                ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                            Function.Injective.{1, 1} ⇑σ →
                              (∀ (z : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                                  Membership.mem.{u_2, u_2} (Set.range.{u_2, u_1 + 1} ⇑f) (dual z) ↔
                                    Eq.{1} z
                                      (σ
                                        (Poincare4D.CoreReembedding.GeometricDualMeridian.diskCenter
                                          (Subtype.property.{1} a).left))) →
                                (∀ (w : ↑(Poincare4D.CoreReembedding.GeometricDualMeridian.Disk ↑a)),
                                    Eq.{u_2 + 1} (dual (σ w)) (↑c (Prod.mk.{0, 0} 0 ↑w))) →
                                  ∀ (x : ↑(Compl.compl.{u_2} (Set.range.{u_2, u_1 + 1} ⇑f))),
                                    Function.Bijective.{u_2 + 1, u_2 + 1}
                                      ⇑(FundamentalGroup.map.{u_2, u_2}
                                          (DifferentialGeometry.Topology.VanKampen.subsetToAmbient.{u_2}
                                            (Compl.compl.{u_2} (Set.range.{u_2, u_1 + 1} ⇑f)))
                                          x)
'Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.complement_bijective_of_differential_geometric_dual' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreNormalImmersionAtlas.TransverseDualSeed.complement_bijective_of_transverse_dual.{u_1,
    u_2} : ∀ {N : Type u_1} {M : Type u_2} [inst : TopologicalSpace.{u_1} N] [inst_1 : TopologicalSpace.{u_2} M]
  [T2Space.{u_2} M] [ConnectedSpace.{u_2} M] [LocallyPathConnectedSpace.{u_2} M] [ChartedSpace.{0, u_1} ℂ N]
  [ConnectedSpace.{u_1} N] (f : ContinuousMap.{u_1, u_2} N M),
  IsProperMap.{u_1, u_2} ⇑f →
    ∀ {D : Set.{u_1} N},
      Set.Finite.{u_1} D →
        (∀ x ∉ D,
            Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData.{u_1, u_2} f
              (f x)) →
          (∀ (x : N),
              Membership.mem.{u_1, u_1} D x →
                Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData.{u_1, u_2} f
                  (f x)) →
            ∀ (dual : ContinuousMap.{0, u_2} (↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere) M)
              (a : OpenPartialHomeomorph.{0, u_1} ℂ N)
              (b : OpenPartialHomeomorph.{0, 0} ℂ ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere)
              (c : OpenPartialHomeomorph.{0, u_2} Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.Ambient M),
              Membership.mem.{0, 0}
                  (PartialEquiv.source.{0, u_1}
                    (PartialHomeomorph.toPartialEquiv.{0, u_1} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} a)))
                  0 →
                Membership.mem.{0, 0}
                    (PartialEquiv.source.{0, 0}
                      (PartialHomeomorph.toPartialEquiv.{0, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} b)))
                    0 →
                  Membership.mem.{0, 0}
                      (PartialEquiv.source.{0, u_2}
                        (PartialHomeomorph.toPartialEquiv.{0, u_2}
                          (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_2} c)))
                      0 →
                    ↑a 0 ∉ D →
                      Eq.{u_2 + 1} (f (↑a 0)) (↑c 0) →
                        Eq.{u_2 + 1} (dual (↑b 0)) (↑c 0) →
                          (∀ (z : ↑Poincare4D.CoreReembedding.GeometricDualMeridian.Sphere),
                              Membership.mem.{u_2, u_2} (Set.range.{u_2, u_1 + 1} ⇑f) (dual z) ↔ Eq.{1} z (↑b 0)) →
                            ContDiffAt.{0, 0, 0} ℝ 1
                                (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f a
                                  c)
                                0 →
                              ContDiffAt.{0, 0, 0} ℝ 1
                                  (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{0, u_2} dual
                                    b c)
                                  0 →
                                Function.Bijective.{1, 1}
                                    ⇑(ContinuousLinearMap.coprod.{0, 0, 0, 0}
                                        (fderiv.{0, 0, 0} ℝ
                                          (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1,
                                              u_2}
                                            f a c)
                                          0)
                                        (fderiv.{0, 0, 0} ℝ
                                          (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{0,
                                              u_2}
                                            dual b c)
                                          0)) →
                                  ∀ (x : ↑(Compl.compl.{u_2} (Set.range.{u_2, u_1 + 1} ⇑f))),
                                    Function.Bijective.{u_2 + 1, u_2 + 1}
                                      ⇑(FundamentalGroup.map.{u_2, u_2}
                                          (DifferentialGeometry.Topology.VanKampen.subsetToAmbient.{u_2}
                                            (Compl.compl.{u_2} (Set.range.{u_2, u_1 + 1} ⇑f)))
                                          x)
'Poincare4D.CoreNormalImmersionAtlas.TransverseDualSeed.complement_bijective_of_transverse_dual' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
def Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData.{u_1, u_2} : {N :
    Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} N] → [inst_1 : TopologicalSpace.{u_2} M] → ContinuousMap.{u_1, u_2} N M → M → Prop :=
fun {N : Type u_1} {M : Type u_2} [TopologicalSpace.{u_1} N] [TopologicalSpace.{u_2} M]
    (f : ContinuousMap.{u_1, u_2} N M) (y : M) =>
  ∃ (a : OpenPartialHomeomorph.{0, u_1} ℂ N) (c :
    OpenPartialHomeomorph.{0, u_2} Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.Ambient M),
    Membership.mem.{0, 0}
        (PartialEquiv.source.{0, u_1}
          (PartialHomeomorph.toPartialEquiv.{0, u_1} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} a)))
        0 ∧
      Membership.mem.{0, 0}
          (PartialEquiv.source.{0, u_2}
            (PartialHomeomorph.toPartialEquiv.{0, u_2} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_2} c)))
          0 ∧
        Eq.{u_2 + 1} (f (↑a 0)) y ∧
          Eq.{u_2 + 1} (↑c 0) y ∧
            (∀ (x : N), Eq.{u_2 + 1} (f x) y → Eq.{u_1 + 1} x (↑a 0)) ∧
              ContDiffAt.{0, 0, 0} ℝ 1
                  (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f a c) 0 ∧
                Function.Injective.{1, 1}
                  ⇑(fderiv.{0, 0, 0} ℝ
                      (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f a c) 0)
def Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData.{u_1, u_2} : {N :
    Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace.{u_1} N] → [inst_1 : TopologicalSpace.{u_2} M] → ContinuousMap.{u_1, u_2} N M → M → Prop :=
fun {N : Type u_1} {M : Type u_2} [TopologicalSpace.{u_1} N] [TopologicalSpace.{u_2} M]
    (f : ContinuousMap.{u_1, u_2} N M) (y : M) =>
  ∃ (a : OpenPartialHomeomorph.{0, u_1} ℂ N) (b : OpenPartialHomeomorph.{0, u_1} ℂ N) (c :
    OpenPartialHomeomorph.{0, u_2} Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.Ambient M),
    Membership.mem.{0, 0}
        (PartialEquiv.source.{0, u_1}
          (PartialHomeomorph.toPartialEquiv.{0, u_1} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} a)))
        0 ∧
      Membership.mem.{0, 0}
          (PartialEquiv.source.{0, u_1}
            (PartialHomeomorph.toPartialEquiv.{0, u_1} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_1} b)))
          0 ∧
        Membership.mem.{0, 0}
            (PartialEquiv.source.{0, u_2}
              (PartialHomeomorph.toPartialEquiv.{0, u_2} (OpenPartialHomeomorph.toPartialHomeomorph.{0, u_2} c)))
            0 ∧
          Eq.{u_2 + 1} (f (↑a 0)) y ∧
            Eq.{u_2 + 1} (f (↑b 0)) y ∧
              Eq.{u_2 + 1} (↑c 0) y ∧
                (∀ (x : N), Eq.{u_2 + 1} (f x) y → Eq.{u_1 + 1} x (↑a 0) ∨ Eq.{u_1 + 1} x (↑b 0)) ∧
                  ContDiffAt.{0, 0, 0} ℝ 1
                      (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f a c) 0 ∧
                    ContDiffAt.{0, 0, 0} ℝ 1
                        (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f b c) 0 ∧
                      Function.Bijective.{1, 1}
                        ⇑(ContinuousLinearMap.coprod.{0, 0, 0, 0}
                            (fderiv.{0, 0, 0} ℝ
                              (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f a c)
                              0)
                            (fderiv.{0, 0, 0} ℝ
                              (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates.{u_1, u_2} f b c)
                              0))
```

## CassonModels

```text
Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair : ∀ (sign : Fin 1 → Bool),
  ∃ (H :
    Homeomorph.{0, 0} (Poincare4D.FiniteSingleCancellation.Filled sign)
      Poincare4D.CassonFiniteStandardPair.OriginalCompactHandle),
    ∀ (p : Poincare4D.FiniteKinkPorts.OuterTorus 1),
      Eq.{1} (H (Poincare4D.CassonFiniteStandardPair.correctedInclusion sign p))
        (Prod.mk.{0, 0} (Subtype.mk.{1} (↑p.1) (Metric.sphere_subset_closedBall.{0} (Subtype.property.{1} p.1))) p.2)
'Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CassonMarkedFamily.Arbitrary.exists_two_level_finite_marked_pair : ∀ {n : ℕ} (parentSign : Fin n → Bool)
  (count : Fin n → ℕ) (childSign : (i : Fin n) → Fin (count i) → Bool),
  ∃ (H :
    Homeomorph.{0, 0} (Poincare4D.CassonMarkedFamily.Arbitrary.CappedChildrenSource parentSign count childSign)
      (Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle n)),
    ∀ (a : Poincare4D.FiniteKinkPorts.OuterTorus n),
      Eq.{1}
        (H
          ((Poincare4D.CassonMarkedFamily.Arbitrary.sourceParentInclusion parentSign count childSign)
            (Poincare4D.FiniteCorrectedOuterMark.correctedMark parentSign a)))
        (Prod.mk.{0, 0} (Subtype.mk.{1} (↑a.1) (Metric.sphere_subset_closedBall.{0} (Subtype.property.{1} a.1))) a.2)
'Poincare4D.CassonMarkedFamily.Arbitrary.exists_two_level_finite_marked_pair' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.InfiniteBranchingPlumbingTower.system : (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) →
  DifferentialGeometry.SeqSystem.{0} fun (n : ℕ) => ↑(Poincare4D.InfiniteBranchingPlumbingTower.OpenStage T n)
'Poincare4D.InfiniteBranchingPlumbingTower.system' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.InfiniteBranchingPlumbingTower.compact_subset_wholeInclusion : ∀
  (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
  {K : Set.{0} (Poincare4D.InfiniteBranchingPlumbingTower.Limit T)},
  IsCompact.{0} K → ∃ (n : ℕ), K ⊆ Set.range.{0, 1} ⇑(Poincare4D.InfiniteBranchingPlumbingTower.wholeInclusion T n)
'Poincare4D.InfiniteBranchingPlumbingTower.compact_subset_wholeInclusion' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.InfiniteBranchingPlumbingTower.Interior.isManifold_zero : ∀
  (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree),
  IsManifold.{0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.InfiniteBranchingPlumbingTower.Interior.E4) 0
    ↑(Poincare4D.InfiniteBranchingPlumbingTower.Interior.Space T)
'Poincare4D.InfiniteBranchingPlumbingTower.Interior.isManifold_zero' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph : (T :
    Poincare4D.FiniteBranchingPlumbingTower.LevelTree) →
  Homeomorph.{0, 0} (Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T)
    ↑(Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T)
'Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreCassonTarget.CandidatePairStandard : Poincare4D.CoreCassonTarget.Tree → Prop
'Poincare4D.CoreCassonTarget.CandidatePairStandard' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreCassonTarget.CandidateMarkedStandard : Poincare4D.CoreCassonTarget.Tree → Prop
'Poincare4D.CoreCassonTarget.CandidateMarkedStandard' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard : Prop
'Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
def Poincare4D.CoreCassonTarget.CandidatePairStandard : Poincare4D.CoreCassonTarget.Tree → Prop :=
fun (T : Poincare4D.CoreCassonTarget.Tree) =>
  ∃ (h :
    Homeomorph.{0, 0} (↑(Poincare4D.CoreCassonTarget.CandidateCassonSpace T))
      (Poincare4D.CoreCassonTarget.StandardOpenHandle T)),
    Eq.{1} (Set.image.{0, 0} (⇑h) (Set.range.{0, 1} ⇑(Poincare4D.CoreCassonTarget.attachingMap T)))
      (Set.range.{0, 1} ⇑(Poincare4D.CoreCassonTarget.standardAttachingMap T))
def Poincare4D.CoreCassonTarget.CandidateMarkedStandard : Poincare4D.CoreCassonTarget.Tree → Prop :=
fun (T : Poincare4D.CoreCassonTarget.Tree) =>
  ∃ (h :
    Homeomorph.{0, 0} (↑(Poincare4D.CoreCassonTarget.CandidateCassonSpace T))
      (Poincare4D.CoreCassonTarget.StandardOpenHandle T)),
    ∀ (a : Poincare4D.CoreCassonTarget.OpenAttachingRegion T),
      Eq.{1} (h ((Poincare4D.CoreCassonTarget.attachingMap T) a))
        ((Poincare4D.CoreCassonTarget.standardAttachingMap T) a)
def Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard : Prop :=
∀ (T : Poincare4D.CoreCassonTarget.Tree),
  Poincare4D.CoreCassonTarget.NoTerminalVertices T → Poincare4D.CoreCassonTarget.CandidatePairStandard T
structure Poincare4D.FiniteBranchingPlumbingTower.LevelTree : Type
number of parameters: 0
fields:
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.width : ℕ → ℕ
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.width_zero : Eq.{1} (self.width 0) 1
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.kinkCount : (d : ℕ) → Fin (self.width d) → ℕ
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.sign : (d : ℕ) →
      (v : Fin (self.width d)) → Fin (self.kinkCount d v) → Bool
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.children : (d : ℕ) →
      Equiv.{1, 1} (Fin (self.width (HAdd.hAdd.{0, 0, 0} d 1))) ((v : Fin (self.width d)) × Fin (self.kinkCount d v))
constructor:
  Poincare4D.FiniteBranchingPlumbingTower.LevelTree.mk (width : ℕ → ℕ) (width_zero : Eq.{1} (width 0) 1)
    (kinkCount : (d : ℕ) → Fin (width d) → ℕ) (sign : (d : ℕ) → (v : Fin (width d)) → Fin (kinkCount d v) → Bool)
    (children :
      (d : ℕ) → Equiv.{1, 1} (Fin (width (HAdd.hAdd.{0, 0, 0} d 1))) ((v : Fin (width d)) × Fin (kinkCount d v))) :
    Poincare4D.FiniteBranchingPlumbingTower.LevelTree
```

## WholeMoveAdapter

```text
Poincare4D.CoreReembedding.WhitneyChartTransport.exists_move : ∀
  (c :
    OpenPartialHomeomorph.{0, 0} Poincare4D.CoreReembedding.WhitneyChartTransport.Standard
      Poincare4D.KinkyPlumbing.Ambient),
  ContDiffOn.{0, 0, 0} ℝ (↑Top.top.{0}) (↑c)
      (PartialEquiv.source.{0, 0}
        (PartialHomeomorph.toPartialEquiv.{0, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c))) →
    ContDiffOn.{0, 0, 0} ℝ (↑Top.top.{0}) (↑(OpenPartialHomeomorph.symm.{0, 0} c))
        (PartialEquiv.target.{0, 0}
          (PartialHomeomorph.toPartialEquiv.{0, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c))) →
      ∀ {η : ℝ},
        LT.lt.{0} 0 η →
          Poincare4D.ReferenceWhitneyIsotopy.whitneyDom 4 η ⊆
              PartialEquiv.source.{0, 0}
                (PartialHomeomorph.toPartialEquiv.{0, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c)) →
            ∃ (C : Set.{0} Poincare4D.KinkyPlumbing.Ambient),
              IsCompact.{0} C ∧
                C ⊆
                    PartialEquiv.target.{0, 0}
                      (PartialHomeomorph.toPartialEquiv.{0, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c)) ∧
                  C ⊆ Set.image.{0, 0} (↑c) (Poincare4D.ReferenceWhitneyIsotopy.whitneyDom 4 η) ∧
                    ∃ (Φ :
                      ℝ →
                        Diffeomorph.{0, 0, 0, 0, 0, 0, 0}
                          (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
                          (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
                          Poincare4D.KinkyPlumbing.Ambient Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0}),
                      (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) =>
                          (Φ p.1) p.2) ∧
                        (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) =>
                            (Diffeomorph.symm.{0, 0, 0, 0, 0, 0, 0} (Φ p.1)) p.2) ∧
                          (∀ (t : ℝ),
                              ∀ x ∉ C,
                                Eq.{1} ((Φ t) x) x ∧ Eq.{1} ((Diffeomorph.symm.{0, 0, 0, 0, 0, 0, 0} (Φ t)) x) x) ∧
                            (∀ (t : ℝ), LE.le.{0} t 0 → ∀ (x : Poincare4D.KinkyPlumbing.Ambient), Eq.{1} ((Φ t) x) x) ∧
                              (∀ (t : ℝ),
                                  LE.le.{0} 1 t →
                                    ∀ (x : Poincare4D.KinkyPlumbing.Ambient), Eq.{1} ((Φ t) x) ((Φ 1) x)) ∧
                                (∀ (t : ℝ),
                                    Set.MapsTo.{0, 0} (⇑(Φ t))
                                      (PartialEquiv.target.{0, 0}
                                        (PartialHomeomorph.toPartialEquiv.{0, 0}
                                          (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c)))
                                      (PartialEquiv.target.{0, 0}
                                        (PartialHomeomorph.toPartialEquiv.{0, 0}
                                          (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c)))) ∧
                                  Disjoint.{0}
                                    (Set.image.{0, 0} (⇑(Φ 1))
                                      (Set.image.{0, 0} (↑c)
                                        (Inter.inter.{0} (Poincare4D.ReferenceWhitneyIsotopy.whitneyA 4 2)
                                          (PartialEquiv.source.{0, 0}
                                            (PartialHomeomorph.toPartialEquiv.{0, 0}
                                              (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c))))))
                                    (Set.image.{0, 0} (↑c)
                                      (Inter.inter.{0} (Poincare4D.ReferenceWhitneyIsotopy.whitneyB 4 2)
                                        (PartialEquiv.source.{0, 0}
                                          (PartialHomeomorph.toPartialEquiv.{0, 0}
                                            (OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} c)))))
'Poincare4D.CoreReembedding.WhitneyChartTransport.exists_move' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreReembedding.WhitneyWholeImmersion.contDiff_moved : ∀ (s : ℝ)
  (Φ :
    ℝ →
      Diffeomorph.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
        (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) Poincare4D.KinkyPlumbing.Ambient
        Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0}),
  (ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) => (Φ p.1) p.2) →
    ∀ {C : Set.{0} Poincare4D.KinkyPlumbing.Ambient},
      IsClosed.{0} C →
        (∀ (t : ℝ), ∀ x ∉ C, Eq.{1} ((Φ t) x) x) →
          (∀ (z : Poincare4D.KinkyPlumbing.Plane),
              Eq.{1} z.re 0 → Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z ∉ C) →
            ContDiff.{0, 0, 0} ℝ ↑Top.top.{0} fun (p : Prod.{0, 0} ℝ Poincare4D.KinkyPlumbing.Plane) =>
              Poincare4D.CoreReembedding.WhitneyWholeImmersion.moved s Φ p.1 p.2
'Poincare4D.CoreReembedding.WhitneyWholeImmersion.contDiff_moved' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreReembedding.WhitneyWholeImmersion.isImmersionAt_moved : ∀ (s : ℝ)
  (Φ :
    ℝ →
      Diffeomorph.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
        (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) Poincare4D.KinkyPlumbing.Ambient
        Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0})
  {C : Set.{0} Poincare4D.KinkyPlumbing.Ambient},
  IsClosed.{0} C →
    (∀ (t : ℝ), ∀ x ∉ C, Eq.{1} ((Φ t) x) x) →
      (∀ (z : Poincare4D.KinkyPlumbing.Plane),
          Eq.{1} z.re 0 → Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z ∉ C) →
        ∀ (t : ℝ) (z : Poincare4D.KinkyPlumbing.Plane),
          Manifold.IsImmersionAt.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Plane)
            (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) (↑Top.top.{0})
            (Poincare4D.CoreReembedding.WhitneyWholeImmersion.moved s Φ t) z
'Poincare4D.CoreReembedding.WhitneyWholeImmersion.isImmersionAt_moved' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreReembedding.WhitneyWholeImmersion.injective_moved_final : ∀ (s : ℝ)
  (Φ :
    ℝ →
      Diffeomorph.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
        (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) Poincare4D.KinkyPlumbing.Ambient
        Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0})
  {C A B : Set.{0} Poincare4D.KinkyPlumbing.Ambient},
  (∀ (t : ℝ), ∀ x ∉ C, Eq.{1} ((Φ t) x) x) →
    (∀ (z : Poincare4D.KinkyPlumbing.Plane),
        LT.lt.{0} 0 z.re →
          Membership.mem.{0, 0} C (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z) →
            Membership.mem.{0, 0} A (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z)) →
      (∀ (z : Poincare4D.KinkyPlumbing.Plane),
          LE.le.{0} z.re 0 →
            Membership.mem.{0, 0} C (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z) →
              Membership.mem.{0, 0} B (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z)) →
        (∀ (z w : Poincare4D.KinkyPlumbing.Plane),
            LT.lt.{0} 0 z.re →
              LE.le.{0} w.re 0 →
                Eq.{1} (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z)
                    (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) w) →
                  Membership.mem.{0, 0} A (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) z) ∧
                    Membership.mem.{0, 0} B
                      (Poincare4D.CoreReembedding.ConnectedFinger.map (HPow.hPow.{0, 0, 0} s 2) w)) →
          Disjoint.{0} (Set.image.{0, 0} (⇑(Φ 1)) A) B →
            Function.Injective.{1, 1} (Poincare4D.CoreReembedding.WhitneyWholeImmersion.moved s Φ 1)
'Poincare4D.CoreReembedding.WhitneyWholeImmersion.injective_moved_final' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.CoreReembedding.WhitneyWholeImmersion.proper_moved : ∀ (s : ℝ)
  (Φ :
    ℝ →
      Diffeomorph.{0, 0, 0, 0, 0, 0, 0} (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient)
        (modelWithCornersSelf.{0, 0} ℝ Poincare4D.KinkyPlumbing.Ambient) Poincare4D.KinkyPlumbing.Ambient
        Poincare4D.KinkyPlumbing.Ambient ↑Top.top.{0})
  {C : Set.{0} Poincare4D.KinkyPlumbing.Ambient},
  IsCompact.{0} C →
    (∀ (t : ℝ), ∀ x ∉ C, Eq.{1} ((Φ t) x) x) →
      ∀ (t : ℝ),
        Continuous.{0, 0} (Poincare4D.CoreReembedding.WhitneyWholeImmersion.moved s Φ t) →
          IsProperMap.{0, 0} (Poincare4D.CoreReembedding.WhitneyWholeImmersion.moved s Φ t)
'Poincare4D.CoreReembedding.WhitneyWholeImmersion.proper_moved' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.CoreReembedding.RelativeWhitneyFilling.exists_relative_patch_filling.{u_1} : ∀ {ι : Type u_1}
  [Finite.{u_1 + 1} ι] (δ : ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient)
  (f : ι → ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
  ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) δ →
    (∀ (i : ι), ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) (f i)) →
      ∀ {S U K : Set.{0} ℂ},
        IsCompact.{0} S →
          IsOpen.{0} U →
            U ⊆ S →
              (∀ (z : ℂ), Membership.mem.{0, 0} S z → z ∉ U → Function.Injective.{1, 1} ⇑(fderiv.{0, 0, 0} ℝ δ z)) →
                IsCompact.{0} K →
                  K ⊆ U →
                    ∀ (L : ι → Set.{0} ℂ),
                      (∀ (i : ι), IsCompact.{0} (L i)) →
                        ∀ {ε : ℝ},
                          LT.lt.{0} 0 ε →
                            ∃ (g : ℂ → Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                              ContDiff.{0, 0, 0} ℝ (↑Top.top.{0}) g ∧
                                (∀ (z : ℂ),
                                    Membership.mem.{0, 0} S z → Function.Injective.{1, 1} ⇑(fderiv.{0, 0, 0} ℝ g z)) ∧
                                  (∀ (z : ℂ), LT.lt.{0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} (g z) (δ z))) ε) ∧
                                    (∀ (i : ι),
                                        Set.Finite.{0}
                                          (Set.ofPred.{0}
                                            fun (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient) =>
                                            Membership.mem.{0, 0} K p.1 ∧
                                              Membership.mem.{0, 0} (L i) p.2 ∧ Eq.{1} (g p.1) (f i p.2))) ∧
                                      (∀ (i : ι) (p : Poincare4D.CoreReembedding.WhitneyGeneralPosition.Ambient),
                                          Membership.mem.{0, 0} K p.1 →
                                            Eq.{1} (g p.1) (f i p.2) →
                                              Function.Bijective.{1, 1}
                                                ⇑(fderiv.{0, 0, 0} ℝ
                                                    (Poincare4D.CoreReembedding.WhitneyGeneralPosition.difference g
                                                      (f i))
                                                    p)) ∧
                                        ∃ (C : Set.{0} ℂ),
                                          IsCompact.{0} C ∧ C ⊆ U ∧ ∀ z ∉ C, Filter.EventuallyEq.{0, 0} (nhds.{0} z) g δ
'Poincare4D.CoreReembedding.RelativeWhitneyFilling.exists_relative_patch_filling' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
```

## CurrentCoface

```text
Poincare4D.ActualSignedRamifiedDesignBridge.coface_boundary_checkpoint : Poincare4D.ActualSignedRamifiedDesignBridge.CofaceBoundaryCheckpoint
'Poincare4D.ActualSignedRamifiedDesignBridge.coface_boundary_checkpoint' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
@Poincare4D.ActualSignedRamifiedDesignBridge.finitePair_childPoint_mem_boundary_iff : ∀ {n : ℕ} (sign : Fin n → Bool)
  (k : Fin n) {x : Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle 0},
  LT.lt.{0} (Norm.norm.{0} ↑x.1) (Poincare4D.FiniteKinkPorts.outerRadius 0) →
    (Membership.mem.{0, 0} (Poincare4D.ActualSignedRamifiedDesignBridge.boundarySet n)
        ((Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair sign)
          (Poincare4D.ActualSignedRamifiedDesignBridge.childPoint sign k x)) ↔
      Eq.{1} (Norm.norm.{0} ↑x.2) Poincare4D.GlobalSelfPlumbing.normalRadius)
'Poincare4D.ActualSignedRamifiedDesignBridge.finitePair_childPoint_mem_boundary_iff' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.ActualSignedRamifiedDesignBridge.framedFaceStatement_witness_iff : ∀ (s : Bool)
  (Q :
    Homeomorph.{0, 0} (Poincare4D.CassonDesignRealization.ArbitraryFinite.Filled fun (x : Fin 1) => s)
      (Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle 1)),
  (∀ (a : Poincare4D.FiniteKinkPorts.OuterTorus 1),
      Eq.{1} (Q (Poincare4D.CassonDesignRealization.ArbitraryFinite.outerIn (fun (x : Fin 1) => s) a))
        (Prod.mk.{0, 0} (Subtype.mk.{1} (↑a.1) (Metric.sphere_subset_closedBall.{0} (Subtype.property.{1} a.1))) a.2)) →
    ∀
      (T :
        Poincare4D.ActualSignedRamifiedDesignBridge.Parameters →
          Poincare4D.CassonDesignRealization.ArbitraryFinite.CompactHandle 1),
      Poincare4D.ActualSignedRamifiedDesignBridge.FramedFaceStatement
          (Poincare4D.ActualSignedRamifiedDesignBridge.actualCoface s) T ↔
        Poincare4D.ActualSignedRamifiedDesignBridge.FramedFaceStatement
          (fun (a : Poincare4D.ActualSignedRamifiedDesignBridge.Parameters) =>
            Q
              (Poincare4D.ActualSignedRamifiedDesignBridge.childPoint (fun (x : Fin 1) => s) 0
                (Poincare4D.ActualSignedRamifiedDesignBridge.cofaceParam 0 a)))
          T
'Poincare4D.ActualSignedRamifiedDesignBridge.framedFaceStatement_witness_iff' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
Poincare4D.ActualSignedRamifiedDesignBridge.CorrectedSignedFramedCheckpoint : Bool → Prop
'Poincare4D.ActualSignedRamifiedDesignBridge.CorrectedSignedFramedCheckpoint' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
def Poincare4D.ActualSignedRamifiedDesignBridge.CorrectedSignedFramedCheckpoint : Bool → Prop :=
fun (c : Bool) =>
  ∀ (s : Bool),
    ∃ (reverseLongitude : Bool) (reverseNormal : Bool),
      Poincare4D.ActualSignedRamifiedDesignBridge.FramedFaceStatement
        (Poincare4D.ActualSignedRamifiedDesignBridge.actualCoface s)
        fun (a : Poincare4D.ActualSignedRamifiedDesignBridge.Parameters) =>
        Poincare4D.ActualSignedRamifiedDesignBridge.cofaceParam 1
          (Poincare4D.ActualSignedRamifiedDesignBridge.signedTubeParam₀ (s ^^ c)
            (Poincare4D.ActualSignedRamifiedDesignBridge.parameterGauge reverseLongitude reverseNormal a))
```
