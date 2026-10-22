import CrossingFreeFace

/-!
# CL-ACTUAL-FREE-FACE-TUBE-CORRECTION: frozen raw target

L2c-ii for the ACTUAL index-two critical point `p` (`F.interior.k p = 2`) with `D₂` literally `F.interior.D p`
(transported along `k(p) = 2` and `g p = c`). The ORIGINAL data `A₀`, `F`, the regular endpoints, the adjacent gap
and the actual produced `A, S, E, e, a, B, ψ, H` are all retained with their previous laws.

* `tubeCorrectionTarget` (to be proved):
  - **CP1**, the actual normal coordinates of the real free face;
  - **CP2**, the relative collar correction `J` built from ANY level isotopy `K` of the outgoing level that carries the
    actual free-face image onto a closed dome sub-tube, with forward/inverse collar formulas.
* `fullTubeCorrectionTarget` (the unconditional raw L2c-ii): retained, NOT claimed here.

No correction, isotopy, matching certificate or desired `J` is an input of `tubeCorrectionTarget`.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeCorrection
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary FramedSphereTransport ActualCommonLevelPair RelativeMarkedTrace
open SingleCrossingThickOverlap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Transport of an index-`k` chart along `k = 2` and of its critical value along `c' = c`. Only the type indices
move: `χ`, `p`, `R`, `smoothRadius` and `ε` are unchanged. -/
def toIndexTwo {k : ℕ} {hk : k ≤ 5} {c' c : ℝ} (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2)
    (hc : c' = c) : MorseChart 5 2 two_le_five c fiveModel g := by
  subst hk2; subst hc; exact D

/-- The ACTUAL index-two chart of the interior critical point `p`: literally `F.interior.D p`, transported along the
explicit `k(p) = 2` and `g p = c`. -/
def indexTwoChart (F : JointFamily U g f₀ f₁ u v N) {c : ℝ} (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk2 : F.interior.k p.val = 2) : MorseChart 5 2 two_le_five c fiveModel g :=
  toIndexTwo (F.interior.D p.val) hk2 p.property

/-- The explicit model point of the ACTUAL rounded free face, with the actual rounding data `(A.qI p).ε, r, δ`:
- negative coordinate `√(2ε+r²) • x`;
- positive coordinate `√(smoothCap((2ε+r²)‖x‖²)) • y`. -/
def freeFaceModel {F : JointFamily U g f₀ f₁ u v N} {c ρ : ℝ} (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)) : MorseModel 5 :=
  recombine (F.interior.hk p.val)
    (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
    (Real.sqrt (smoothCap (A.qI p).ε (A.qI p).r (A.qI p).δ
        ((2*(A.qI p).ε+(A.qI p).r^2)*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2)) •
      (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))

/-- A level isotopy of the regular level `s`. It starts at the identity, is jointly continuous together with its
inverses, and preserves both physical ends at every time. -/
def IsLevelIsotopy {s : ℝ} (K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s)) : Prop :=
  K 0 = Homeomorph.refl _ ∧
  Continuous (fun z : unitInterval × FullLevel U g s => K z.1 z.2) ∧
  Continuous (fun z : unitInterval × FullLevel U g s => (K z.1).symm z.2) ∧
  ∀ t z, (((K t z).val ∈ range (bottom (U:Set P)) ↔ z.val ∈ range (bottom (U:Set P))) ∧
    ((K t z).val ∈ range (top (U:Set P)) ↔ z.val ∈ range (top (U:Set P))))

/-- The EXACT geometric leaf: a level isotopy carrying `A₁` exactly onto `A₂`. -/
def LevelTubeIsotopy {s : ℝ} (A₁ A₂ : Set (FullLevel U g s)) : Prop :=
  ∃ K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s), IsLevelIsotopy K ∧ K 1 '' A₁ = A₂

/-- The actual free-face image of a trace `H`, as a subset of the level `s`. -/
def freeFaceLevelImage {F : JointFamily U g f₀ f₁ u v N} {c ρ s : ℝ} (A : JointRoundings F c ρ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Set (FullLevel U g s) :=
  {z | ∃ q ∈ cutFreeFace F c p, z.val = (H (A.cut.cellCopy ⟨.inl p, q⟩)).val}

/-- The actual free-face map into the level `s`, given its level law. -/
def freeFaceLevelMap {F : JointFamily U g f₀ f₁ u v N} {c ρ s : ℝ} (A : JointRoundings F c ρ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hlev : ∀ q ∈ cutFreeFace F c p, g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = s) :
    cutFreeFace F c p → FullLevel U g s :=
  fun q => ⟨(H (A.cut.cellCopy ⟨.inl p, q.val⟩)).val, hlev q.val q.property⟩

/-- The closed sub-tube of normal radius `κ` of the literal dome face of `D₂`. -/
def domeSubtube {c : ℝ} (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (κ : ℝ) :
    Set (FullLevel U g (c+(handleRadius D₂)^2/2)) :=
  {z | ∃ w : BeltTubeDomain D₂, ‖w.1.val‖ ≤ κ ∧ z.val = (beltTubeMap D₂ w).val}

/-- The collar parameter of height `t` on `[L, s]`. -/
def collarParam (L s t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one ((t - L)/(s - L))

section Laws
variable {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ} {R : RegularBand U g lo hi}

/-- The relative collar laws of a correction `J` of `{g ≤ s}` built from a level isotopy `K`, along the SAME flow of
`B`:
- `J` is fixed on the deep set `g ≤ L`, in both directions;
- `J` preserves `g`;
- on the collar `L ≤ g ≤ s`, the explicit forward and inverse formulas through the face projection hold;
- on the level `s`, `J` is `K 1`;
- `J` preserves both physical ends, in both directions. -/
def CorrectionLaws (B : SmoothTransportFamily U g hg lo hi R) {s : ℝ} (L : ℝ)
    (K : unitInterval → (FullLevel U g s ≃ₜ FullLevel U g s))
    (J : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) :
    Prop :=
  (∀ y, g y.val ≤ L → J y = y ∧ J.symm y = y) ∧
  (∀ y, g (J y).val = g y.val ∧ g (J.symm y).val = g y.val) ∧
  (∀ y, L ≤ g y.val → ∀ z : FullLevel U g s, z.val = faceProjection B s y.val →
    (J y).val = B.dynamics.flow (K (collarParam L s (g y.val)) z).val (s - g y.val) ∧
    (J.symm y).val = B.dynamics.flow ((K (collarParam L s (g y.val))).symm z).val (s - g y.val)) ∧
  (∀ z : FullLevel U g s, (J ⟨z.val, le_of_eq z.property⟩).val = (K 1 z).val ∧
    (J.symm ⟨z.val, le_of_eq z.property⟩).val = ((K 1).symm z).val) ∧
  (∀ y, ((J y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
    ((J y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P)))) ∧
  (∀ y, ((J.symm y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
    ((J.symm y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P))))

/-- CP2 conclusion, conditional on the leaf. For EVERY radius `0 < κ < r(D₂)` and EVERY level isotopy `K` carrying
the actual free-face image of `H` exactly onto the closed dome sub-tube of radius `κ`, an actual correction `J` exists.
- `J` satisfies the collar laws, with deep set `g ≤ c + b/4 - ε`.
- The corrected trace `J ∘ H` keeps the deep lower copies.
- `J ∘ H` carries the whole cut free face EXACTLY onto that sub-tube.
- In particular `FreeFaceTubeCorrection` holds. -/
def ConditionalCorrection (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (B : SmoothTransportFamily U g hg lo hi R) (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (ε : ℝ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Prop :=
  ∀ (κ : ℝ) (K : unitInterval → (FullLevel U g (c+(handleRadius D₂)^2/2) ≃ₜ FullLevel U g (c+(handleRadius D₂)^2/2))),
    0 < κ → κ < handleRadius D₂ → IsLevelIsotopy K → K 1 '' freeFaceLevelImage A H p = domeSubtube D₂ κ →
    ∃ J : ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))),
      CorrectionLaws B (c + A.b/4 - ε) K J ∧
      (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (J (H (A.cut.lowerCopy x))).val = x.val) ∧
      (fun q => (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val) '' cutFreeFace F c p =
        (fun w : BeltTubeDomain D₂ => (beltTubeMap D₂ w).val) '' {w | ‖w.1.val‖ ≤ κ} ∧
      FreeFaceTubeCorrection F c ρ A D₂ ε H p

/-- The unconditional raw L2c-ii conclusion: an actual radius, level isotopy and correction exist. -/
def UnconditionalCorrection (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (B : SmoothTransportFamily U g hg lo hi R) (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (ε : ℝ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Prop :=
  ∃ (κ : ℝ) (K : unitInterval → (FullLevel U g (c+(handleRadius D₂)^2/2) ≃ₜ FullLevel U g (c+(handleRadius D₂)^2/2)))
    (J : ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P)))),
    0 < κ ∧ κ < handleRadius D₂ ∧ IsLevelIsotopy K ∧ K 1 '' freeFaceLevelImage A H p = domeSubtube D₂ κ ∧
      CorrectionLaws B (c + A.b/4 - ε) K J ∧
      (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (J (H (A.cut.lowerCopy x))).val = x.val) ∧
      (fun q => (J (H (A.cut.cellCopy ⟨.inl p, q⟩))).val) '' cutFreeFace F c p =
        (fun w : BeltTubeDomain D₂ => (beltTubeMap D₂ w).val) '' {w | ‖w.1.val‖ ≤ κ} ∧
      FreeFaceTubeCorrection F c ρ A D₂ ε H p
end Laws

/-- The actual original-data statement, parametrized by its final conclusion `Concl`.
- **Inputs.** Original `A₀, F`, the regular endpoints, `c`, the adjacent gap, an interior `p` with `k(p) = 2`, and
  `D₂ = indexTwoChart F p hk2` with its dome level below `c₃`.
- **Outputs.** The retained crossing `ρ, A, S, E, e, a` with all old laws and L2c-i; the SAME band `B` with
  `HasBandBeltFramedTransport`, the open face collar, `ψ` with `CollarLaws` and `H = ψ ∘ a` with all trace laws.
- **CP1.** The SAME chart, and the explicit actual free-face formulas for `P`, `e` and `H`, with exact inverse
  normal coordinates; the actual free face is a CLOSED EMBEDDED copy of `D² × S²` in the outgoing level.
- Then `Concl` for these actual data. -/
def ActualTubeStatement
    (Concl : ∀ (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
      (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (lo hi : ℝ) (R : RegularBand U g lo hi)
      (_ : SmoothTransportFamily U g hg lo hi R) (D₂ : MorseChart 5 2 two_le_five c fiveModel g) (_ : ℝ)
      (_ : A.cut.adjunction ≃ₜ ({x | g x ≤ c+(handleRadius D₂)^2/2} : Set (CappedCylinder (U:Set P))))
      (_ : InteriorAt (g:=g) (u:=u) (v:=v) c), Prop) : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) {c₃ : ℝ} (_ : AdjacentGap U g f₀ f₁ c c₃)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2)
    (_ : c+(handleRadius (indexTwoChart F p hk2))^2/2 < c₃),
  ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _))
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _)),
    0 < ρ ∧ ρ ≤ (handleRadius (indexTwoChart F p hk2))^2 ∧ E = S.endpointHomeomorph ∧
    (∀ x, (e x).val = E (controlledAllStrataPastingHomeomorph A x).val) ∧
    (∀ x, g x.val ≤ c - A.b → (e x).val = x.val) ∧
    (∀ y, g y.val ≤ c - A.b → (e.symm y).val = y.val) ∧
    (∀ x, g x ≤ c - A.b → E x = x ∧ E.symm x = x) ∧
    (∀ z, (a z).val = (e (A.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (a (A.cut.lowerCopy x)).val = x.val) ∧
    (∀ q : A.cut.cells, (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val) ∧
    CrossingFreeFaceLevel F c ρ A e p ∧
    ∃ (hℓs : c + A.b/4 < c+(handleRadius (indexTwoChart F p hk2))^2/2) (lo hi : ℝ) (R : RegularBand U g lo hi)
      (B : SmoothTransportFamily U g A₀.smooth lo hi R) (ε : ℝ)
      (hs : c+(handleRadius (indexTwoChart F p hk2))^2/2 ∈ Icc lo hi) (hℓ : c + A.b/4 ∈ Icc lo hi)
      (hhi : hi ∈ Icc lo hi) (hε : 0 < ε) (hlo : lo < c + A.b/4 - ε)
      (hshi : c+(handleRadius (indexTwoChart F p hk2))^2/2 < hi),
      Icc lo hi ⊆ Ioo c c₃ ∧ c - A.b < c + A.b/4 - ε ∧
      HasBandBeltFramedTransport B (indexTwoChart F p hk2) hs hi hhi ∧
      OpenFaceCollar (indexTwoChart F p hk2) B ⟨hlo.trans ((sub_lt_self _ hε).trans hℓs), hshi⟩ ∧
      ∃ (ψ : ({x | g x ≤ c + A.b/4} : Set (CappedCylinder (U:Set P))) ≃ₜ
          ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P))))
        (H : A.cut.adjunction ≃ₜ
          ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P)))),
        CollarLaws (indexTwoChart F p hk2) B (c + A.b/4) ε hs hℓ ψ ∧
        (∀ z, (H z).val = (ψ (a z)).val) ∧
        (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (H (A.cut.lowerCopy x)).val = x.val) ∧
        (∀ w : BeltTubeDomain (indexTwoChart F p hk2),
          H (a.symm ⟨(B.maps _ hs _ hℓ (beltTubeMap (indexTwoChart F p hk2) w)).val,
              le_of_eq (B.maps _ hs _ hℓ (beltTubeMap (indexTwoChart F p hk2) w)).property⟩) =
            ⟨(beltTubeMap (indexTwoChart F p hk2) w).val, le_of_eq (beltTubeMap (indexTwoChart F p hk2) w).property⟩) ∧
        (∀ w : BeltTubeDomain (indexTwoChart F p hk2),
          H.symm ⟨(beltTubeMap (indexTwoChart F p hk2) w).val, le_of_eq (beltTubeMap (indexTwoChart F p hk2) w).property⟩ =
            a.symm ⟨(B.maps _ hs _ hℓ (beltTubeMap (indexTwoChart F p hk2) w)).val,
              le_of_eq (B.maps _ hs _ hℓ (beltTubeMap (indexTwoChart F p hk2) w)).property⟩) ∧
        (∀ w : BeltTubeDomain (indexTwoChart F p hk2),
          domeHandle (indexTwoChart F p hk2) (domeBeltSource (indexTwoChart F p hk2) w) =
            (beltTubeMap (indexTwoChart F p hk2) w).val) ∧
        (∀ z, ((H z).val ∈ range (bottom (U:Set P)) ↔ (a z).val ∈ range (bottom (U:Set P))) ∧
          ((H z).val ∈ range (top (U:Set P)) ↔ (a z).val ∈ range (top (U:Set P)))) ∧
        -- CP1: the SAME chart for the actual free face and the dome tube
        (∀ m, (A.DI p).χ m = (indexTwoChart F p hk2).χ m) ∧
        -- CP1: actual normal coordinates of the real free face
        (∀ q ∈ cutFreeFace F c p, (controlledAllStrataPastingHomeomorph A
          ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val = (A.DI p).χ (freeFaceModel A p q)) ∧
        (∀ q ∈ cutFreeFace F c p, (e ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val =
          E ((A.DI p).χ (freeFaceModel A p q))) ∧
        (∀ q ∈ cutFreeFace F c p, (H (A.cut.cellCopy ⟨.inl p, q⟩)).val =
          B.dynamics.flow (E ((A.DI p).χ (freeFaceModel A p q)))
            (c + A.b/4 - (c+(handleRadius (indexTwoChart F p hk2))^2/2))) ∧
        (∃ hlev : ∀ q ∈ cutFreeFace F c p,
            g (H (A.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius (indexTwoChart F p hk2))^2/2,
          IsClosedEmbedding (freeFaceLevelMap A H p hlev) ∧
            range (freeFaceLevelMap A H p hlev) = freeFaceLevelImage A H p) ∧
        (∀ q ∈ cutFreeFace F c p,
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) =
            (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2))⁻¹ • negPart (F.interior.hk p.val) (freeFaceModel A p q) ∧
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) =
            ‖posPart (F.interior.hk p.val) (freeFaceModel A p q)‖⁻¹ •
              posPart (F.interior.hk p.val) (freeFaceModel A p q)) ∧
        (∀ q ∈ cutFreeFace F c p, ∀ q' ∈ cutFreeFace F c p, freeFaceModel A p q = freeFaceModel A p q' → q = q') ∧
        Concl F c ρ A A₀.smooth lo hi R B (indexTwoChart F p hk2) ε H p

/-- The PROVED target: CP1 and the conditional CP2 correction for the actual data. -/
def tubeCorrectionTarget : Prop :=
  ActualTubeStatement (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N)
    (fun F c ρ A _ _ _ _ B D₂ ε H p => ConditionalCorrection F c ρ A B D₂ ε H p)

/-- The retained unconditional raw L2c-ii target. It is OPEN and NOT claimed: it needs the leaf `LevelTubeIsotopy`
for the actual data. -/
def fullTubeCorrectionTarget : Prop :=
  ActualTubeStatement (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N)
    (fun F c ρ A _ _ _ _ B D₂ ε H p => UnconditionalCorrection F c ρ A B D₂ ε H p)

end Poincare4D.ActualTubeCorrection

#print Poincare4D.ActualTubeCorrection.tubeCorrectionTarget
#print Poincare4D.ActualTubeCorrection.fullTubeCorrectionTarget
