# Exact compact slab terminal contract

All declarations are in namespace Poincare4D.ActualCompactSlabCorners. Parameters:

```lean
{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
[IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
{U : Opens P} (R : OriginalRealization U) (n m : ℕ)
(hab : R.inputs.level n < R.inputs.level m)
```

The original native charted-space and IsManifold instances of CappedBoundary are used, retaining W with boundary. W is exactly `CappedCylinder (U:Set P)`. Definitions:

```lean
abbrev slabSet R n m : Set W :=
  R.function ⁻¹' Icc (R.inputs.level n) (R.inputs.level m)
abbrev Slab R n m := slabSet R n m -- coerced to the literal subtype

def lowerFace R n m : Set (Slab R n m) :=
  {w | R.function w.val = R.inputs.level n}
def upperFace R n m : Set (Slab R n m) :=
  {w | R.function w.val = R.inputs.level m}
def bottomFace R n m : Set (Slab R n m) :=
  {w | w.val ∈ range (bottom (U:Set P))}
def topFace R n m : Set (Slab R n m) :=
  {w | w.val ∈ range (top (U:Set P))}

abbrev Corner5 := EuclideanHalfSpace 1 ×
  (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1)
abbrev CornerVector5 := EuclideanSpace ℝ (Fin 1) ×
  (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))
def cornerModel5 : ModelWithCorners ℝ CornerVector5 Corner5 :=
  (𝓡∂ 1).prod ((𝓡 3).prod (𝓡∂ 1))
```

The whole-source chart certificate is constructed locally, never assumed by the terminal. It includes a genuine OPH Slab→Corner5, actual native forward C∞ on a domain containing its entire source, original W inverse C∞ on the actual target, side labels, four iff-laws and strict positivity for inactive normals. Its derived transition theorem is:

```lean
MarkedSlabCornerChart.transition_smooth (C₁ : MarkedSlabCornerChart R n m x)
    (C₂ : MarkedSlabCornerChart R n m y) :
  ContMDiffOn cornerModel5 cornerModel5 ∞ (C₁.chart.symm.trans C₂.chart)
    (C₁.chart.symm.trans C₂.chart).source
```

The complete original-space coverage and finite cover are actual proved outputs:

```lean
exists_actual_slab_smooth_corner R n m hab (x : Slab R n m) :
  Nonempty (MarkedSlabCornerChart R n m x)

structure FiniteMarkedSlabCornerAtlas R n m where
  centers : Finset (Slab R n m)
  charts : ∀x∈centers, MarkedSlabCornerChart R n m x
  covers : ∀y : Slab R n m, ∃x, ∃hx : x∈centers,
    y∈(charts x hx).chart.source

exists_actual_finite_slab_corner_atlas R n m hab :
  Nonempty (FiniteMarkedSlabCornerAtlas R n m)

finiteSlab_isManifold (A : FiniteMarkedSlabCornerAtlas R n m) :
  let _ := finiteSlabChartedSpace A
  IsManifold cornerModel5 ∞ (Slab R n m)

finiteSlab_native_inclusion_smooth (A : FiniteMarkedSlabCornerAtlas R n m) :
  let _ := finiteSlabChartedSpace A
  ContMDiff cornerModel5 nativeModel ∞
    (Subtype.val : Slab R n m → CappedCylinder (U:Set P))

exists_actual_compact_slab_smooth_structure R n m hab :
  ∃ A : FiniteMarkedSlabCornerAtlas R n m,
  ∃ cs : ChartedSpace Corner5 (Slab R n m),
    let _ := cs
    cs=finiteSlabChartedSpace A ∧
    IsManifold cornerModel5 ∞ (Slab R n m) ∧ CompactSpace (Slab R n m) ∧
    ContMDiff cornerModel5 nativeModel ∞
      (Subtype.val : Slab R n m → CappedCylinder (U:Set P))
```

For every certified chart C, on its entire source:

```lean
x∈lowerFace R n m ↔ C.cutSide=CutSide.lower ∧ (C.chart x).1.val 0=0
x∈upperFace R n m ↔ C.cutSide=CutSide.upper ∧ (C.chart x).1.val 0=0
x∈bottomFace R n m ↔ C.physicalSide=PhysicalSide.bottom ∧ (C.chart x).2.2.val 0=0
x∈topFace R n m ↔ C.physicalSide=PhysicalSide.top ∧ (C.chart x).2.2.val 0=0
```

For each of the four cut×physical intersections, membership is iff the corresponding pair of labels and both normals zero; these are `MarkedSlabCornerChart.lower_bottom_edge_iff`, `lower_top_edge_iff`, `upper_bottom_edge_iff`, `upper_top_edge_iff`. Original face closedness and compactness are `actual_slab_faces_closed` and `actual_slab_faces_compact`. Exact elaborated types, including all implicit parameters and all axiom output, are in TerminalTypes.txt.
