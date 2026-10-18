# Concrete-end tail interface, proposed and unproved

Fix the SAME original P=M\{p}, its centered chart χ about p, and the concrete end E=U\{p}, modeled on a punctured Euclidean ball. The actual stage supplies pairwise disjoint, locally finite compact collared omitted balls D_i with their original centers b_i. Let J be a finite set of exceptional indices, A=⋃_{i∈J}D_i, and B=⋃_{i∉J}D_i. The compactness lemma permits choosing J so every tail ball lies in E. It does **not** say that A misses E.

The smallest endpoint sufficient for the proposed split is a continuous family G_t:P→P with

```text
G_0 = id;
each G_t is an open embedding;
∀ t x, x ∈ A → G_t(x)=x;
∀ t x, x ∉ E → G_t(x)=x;
range G_1 is disjoint from B.
```

This is a requested producer output, not an assumed theorem. The given E, original D_i and A must be compatible with the actual escape geometry; mere center local finiteness is not claimed to establish that compatibility. In particular, the finite-exception argument alone does not produce a round end disjoint from all exceptional whole balls. Choosing/refining the chart-end partition or proving the required relative tail geometry is part of this new task and must be explicit.

A concrete sufficient DS001 realization is to produce, for every tail index, an actual regular ray chart R_i in P with original center b_i; its whole tube lies in E\A, the tubes are pairwise disjoint and locally finite in P, and D_i is contained in the derived disk to be omitted. Properness is in P: a path escaping to an artificial outer chart boundary is not enough. If holes are chosen only after the charts, replace the last containment by a proved chart-stage choice of smaller original-center holes inside those derived disks; do not silently change an already fixed perforated source. Working in the Euclidean chart is allowed, but no arbitrary global smooth/PL structure is assumed.

The resulting tube push is fixed outside the union of tubes. This fixing equation is used in the implementation of the simultaneous DS001 push, but is **not retained in its current public `toGlobalIsotopy` conclusion**. A consumer of this proposed split must expose and prove that actual equation for the produced map. Merely attaching an unverified fixing certificate would not suffice.

Suppose a separate genuine finite-exception omission F_t has already been constructed, with F_0=id, open-embedding slices and `range F_1 ∩ A=∅`. Then the final map `G_1 ∘ F_1` misses both A and B. It misses B because its range is contained in range G_1. If G_1(F_1 x)=a∈A, fixedness gives G_1(a)=a; injectivity gives F_1 x=a, contradicting finite omission. Continuous concatenation of F_t and G_t∘F_1 provides the corresponding time-dependent family, subject to any stronger total-regularity requirements of the chosen later consumer. This is an elementary sufficiency argument, not a new compiled theorem.

Thus one need not demand that the tail tubes be disjoint from every finite-exception tube used earlier; it suffices that the tail omission fix the finite exceptional **holes**. Within each simultaneous tube family, pairwise disjointness remains essential to the inspected DS001 consumer. Singleton seed+growth+recenter does not yet supply the finite-exception family or this end-tail producer.

After omission, one still needs the actual chartwise partial realization on P\(A∪B), the formal differential/homotopy comparison, and the exact S2 realization-to-smoothing application. Those are distinct from this concrete-end geometric task. No claim is made that countable tubes are logically unavoidable for every possible realization proof; they are the missing geometric data on the inspected Lashof/DS001 route.
