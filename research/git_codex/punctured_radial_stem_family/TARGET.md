# Actual radial-stem producer target

Let E4=EuclideanSpace ℝ (Fin 4) and P=({0}ᶜ:Set E4), with its actual subtype topology/metric. Define

```text
stem(q)={x:P | there is 0<t≤2 with val(x)=t·val(q)}.
```

For ORIGINAL q:ℕ→P, the only final producer hypotheses are:

* For every ε>0, {n | ε≤norm(q_n)} is finite.
* For i≠j and every a>0, val(q_i)≠a·val(q_j).

`PuncturedRadialStemFamily.exists_controlled_corridors` constructs O:ℕ→Set P with each O_n open, stem(q_n)⊆O_n, closure(O_n)⊆{x:P | norm(x)<3 norm(q_n)}, pairwise disjoint closures, and LocallyFinite O. No stem closedness, stem local finiteness or desired-corridor certificate is assumed by the public producer.

The actual supporting theorems prove center membership, closedness of every stem IN P, pairwise stem disjointness, and local finiteness of all the stems IN P. This does not assert local finiteness at zero in all E4.

Actual calibration: a_n=1/(n+1), q_n=a_n e0+a_n² e1. The source proves these points nonzero, verifies both original hypotheses, and produces O with EVERY q_n∈O_n, whole stem inclusion, disjoint closures, the same norm control and local finiteness. Thus the countable domain is genuinely infinite and every corridor is nonempty; it is not an empty-family or finite-index calibration.

DS003 is credited unchanged: import module DS003CorridorsReview, theorem namespace DisjointCorridors. Its accepted source is byte-identical to original DisjointCorridors. No new reference build or authorship of its corridor argument is claimed.

This target supplies closed/disjoint/locally finite stems and actual open corridors. The already frozen single-stem chart, charts for the whole family, controlled ambient radialization restoring arbitrary original centers, uniform inner-ball transport into the original manifold puncture, fixed-hole compatibility and S2 remain separate consumers/producers.
