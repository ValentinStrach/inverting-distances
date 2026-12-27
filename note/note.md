# Reversing the order of distances between points of the plane

Working note, 27 December 2026. Not peer reviewed; no external human review. Text, proofs, program and Lean code written by Claude Opus 5.6 (Anthropic); direction by Valentin Strach.

## 1. The problem and what was known

Let S be a finite set of distinct points. A linear map T *reverses the distances* of S if, for all pairs of distinct points of S, AB < CD holds exactly when T(A)T(B) > T(C)T(D). Equal distances must stay equal.

MathOverflow question 279670 [1] (2017) asks whether a linear map can typically do this, even if the target space has more dimensions. In December 2026, AndrewG179 [2] and Jacob Gadikian [3] proved a formal version in Lean: in R^N, up to N + 1 affinely independent points can always be reversed, and with N + 2 points or more there are open sets of configurations for which it is impossible, whatever the target dimension. Those results are not ours. This note settles exactly which sets of four or five points of the plane can be reversed.

Almendra-Hernández and Martínez-Sandoval [4] study a neighbouring question: which orders of the pairwise distances can be realised in a given dimension.

## 2. Results

**Theorem 1.** Let A, B, C, D be four distinct points of the plane. Some linear map from the plane to itself reverses their distances if and only if, for some labelling, ABCD is a non-flat parallelogram with a diagonal shorter than all its sides.

**Theorem 2.** No linear map from the plane to a real inner product space reverses the distances of five distinct points of the plane, or more.

## 3. Proof

T is linear, so images of midpoints and of convex combinations are the midpoints and convex combinations of the images. Reversal is symmetric: the order before determines the order after, and conversely.

**Three collinear points.** On a line, T multiplies all distances by the same constant. If C is strictly between A and B, then AC < AB, but T(A)T(C) > T(A)T(B) is impossible. So a reversible set has no three collinear points.

**A point inside a triangle.** Let I be inside the triangle ABC. We claim that some vertex is closer to I than to the other two vertices. Let AB be a longest side. Then IA < AB and IB < AB. If neither A nor B works, IA ≥ CA and IB ≥ CB, so IA + IB ≥ CA + CB, but IA + IB < CA + CB for an interior point. Say that A works: IA < AB and IA < AC. After T, the point T(I) is still a convex combination of T(A), T(B) and T(C), so its distance to T(A) is at most the larger of T(A)T(B) and T(A)T(C). It should exceed both. This is a contradiction.

**Two crossing segments.** The remaining case is a convex quadrilateral; name its vertices so that the segments AC and BD cross. Put the origin at the midpoint of AC and write A = p, C = −p, B = w + r, D = w − r. As the segments cross, w = xp − yr with |x|, |y| ≤ 1, and after renaming the points we may assume 0 ≤ y ≤ x ≤ 1. Let P = |p|², R = |r|², m = p·r, and let P', R', m' be the same quantities after T. Then

- BD² − AC² = 4(R − P)
- BC² − AB² = 4(xP + (1 − y)m)
- CD² − DA² = 4(xP − (1 + y)m)
- AB² − CD² = 4((x + y)m − xP − yR)
- BC² − DA² = 4(xP − yR + (x − y)m)

The same formulas hold after T, with the same x and y. Each difference must change sign or stay equal to 0.

*Case x > y.* If m = 0, the second and third differences are positive, so xP' + (1 − y)m' < 0 and xP' − (1 + y)m' < 0. The first gives m' < 0 and the second m' > 0, a contradiction. If m < 0, the third difference is positive, hence m' > 0, and we exchange the roles of "before" and "after". So assume m > 0. The second difference is positive, so xP' + (1 − y)m' < 0 and m' < 0. The fourth difference is then negative after T, so it is positive before:

(x + y)m > xP + yR.

Write P = a² and R = b² with a, b ≥ 0. As m ≤ ab, we get (a − b)(xa − yb) < 0, and x > y forces a < b and xa > yb. Let S = xP − yR + (x − y)m. Then

(x + y)S > (x + y)(xP − yR) + (x − y)(xP + yR) = 2(x²P − y²R) > 0,

so the fifth difference is positive before T and S' = xP' − yR' + (x − y)m' < 0. But P < R gives P' > R'. With P' = c², R' = d² and m' ≥ −cd,

S' ≥ xc² − yd² − (x − y)cd = (c − d)(xc + yd) ≥ 0,

a contradiction.

*Case x = y > 0.* The fourth difference is −4x|p − r|², never positive, before or after T. So it is 0 on both sides, p = r and T(p) = T(r). Then m = P > 0 and m' = P' ≥ 0: the second difference is positive before and nonnegative after, a contradiction.

*Case x = y = 0.* The diagonals have the same midpoint and ABCD is a parallelogram.

**The short diagonal.** Let ABCD be a reversible parallelogram, with sides a ≤ b and diagonals d ≤ D. It is not flat, since three of its points are not collinear. Recall that d² + D² = 2a² + 2b². Suppose d ≥ a. After T, both diagonals d' and D' are at most a', so d'² + D'² ≤ 2a'². The image is still a parallelogram, possibly flat, so 2a'² + 2b'² = d'² + D'², and b' = 0. But D² = 2a² + 2b² − d² and d ≤ D give D² ≥ a² + b² > b², so b' > D' ≥ 0, a contradiction. Hence d < a.

**Converse.** Let ABCD be a non-flat parallelogram with AC shorter than its sides. Let T be the linear map with T(A − C) = B − D and T(B − D) = C − A; it exists because the diagonals are not parallel. Up to a translation, T sends each vertex to the next one. So T exchanges the lengths of the two diagonals and the lengths of the two sides. The sides are longer than AC and, since BD² = 2AB² + 2BC² − AC², shorter than BD. So the whole order is reversed. This proves Theorem 1.

**Five points.** The proof that a reversible quadruple is a parallelogram works for any target space. Among five points A, B, C, D, E, both {A, B, C, D} and {A, B, C, E} would be parallelograms. Given A, B, C, the fourth vertex is one of B + C − A, C + A − B and A + B − C. The points D and E are two different ones among these three, and their midpoint is C, A or B. So three points are collinear, a contradiction. This proves Theorem 2.

## 4. Remarks

- A square and a rectangle can never be reversed. A rhombus can, exactly when one diagonal is shorter than the sides.
- For four points drawn at random from a distribution with a density, the probability that the distances can be reversed is 0.
- `code/check.py` compares Theorem 1 with an exact decision procedure on 440,406 quadruples of grid points: no disagreement.

## 5. Limits

- Theorems 1 and 2 are fully formalised (`characterization` and `five`). The Lean statement of Theorem 2 is for exactly five points; more points follow by taking five of them. The remarks are not formalised.
- Prior work: on 27 December 2026 we searched Zenodo, DataCite, Hexagon, arXiv, Palomar, Left to Solve and the web. We did not find these two statements. They are elementary and may be known; we do not claim priority.

## References

1. MathOverflow, question 279670, https://mathoverflow.net/questions/279670, August 2017.
2. AndrewG179, Lean proof, Left to Solve, https://github.com/lefttosolve2/open-math-agents/pull/202188, December 2026.
3. J. Gadikian, Lean proof, Left to Solve, https://github.com/lefttosolve2/open-math-agents/pull/207571, December 2026.
4. V. H. Almendra-Hernández and L. Martínez-Sandoval, On prescribing total preorders and linear orders to pairwise distances of points in Euclidean space, arXiv:2111.08895.
