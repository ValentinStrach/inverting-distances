/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Reversing the order of distances between points of the plane

Can a linear map make the far points close and the close points far? `Reverses T p` says that `T` reverses
the order of all distances between points of the family `p`.

* `characterization`: for four distinct points of the plane, this is possible exactly for some parallelograms;
* `five`: for five distinct points of the plane, it is never possible, whatever the target space.

The general question (MathOverflow 279670) was answered in Lean by AndrewG179 and by Jacob Gadikian
(Left to Solve, 2026). Their results are neither used nor proved here.
-/

@[expose] public section

namespace InvertingDistances

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `T` reverses the order of all distances between distinct points of the family `p`
(equal distances stay equal). -/
def Reverses {ι : Type*} (T : E →ₗ[ℝ] F) (p : ι → E) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l → (dist (p i) (p j) < dist (p k) (p l) ↔
    dist (T (p k)) (T (p l)) < dist (T (p i)) (T (p j)))

/-- `a b c d` is a non-flat parallelogram whose diagonal `ac` is shorter than its sides. -/
def Good (a b c d : E) : Prop :=
  a + c = b + d ∧ LinearIndependent ℝ ![a - c, b - d] ∧ dist a c < dist a b ∧ dist a c < dist b c

/-- **Four points.** Some linear map reverses all distances between four distinct points of the plane if and
only if, in some order, they form a non-flat parallelogram with a diagonal shorter than its sides. -/
theorem characterization [Fact (Module.finrank ℝ E = 2)] {q : Fin 4 → E}
    (hq : Function.Injective q) :
    (∃ T : E →ₗ[ℝ] E, Reverses T q) ↔
      ∃ s : Equiv.Perm (Fin 4), Good (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) := by sorry

/-- **Five points.** No linear map reverses all distances between five distinct points of the plane. -/
theorem five [Fact (Module.finrank ℝ E = 2)] {T : E →ₗ[ℝ] F} {q : Fin 5 → E}
    (hq : Function.Injective q) : ¬ Reverses T q := by sorry

end InvertingDistances
