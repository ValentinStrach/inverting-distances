/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Reversing the order of distances: definitions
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

end InvertingDistances
