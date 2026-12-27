/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import InvertingDistances.Basic

/-!
# Four and five points in the plane
-/

@[expose] public section

namespace InvertingDistances

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Core computation: diagonals `2p` and `2r`, midpoints separated by `x p - y r`. -/
theorem core {P R m P' R' m' x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hP : 0 ≤ P) (hR : 0 ≤ R) (hP' : 0 ≤ P') (hR' : 0 ≤ R')
    (hc : m ^ 2 ≤ P * R) (hc' : m' ^ 2 ≤ P' * R') (hm : 0 < m) 
    (hd : P < R ↔ R' < P') 
    (h1 : 0 < (x + y) * m - x * P - y * R)
    (h2 : 0 < x * P - y * R + (x - y) * m ↔ x * P' - y * R' + (x - y) * m' < 0) : False := by
  have hRp : 0 < R := by
    rcases hR.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  have hPp : 0 < P := by
    rcases hP.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ P = a ^ 2 := ⟨√P, Real.sqrt_pos.2 hPp, (Real.sq_sqrt hP).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ R = b ^ 2 := ⟨√R, Real.sqrt_pos.2 hRp, (Real.sq_sqrt hR).symm⟩
  have hmab : m ≤ a * b := by
    apply le_of_sq_le_sq (by nlinarith) (by positivity)
  have hf : (a - b) * (x * a - y * b) < 0 := by nlinarith [mul_le_mul_of_nonneg_left hmab (by linarith : 0 ≤ x + y)]
  have hab : a < b := by
    by_contra h
    push Not at h
    have : 0 ≤ x * a - y * b := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h) this]
  have hxa : 0 < x * a - y * b := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hab.le) (neg_nonneg.2 h)]
  have hx0 : 0 < x := by linarith
  have h2p : 0 < x * a ^ 2 - y * b ^ 2 + (x - y) * m := by
    have e : (x + y) * (x * a ^ 2 - y * b ^ 2) + (x - y) * (x * a ^ 2 + y * b ^ 2)
        = 2 * (x * a - y * b) * (x * a + y * b) := by ring
    have : 0 < 2 * (x * a - y * b) * (x * a + y * b) := by positivity
    have h3 : (x - y) * (x * a ^ 2 + y * b ^ 2) < (x - y) * ((x + y) * m) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have : 0 < (x + y) * (x * a ^ 2 - y * b ^ 2 + (x - y) * m) := by nlinarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (by linarith : 0 ≤ x + y) (neg_nonneg.2 hn)]
  have h3 := h2.1 h2p
  have h4 := hd.1 (by nlinarith)
  -- image
  obtain ⟨c, hc0, rfl⟩ : ∃ c, 0 ≤ c ∧ P' = c ^ 2 := ⟨√P', Real.sqrt_nonneg _, (Real.sq_sqrt hP').symm⟩
  obtain ⟨d, hd0, rfl⟩ : ∃ d, 0 ≤ d ∧ R' = d ^ 2 := ⟨√R', Real.sqrt_nonneg _, (Real.sq_sqrt hR').symm⟩
  have hcd : -m' ≤ c * d := by
    apply le_of_sq_le_sq (by nlinarith) (by positivity)
  have hcd2 : d < c := by nlinarith
  have : 0 ≤ (c - d) * (x * c + y * d) := by
    apply mul_nonneg (by linarith); positivity
  nlinarith [mul_le_mul_of_nonneg_left hcd (by linarith : 0 ≤ x - y)]

/-- Two numbers of opposite signs, or both zero. -/
def Opp (a b : ℝ) : Prop := (0 < a ↔ b < 0) ∧ (a < 0 ↔ 0 < b)

theorem Opp.symm {a b : ℝ} (h : Opp a b) : Opp b a := ⟨h.2.symm, h.1.symm⟩

theorem core2 {P R m P' R' m' x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hP : 0 < P) (hR : 0 < R) (hP' : 0 ≤ P') (hR' : 0 ≤ R')
    (hc : m ^ 2 ≤ P * R) (hc' : m' ^ 2 ≤ P' * R')
    (hd : Opp (R - P) (R' - P'))
    (h1 : Opp ((x + y) * m - x * P - y * R) ((x + y) * m' - x * P' - y * R'))
    (h2 : Opp (x * P - y * R + (x - y) * m) (x * P' - y * R' + (x - y) * m'))
    (h3 : Opp (x * P + (1 - y) * m) (x * P' + (1 - y) * m'))
    (h4 : Opp (x * P - (1 + y) * m) (x * P' - (1 + y) * m')) : x = 0 := by
  by_contra hx0
  have hx : 0 < x := lt_of_le_of_ne (hy.trans hyx) (Ne.symm hx0)
  have hxP : 0 < x * P := mul_pos hx hP
  have hxP' : 0 ≤ x * P' := mul_nonneg hx.le hP'
  have hyR : 0 ≤ y * R := mul_nonneg hy hR.le
  have hyR' : 0 ≤ y * R' := mul_nonneg hy hR'
  rcases hyx.lt_or_eq with hlt | heq
  · have hy1 : 0 < 1 - y := by linarith
    have hdd : P < R ↔ R' < P' := by
      have := hd.1; constructor
      · intro h; linarith [this.1 (by linarith)]
      · intro h; linarith [this.2 (by linarith)]
    have hdd' : P' < R' ↔ R < P := by
      have := hd.2; constructor
      · intro h; linarith [this.2 (by linarith)]
      · intro h; linarith [this.1 (by linarith)]
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have a4 := h4.1.1 (by nlinarith)
      have hm' : 0 < m' := by nlinarith
      exact core hy hlt hP' hR' hP.le hR.le hc' hc hm' hdd'
        (h1.2.1 (by nlinarith)) h2.symm.1
    · subst hm
      have a3 := h3.1.1 (by nlinarith)
      have a4 := h4.1.1 (by nlinarith)
      nlinarith
    · have a3 := h3.1.1 (by nlinarith)
      have hm' : m' < 0 := by nlinarith
      exact core hy hlt hP.le hR.le hP' hR' hc hc' hm hdd
        (h1.1.2 (by nlinarith)) h2.1
  · subst heq
    have k : ∀ P R m : ℝ, 0 ≤ P → 0 ≤ R → m ^ 2 ≤ P * R → 2 * m ≤ P + R := by
      intro P R m hP hR h
      nlinarith [sq_nonneg (P - R), sq_nonneg (P + R - 2 * m)]
    have k1 := k _ _ _ hP.le hR.le hc
    have k2 := k _ _ _ hP' hR' hc'
    have l1 : (y + y) * m - y * P - y * R ≤ 0 := by nlinarith
    have l2 : (y + y) * m' - y * P' - y * R' ≤ 0 := by nlinarith
    have l3 : ¬ (y + y) * m - y * P - y * R < 0 := fun h => by linarith [h1.2.1 h]
    have l4 : ¬ (y + y) * m' - y * P' - y * R' < 0 := fun h => by linarith [h1.1.2 h]
    have mp : 0 < m := by
      by_contra h; push Not at h; apply l3; nlinarith
    have mp' : 0 ≤ m' := by
      by_contra h; push Not at h; apply l4; nlinarith
    have := h3.1.1 (by nlinarith)
    nlinarith

theorem sq_comb {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (p r : G) (s t : ℝ) :
    ‖s • p + t • r‖ ^ 2 = s ^ 2 * ‖p‖ ^ 2 + t ^ 2 * ‖r‖ ^ 2 + 2 * s * t * inner ℝ p r := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow]
  simp; ring

theorem opp_of {ι : Type*} {T : E →ₗ[ℝ] F} {p : ι → E} (h : Reverses T p) {i j k l : ι}
    (hij : i ≠ j) (hkl : k ≠ l) :
    Opp (dist (p i) (p j) ^ 2 - dist (p k) (p l) ^ 2)
      (dist (T (p i)) (T (p j)) ^ 2 - dist (T (p k)) (T (p l)) ^ 2) := by
  have e : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a ^ 2 < b ^ 2 ↔ a < b) := fun a b ha hb =>
    pow_lt_pow_iff_left₀ ha hb two_ne_zero
  constructor
  · rw [sub_pos, sub_neg, e _ _ dist_nonneg dist_nonneg, e _ _ dist_nonneg dist_nonneg]
    exact h k l i j hkl hij
  · rw [sub_pos, sub_neg, e _ _ dist_nonneg dist_nonneg, e _ _ dist_nonneg dist_nonneg]
    exact h i j k l hij hkl

theorem Reverses.comp {ι κ : Type*} {T : E →ₗ[ℝ] F} {p : ι → E} (h : Reverses T p) {s : κ → ι}
    (hs : Function.Injective s) : Reverses T (p ∘ s) := fun i j k l hij hkl =>
  h _ _ _ _ (fun e => hij (hs e)) (fun e => hkl (hs e))

/-- Two crossing diagonals, in normalised position. -/
theorem cross0 {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (h : Reverses T q) (hq : Function.Injective q)
    (M p r : E) (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hA : q 0 = M + p) (hC : q 2 = M - p) (hB : q 1 = M + (x • p - y • r) + r)
    (hD : q 3 = M + (x • p - y • r) - r) : x = 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl; exact absurd (hq (hA.trans (by rw [hC]; simp))) (by decide)
  have hr0 : r ≠ 0 := by
    rintro rfl; exact absurd (hq (hB.trans (by rw [hD]; simp))) (by decide)
  have cs : (inner ℝ p r) ^ 2 ≤ ‖p‖ ^ 2 * ‖r‖ ^ 2 := by
    have := abs_real_inner_le_norm p r
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have cs' : (inner ℝ (T p) (T r)) ^ 2 ≤ ‖T p‖ ^ 2 * ‖T r‖ ^ 2 := by
    have := abs_real_inner_le_norm (T p) (T r)
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have dg : ∀ (i j : Fin 4) (s t : ℝ), q i - q j = s • p + t • r →
      dist (q i) (q j) ^ 2 = s ^ 2 * ‖p‖ ^ 2 + t ^ 2 * ‖r‖ ^ 2 + 2 * s * t * inner ℝ p r ∧
      dist (T (q i)) (T (q j)) ^ 2
        = s ^ 2 * ‖T p‖ ^ 2 + t ^ 2 * ‖T r‖ ^ 2 + 2 * s * t * inner ℝ (T p) (T r) := by
    intro i j s t e
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, e, map_add, map_smul, map_smul, sq_comb, sq_comb]
    exact ⟨rfl, rfl⟩
  have d02 := dg 0 2 2 0 (by rw [hA, hC]; module)
  have d13 := dg 1 3 0 2 (by rw [hB, hD]; module)
  have d01 := dg 1 0 (x - 1) (1 - y) (by rw [hA, hB]; module)
  have d12 := dg 1 2 (x + 1) (1 - y) (by rw [hC, hB]; module)
  have d23 := dg 3 2 (x + 1) (-1 - y) (by rw [hC, hD]; module)
  have d30 := dg 3 0 (x - 1) (-1 - y) (by rw [hA, hD]; module)
  have o1 := opp_of h (show (1 : Fin 4) ≠ 3 by decide) (show (0 : Fin 4) ≠ 2 by decide)
  have o2 := opp_of h (show (1 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 2 by decide)
  have o3 := opp_of h (show (1 : Fin 4) ≠ 2 by decide) (show (3 : Fin 4) ≠ 0 by decide)
  have o4 := opp_of h (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 0 by decide)
  have o5 := opp_of h (show (3 : Fin 4) ≠ 2 by decide) (show (3 : Fin 4) ≠ 0 by decide)
  rw [d13.1, d13.2, d02.1, d02.2] at o1
  rw [d01.1, d01.2, d23.1, d23.2] at o2
  rw [d12.1, d12.2, d30.1, d30.2] at o3
  rw [d12.1, d12.2, d01.1, d01.2] at o4
  rw [d23.1, d23.2, d30.1, d30.2] at o5
  have sc : ∀ a b a' b' : ℝ, Opp a b → a = 4 * a' → b = 4 * b' → Opp a' b' := by
    rintro a b a' b' ⟨h1, h2⟩ rfl rfl
    constructor
    · constructor
      · intro h; linarith [h1.1 (by linarith)]
      · intro h; linarith [h1.2 (by linarith)]
    · constructor
      · intro h; linarith [h2.1 (by linarith)]
      · intro h; linarith [h2.2 (by linarith)]
  exact core2 (P := ‖p‖ ^ 2) (R := ‖r‖ ^ 2) (m := inner ℝ p r) (P' := ‖T p‖ ^ 2) (R' := ‖T r‖ ^ 2)
    (m' := inner ℝ (T p) (T r)) hy hyx hx1 (by positivity) (by positivity) (by positivity)
    (by positivity) cs cs'
    (sc _ _ _ _ o1 (by ring) (by ring)) (sc _ _ _ _ o2 (by ring) (by ring))
    (sc _ _ _ _ o3 (by ring) (by ring)) (sc _ _ _ _ o4 (by ring) (by ring))
    (sc _ _ _ _ o5 (by ring) (by ring))

/-- If the segments `q 0 q 2` and `q 1 q 3` cross, the four points form a parallelogram. -/
theorem cross {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (h : Reverses T q) (hq : Function.Injective q)
    (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (e : (1 + x) • q 0 + (1 - x) • q 2 = (1 + y) • q 1 + (1 - y) • q 3) :
    q 0 + q 2 = q 1 + q 3 := by
  -- ordered case
  have main : ∀ (q : Fin 4 → E), Reverses T q → Function.Injective q → ∀ x y : ℝ,
      0 ≤ y → y ≤ x → x ≤ 1 →
      (1 + x) • q 0 + (1 - x) • q 2 = (1 + y) • q 1 + (1 - y) • q 3 → q 0 + q 2 = q 1 + q 3 := by
    intro q h hq x y hy hyx hx1 e
    have hx0 : x = 0 := by
      refine cross0 h hq ((1 / 2 : ℝ) • (q 0 + q 2)) ((1 / 2 : ℝ) • (q 0 - q 2))
        ((1 / 2 : ℝ) • (q 1 - q 3)) x y hy hyx hx1 (by module) (by module) ?_ ?_
      · linear_combination (norm := module) (-(1 / 2) : ℝ) • e
      · linear_combination (norm := module) (-(1 / 2) : ℝ) • e
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simpa using e
  have pos : ∀ (q : Fin 4 → E), Reverses T q → Function.Injective q → ∀ x y : ℝ,
      0 ≤ y → 0 ≤ x → x ≤ 1 → y ≤ 1 →
      (1 + x) • q 0 + (1 - x) • q 2 = (1 + y) • q 1 + (1 - y) • q 3 → q 0 + q 2 = q 1 + q 3 := by
    intro q h hq x y hy hx hx1 hy1 e
    rcases le_total y x with hyx | hyx
    · exact main q h hq x y hy hyx hx1 e
    · have inj : Function.Injective (![1, 0, 3, 2] : Fin 4 → Fin 4) := by decide
      exact (main (q ∘ ![1, 0, 3, 2]) (h.comp inj) (hq.comp inj) y x hx hyx hy1 e.symm).symm
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have posx : ∀ (q : Fin 4 → E), Reverses T q → Function.Injective q → ∀ x y : ℝ,
      0 ≤ y → -1 ≤ x → x ≤ 1 → y ≤ 1 →
      (1 + x) • q 0 + (1 - x) • q 2 = (1 + y) • q 1 + (1 - y) • q 3 → q 0 + q 2 = q 1 + q 3 := by
    intro q h hq x y hy hx hx1 hy1 e
    rcases le_total 0 x with h0 | h0
    · exact pos q h hq x y hy h0 hx1 hy1 e
    · have inj : Function.Injective (![2, 1, 0, 3] : Fin 4 → Fin 4) := by decide
      have := pos (q ∘ ![2, 1, 0, 3]) (h.comp inj) (hq.comp inj) (-x) y hy (by linarith)
        (by linarith) hy1 (by
          show (1 + -x) • q 2 + (1 - -x) • q 0 = (1 + y) • q 1 + (1 - y) • q 3
          linear_combination (norm := module) e)
      have t : q 2 + q 0 = q 1 + q 3 := this
      rw [← t, add_comm]
  rcases le_total 0 y with h0 | h0
  · exact posx q h hq x y h0 hx1 hx2 hy2 e
  · have inj : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have := posx (q ∘ ![0, 3, 2, 1]) (h.comp inj) (hq.comp inj) x (-y) (by linarith) hx1 hx2
      (by linarith) (by
        show (1 + x) • q 0 + (1 - x) • q 2 = (1 + -y) • q 3 + (1 - -y) • q 1
        linear_combination (norm := module) e)
    have t : q 0 + q 2 = q 3 + q 1 := this
    rw [t, add_comm]

/-- Three collinear points: impossible. -/
theorem between {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q)
    (hq : Function.Injective q) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : Wbtw ℝ (q a) (q c) (q b)) : False := by
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := hw
  have e : q a - q c = t • (q a - q b) := by
    rw [← ht, AffineMap.lineMap_apply_module]; module
  have hd : 0 < dist (q a) (q b) := dist_pos.2 (hq.ne hab)
  have t1 : t ≠ 1 := by
    rintro rfl
    apply hq.ne hbc
    rw [one_smul] at e
    exact (sub_right_inj.1 e).symm
  have t2 : t < 1 := lt_of_le_of_ne h1 t1
  have d : dist (q a) (q c) = t * dist (q a) (q b) := by
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg h0]
  have d' : dist (T (q a)) (T (q c)) = t * dist (T (q a)) (T (q b)) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, e, map_smul, norm_smul,
      Real.norm_of_nonneg h0]
  have := (h a c a b hac hab).1 (by rw [d]; nlinarith)
  rw [d'] at this
  nlinarith [dist_nonneg (x := T (q a)) (y := T (q b))]

/-- The point `i` is closer to the vertex `a` than `b` and `c` are: impossible. -/
theorem near {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q) {i a b c : ι}
    (hia : i ≠ a) (hba : b ≠ a) (hca : c ≠ a) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (e : q i = u • q a + v • q b + w • q c)
    (h1 : dist (q i) (q a) < dist (q b) (q a)) (h2 : dist (q i) (q a) < dist (q c) (q a)) :
    False := by
  have k1 := (h i a b a hia hba).1 h1
  have k2 := (h i a c a hia hca).1 h2
  have e' : T (q i) - T (q a) = v • (T (q b) - T (q a)) + w • (T (q c) - T (q a)) := by
    rw [e]; simp only [map_add, map_smul]
    have : u = 1 - v - w := by linarith
    subst this; module
  have := norm_add_le (v • (T (q b) - T (q a))) (w • (T (q c) - T (q a)))
  rw [← e', norm_smul, norm_smul, Real.norm_of_nonneg hv, Real.norm_of_nonneg hw,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at this
  have hd := dist_nonneg (x := T (q b)) (y := T (q a))
  set D := dist (T (q i)) (T (q a))
  have hD : 0 < D := hd.trans_lt k1
  have a1 := mul_nonneg hu hD.le
  have a2 := mul_nonneg hv (sub_nonneg.2 k1.le)
  have a3 := mul_nonneg hw (sub_nonneg.2 k2.le)
  have a4 : u * D + v * D + w * D = D := by rw [← add_mul, ← add_mul, hs, one_mul]
  have b1 : u = 0 := (mul_eq_zero.1 (by linarith : u * D = 0)).resolve_right hD.ne'
  have b2 : v = 0 := (mul_eq_zero.1 (by linarith :
    v * (D - dist (T (q b)) (T (q a))) = 0)).resolve_right (sub_pos.2 k1).ne'
  have b3 : w = 0 := (mul_eq_zero.1 (by linarith :
    w * (D - dist (T (q c)) (T (q a))) = 0)).resolve_right (sub_pos.2 k2).ne'
  linarith

theorem inside0 {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q)
    (hq : Function.Injective q) {i a b c : ι}
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (e : q i = u • q a + v • q b + w • q c)
    (m1 : dist (q b) (q c) ≤ dist (q a) (q b)) (m2 : dist (q a) (q c) ≤ dist (q a) (q b)) :
    False := by
  have A : dist (q a) (q c) ≤ dist (q i) (q a) := by
    by_contra hn; push Not at hn
    exact near h hia hab.symm hac.symm hu hv hw hs e
      (by rw [dist_comm (q b)]; linarith) (by rwa [dist_comm (q c)])
  have B : dist (q b) (q c) ≤ dist (q i) (q b) := by
    by_contra hn; push Not at hn
    exact near h hib hab hbc.symm hv hu hw (by linarith) (by rw [e]; module)
      (by linarith) (by rwa [dist_comm (q c)])
  have eA : q i - q a = v • (q b - q a) + w • (q c - q a) := by
    rw [e]; have : u = 1 - v - w := by linarith
    subst this; module
  have eB : q i - q b = u • (q a - q b) + w • (q c - q b) := by
    rw [e]; have : v = 1 - u - w := by linarith
    subst this; module
  have nA := norm_add_le (v • (q b - q a)) (w • (q c - q a))
  rw [← eA, norm_smul, norm_smul, Real.norm_of_nonneg hv, Real.norm_of_nonneg hw,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at nA
  have nB := norm_add_le (u • (q a - q b)) (w • (q c - q b))
  rw [← eB, norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hw,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at nB
  rw [dist_comm (q b) (q a), dist_comm (q c)] at nA
  rw [dist_comm (q c)] at nB
  have tri := dist_triangle (q a) (q c) (q b)
  rw [dist_comm (q c) (q b)] at tri
  rcases tri.lt_or_eq with hlt | heq
  · have huv : u + v = 0 := by
      by_contra hne
      have : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      nlinarith
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hw1 : w = 1 := by linarith
    subst hu0; subst hv0; subst hw1
    exact hq.ne hic (by rw [e]; simp)
  · refine between h hq hab hac hbc (dist_add_dist_eq_iff.1 ?_)
    rw [dist_comm (q c) (q b)]; exact heq.symm

theorem inside {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q)
    (hq : Function.Injective q) {i a b c : ι}
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (e : q i = u • q a + v • q b + w • q c) : False := by
  rcases le_total (dist (q b) (q c)) (dist (q a) (q b)) with h1 | h1
  · rcases le_total (dist (q a) (q c)) (dist (q a) (q b)) with h2 | h2
    · exact inside0 h hq hia hib hic hab hac hbc hu hv hw hs e h1 h2
    · exact inside0 h hq hia hic hib hac hab hbc.symm hu hw hv (by linarith) (by rw [e]; module)
        (by rw [dist_comm (q c)]; linarith) h2
  · rcases le_total (dist (q a) (q c)) (dist (q b) (q c)) with h2 | h2
    · exact inside0 h hq hib hic hia hbc hab.symm hac.symm hv hw hu (by linarith)
        (by rw [e]; module) (by rwa [dist_comm (q c)]) (by rwa [dist_comm (q b) (q a)])
    · exact inside0 h hq hia hic hib hac hab hbc.symm hu hw hv (by linarith) (by rw [e]; module)
        (by rwa [dist_comm (q c)]) (by linarith)

/-- Version with weights: a point in the triangle of the other three. -/
theorem tri {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q)
    (hq : Function.Injective q) {i a b c : ι}
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : t < 0)
    (hs : t + u + v + w = 0) (e : t • q i + u • q a + v • q b + w • q c = 0) : False := by
  have ht0 : t ≠ 0 := ht.ne
  have hn : 0 < -t := by linarith
  refine inside h hq hia hib hic hab hac hbc (u := u / -t) (v := v / -t) (w := w / -t)
    (by positivity) (by positivity) (by positivity) (by field_simp; linarith) ?_
  have : q i = (-t)⁻¹ • ((-t) • q i) := by rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  rw [this, show (-t) • q i = u • q a + v • q b + w • q c by linear_combination (norm := module) -e]
  simp only [div_eq_inv_mul, mul_smul, smul_add]

/-- Version with weights: two crossing segments. -/
theorem crossw {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} (h : Reverses T q)
    (hq : Function.Injective q) (a b c d : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {s t u v : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) (hu : 0 ≤ u) (hv : v ≤ 0) (hsu : 0 < s + u)
    (h0 : s + t + u + v = 0) (e : s • q a + t • q b + u • q c + v • q d = 0) :
    q a + q c = q b + q d := by
  have inj : Function.Injective (![a, b, c, d] : Fin 4 → ι) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hv' : v = -(s + t + u) := by linarith
  refine cross (h.comp inj) (hq.comp inj) ((s - u) / (s + u)) ((t - v) / (t + v)) ?_ ?_ ?_
  · rw [abs_le, le_div_iff₀ hsu, div_le_iff₀ hsu]; constructor <;> linarith
  · have : t + v < 0 := by linarith
    rw [abs_le, le_div_iff_of_neg this, div_le_iff_of_neg this]; constructor <;> linarith
  · show (1 + (s - u) / (s + u)) • q a + (1 - (s - u) / (s + u)) • q c
      = (1 + (t - v) / (t + v)) • q b + (1 - (t - v) / (t + v)) • q d
    have e1 : 1 + (s - u) / (s + u) = (2 / (s + u)) * s := by field_simp; ring
    have e2 : 1 - (s - u) / (s + u) = (2 / (s + u)) * u := by field_simp; ring
    have tv : t + v = -(s + u) := by linarith
    have e3 : 1 + (t - v) / (t + v) = -(2 / (s + u)) * t := by
      rw [tv]; field_simp; linarith
    have e4 : 1 - (t - v) / (t + v) = -(2 / (s + u)) * v := by
      rw [tv]; field_simp; linarith
    rw [e1, e2, e3, e4]
    linear_combination (norm := module) (2 / (s + u)) • e

theorem par {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (a b c d : G)
    (e : a + c = b + d) : dist a c ^ 2 + dist b d ^ 2 = 2 * dist a b ^ 2 + 2 * dist b c ^ 2 := by
    have hd : d = a + c - b := by rw [e]; abel
    have := parallelogram_law_with_norm ℝ (a - b) (b - c)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hd,
      show a - c = (a - b) + (b - c) by abel, ← norm_neg (b - (a + c - b)),
      show -(b - (a + c - b)) = (a - b) - (b - c) by abel]
    nlinarith

/-- In a reversible parallelogram, the shorter diagonal is shorter than the sides. -/
theorem diag {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (h : Reverses T q) (hq : Function.Injective q)
    (e : q 0 + q 2 = q 1 + q 3) (hd : dist (q 0) (q 2) ≤ dist (q 1) (q 3)) :
    dist (q 0) (q 2) < dist (q 0) (q 1) ∧ dist (q 0) (q 2) < dist (q 1) (q 2) := by
  have p1 := par _ _ _ _ e
  have p2 := par (T (q 0)) (T (q 1)) (T (q 2)) (T (q 3)) (by rw [← map_add, ← map_add, e])
  have o1 := opp_of h (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 2 by decide)
  have o2 := opp_of h (show (1 : Fin 4) ≠ 2 by decide) (show (0 : Fin 4) ≠ 2 by decide)
  have o3 := opp_of h (show (1 : Fin 4) ≠ 3 by decide) (show (0 : Fin 4) ≠ 1 by decide)
  have o4 := opp_of h (show (1 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide)
  have hs1 : 0 < dist (q 0) (q 1) := dist_pos.2 (hq.ne (by decide))
  have hs2 : 0 < dist (q 1) (q 2) := dist_pos.2 (hq.ne (by decide))
  have hd2 : dist (q 0) (q 2) ^ 2 ≤ dist (q 1) (q 3) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  have nn : ∀ a b : ℝ, Opp a b → a ≤ 0 → 0 ≤ b := by
    intro a b o ha
    by_contra hb; push Not at hb; linarith [o.1.2 hb]
  constructor
  · by_contra hn; push Not at hn
    have k : dist (q 0) (q 1) ^ 2 ≤ dist (q 0) (q 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hn 2
    have j1 := nn _ _ o1 (by linarith)
    have j2 := o4.1.1 (by nlinarith)
    nlinarith [sq_nonneg (dist (T (q 1)) (T (q 3))), sq_nonneg (dist (T (q 0)) (T (q 2)))]
  · by_contra hn; push Not at hn
    have k : dist (q 1) (q 2) ^ 2 ≤ dist (q 0) (q 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hn 2
    have j1 := nn _ _ o2 (by linarith)
    have j2 := o3.1.1 (by nlinarith)
    nlinarith [sq_nonneg (dist (T (q 1)) (T (q 3))), sq_nonneg (dist (T (q 0)) (T (q 2)))]

/-- Four distinct points of the plane: if a linear map reverses the order of the distances,
they are the vertices of a parallelogram. -/
theorem parallelogram [Fact (Module.finrank ℝ E = 2)] {T : E →ₗ[ℝ] F} {q : Fin 4 → E}
    (h : Reverses T q) (hq : Function.Injective q) :
    q 0 + q 1 = q 2 + q 3 ∨ q 0 + q 2 = q 1 + q 3 ∨ q 0 + q 3 = q 1 + q 2 := by
  have hfin : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have hdep : ¬ AffineIndependent ℝ q := by
    intro ha
    have := ha.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
    rw [Fact.out (p := Module.finrank ℝ E = 2)] at h2
    simp at this
    omega
  rw [affineIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨s, w, hw0, hwe, i0, hi0, hi0'⟩ := hdep
  -- zero weights outside `s`
  obtain ⟨z, hz0, hze, hz⟩ : ∃ z : Fin 4 → ℝ, ∑ i, z i = 0 ∧ ∑ i, z i • q i = 0 ∧ z i0 ≠ 0 := by
    refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, by simpa [hi0] using hi0'⟩
    · simpa using hw0
    · simpa [ite_smul] using hwe
  clear hw0 hwe hi0'
  rw [Fin.sum_univ_four] at hz0 hze
  have hnz : ¬ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0) := by
    rintro ⟨a, b, c, d⟩
    fin_cases i0 <;> simp_all
  generalize z 0 = a at *
  generalize z 1 = b at *
  generalize z 2 = c at *
  generalize z 3 = d at *
  clear hz hi0 i0 z s w
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  -- three nonnegative weights, one nonpositive
  have T3 : ∀ (i j k l : Fin 4) (t u v w : ℝ), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      t ≤ 0 → 0 ≤ u → 0 ≤ v → 0 ≤ w → t + u + v + w = 0 → ¬ (t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0) →
      t • q i + u • q j + v • q k + w • q l = 0 → False := by
    intro i j k l t u v w h1 h2 h3 h4 h5 h6 ht hu hv hw hs hn e
    have ht' : t < 0 := by
      rcases ht.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨h, by linarith, by linarith, by linarith⟩ hn
    exact tri h hq h1 h2 h3 h4 h5 h6 hu hv hw ht' hs e
  have X : ∀ (i j k l : Fin 4) (s t u v : ℝ), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ s → t ≤ 0 → 0 ≤ u → v ≤ 0 → s + t + u + v = 0 → ¬ (s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0) →
      s • q i + t • q j + u • q k + v • q l = 0 → q i + q k = q j + q l := by
    intro i j k l s t u v h1 h2 h3 h4 h5 h6 hs ht hu hv h0 hn e
    refine crossw h hq i j k l h1 h2 h3 h4 h5 h6 hs ht hu hv ?_ h0 e
    by_contra hc; push Not at hc
    exact hn ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hneg : ¬ (-a = 0 ∧ -b = 0 ∧ -c = 0 ∧ -d = 0) := by simpa using hnz
  have eneg : (-a) • q 0 + (-b) • q 1 + (-c) • q 2 + (-d) • q 3 = 0 := by
    linear_combination (norm := module) -hze
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 d with hd | hd
  · exact absurd ⟨by linarith, by linarith, by linarith, by linarith⟩ hnz
  · exact (T3 3 0 1 2 d a b c n03.symm n13.symm n23.symm n01 n02 n12 hd ha hb hc (by linarith)
      (by tauto) (by linear_combination (norm := module) hze)).elim
  · exact (T3 2 0 1 3 c a b d n02.symm n12.symm n23 n01 n03 n13 hc ha hb hd (by linarith)
      (by tauto) (by linear_combination (norm := module) hze)).elim
  · exact Or.inl (X 0 2 1 3 a c b d n02 n01 n03 n12.symm n23 n13 ha hc hb hd (by linarith)
      (by tauto) (by linear_combination (norm := module) hze))
  · exact (T3 1 0 2 3 b a c d n01.symm n12 n13 n02 n03 n23 hb ha hc hd (by linarith)
      (by tauto) (by linear_combination (norm := module) hze)).elim
  · exact Or.inr (Or.inl (X 0 1 2 3 a b c d n01 n02 n03 n12 n13 n23 ha hb hc hd (by linarith)
      (by tauto) (by linear_combination (norm := module) hze)))
  · exact Or.inr (Or.inr (X 0 1 3 2 a b d c n01 n03 n02 n13 n12 n23.symm ha hb hd hc
      (by linarith) (by tauto) (by linear_combination (norm := module) hze)))
  · exact (T3 0 1 2 3 (-a) (-b) (-c) (-d) n01 n02 n03 n12 n13 n23 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by tauto) eneg).elim
  · exact (T3 0 1 2 3 a b c d n01 n02 n03 n12 n13 n23 ha hb hc hd (by linarith)
      (by tauto) hze).elim
  · exact Or.inr (Or.inr (X 0 1 3 2 (-a) (-b) (-d) (-c) n01 n03 n02 n13 n12 n23.symm (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by tauto) (by linear_combination (norm := module) eneg)))
  · exact Or.inr (Or.inl (X 0 1 2 3 (-a) (-b) (-c) (-d) n01 n02 n03 n12 n13 n23 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by tauto) eneg))
  · exact (T3 1 0 2 3 (-b) (-a) (-c) (-d) n01.symm n12 n13 n02 n03 n23 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by tauto) (by linear_combination (norm := module) eneg)).elim
  · exact Or.inl (X 0 2 1 3 (-a) (-c) (-b) (-d) n02 n01 n03 n12.symm n23 n13 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by tauto) (by linear_combination (norm := module) eneg))
  · exact (T3 2 0 1 3 (-c) (-a) (-b) (-d) n02.symm n12.symm n23 n01 n03 n13 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by tauto) (by linear_combination (norm := module) eneg)).elim
  · exact (T3 3 0 1 2 (-d) (-a) (-b) (-c) n03.symm n13.symm n23.symm n01 n02 n12 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by tauto) (by linear_combination (norm := module) eneg)).elim
  · exact absurd ⟨by linarith, by linarith, by linarith, by linarith⟩ hnz

/-- **Five points.** No linear map reverses all distances between five distinct points of the plane. -/
theorem five [Fact (Module.finrank ℝ E = 2)] {T : E →ₗ[ℝ] F} {q : Fin 5 → E}
    (hq : Function.Injective q) : ¬ Reverses T q := by
  intro h
  have i1 : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  have i2 : Function.Injective (![0, 1, 2, 4] : Fin 4 → Fin 5) := by decide
  have p1 : q 0 + q 1 = q 2 + q 3 ∨ q 0 + q 2 = q 1 + q 3 ∨ q 0 + q 3 = q 1 + q 2 :=
    parallelogram (h.comp i1) (hq.comp i1)
  have p2 : q 0 + q 1 = q 2 + q 4 ∨ q 0 + q 2 = q 1 + q 4 ∨ q 0 + q 4 = q 1 + q 2 :=
    parallelogram (h.comp i2) (hq.comp i2)
  have n34 : q 3 ≠ q 4 := hq.ne (by decide)
  have mid : ∀ i : Fin 5, i ≠ 3 → i ≠ 4 → q 3 + q 4 = (2 : ℝ) • q i → False := by
    intro i h3 h4 e
    refine between h hq (a := 3) (b := 4) (c := i) (by decide) h3.symm h4.symm
      ⟨1 / 2, by norm_num, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) (1 / 2 : ℝ) • e
  rcases p1 with p1 | p1 | p1 <;> rcases p2 with p2 | p2 | p2
  · exact n34 (add_left_cancel (p1.symm.trans p2))
  · exact mid 0 (by decide) (by decide) (by linear_combination (norm := module) -p1 - p2)
  · exact mid 1 (by decide) (by decide) (by linear_combination (norm := module) -p1 + p2)
  · exact mid 0 (by decide) (by decide) (by linear_combination (norm := module) -p1 - p2)
  · exact n34 (add_left_cancel (p1.symm.trans p2))
  · exact mid 2 (by decide) (by decide) (by linear_combination (norm := module) -p1 + p2)
  · exact mid 1 (by decide) (by decide) (by linear_combination (norm := module) p1 - p2)
  · exact mid 2 (by decide) (by decide) (by linear_combination (norm := module) p1 - p2)
  · exact n34 (add_left_cancel (p1.trans p2.symm))

theorem exists_lin {ι : Type*} (v : ι → E) (hv : LinearIndependent ℝ v) (w : ι → E) :
    ∃ T : E →ₗ[ℝ] E, ∀ i, T (v i) = w i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr ℝ w)
  refine ⟨g, fun i => ?_⟩
  have := congrArg (fun f => f (Module.Basis.span hv i)) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
    Module.Basis.constr_basis, Module.Basis.coe_span_apply] at this
  exact this

/-- Converse: the linear map sending each vertex to the next one works. -/
theorem converse {q : Fin 4 → E} (e : q 0 + q 2 = q 1 + q 3)
    (hl : LinearIndependent ℝ ![q 0 - q 2, q 1 - q 3])
    (h1 : dist (q 0) (q 2) < dist (q 0) (q 1)) (h2 : dist (q 0) (q 2) < dist (q 1) (q 2)) :
    ∃ T : E →ₗ[ℝ] E, Reverses T q := by
  obtain ⟨T, hT⟩ := exists_lin _ hl ![q 1 - q 3, q 2 - q 0]
  have t0 : T (q 0) - T (q 2) = q 1 - q 3 := by rw [← map_sub]; exact hT 0
  have t1 : T (q 1) - T (q 3) = q 2 - q 0 := by rw [← map_sub]; exact hT 1
  have t2 : T (q 0) + T (q 2) = T (q 1) + T (q 3) := by rw [← map_add, ← map_add, e]
  refine ⟨T, ?_⟩
  have s02 : dist (T (q 0)) (T (q 2)) = dist (q 1) (q 3) := by
    rw [dist_eq_norm, t0, dist_eq_norm]
  have s13 : dist (T (q 1)) (T (q 3)) = dist (q 0) (q 2) := by
    rw [dist_eq_norm, t1, dist_comm, dist_eq_norm]
  have s01 : dist (T (q 0)) (T (q 1)) = dist (q 1) (q 2) := by
    rw [dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) (1 / 2 : ℝ) • (t0 - t1 + t2 + e)
  have s12 : dist (T (q 1)) (T (q 2)) = dist (q 0) (q 1) := by
    rw [dist_comm (q 0), dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) (1 / 2 : ℝ) • (t0 + t1 - t2 + e)
  have s23 : dist (T (q 2)) (T (q 3)) = dist (q 1) (q 2) := by
    rw [dist_comm (q 1), dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) (1 / 2 : ℝ) • (-t0 + t1 + t2 - e)
  have s03 : dist (T (q 0)) (T (q 3)) = dist (q 0) (q 1) := by
    rw [dist_comm (q 0), dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) (1 / 2 : ℝ) • (t0 + t1 + t2 + e)
  have r23 : dist (q 2) (q 3) = dist (q 0) (q 1) := by
    rw [dist_comm (q 0), dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) e
  have r03 : dist (q 0) (q 3) = dist (q 1) (q 2) := by
    rw [dist_eq_norm, dist_eq_norm]; congr 1
    linear_combination (norm := module) e
  have par : dist (q 0) (q 2) ^ 2 + dist (q 1) (q 3) ^ 2
      = 2 * dist (q 0) (q 1) ^ 2 + 2 * dist (q 1) (q 2) ^ 2 := by
    have := parallelogram_law_with_norm ℝ (q 0 - q 1) (q 1 - q 2)
    have hd : q 3 = q 0 + q 2 - q 1 := by rw [e]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hd,
      show q 0 - q 2 = (q 0 - q 1) + (q 1 - q 2) by abel, ← norm_neg (q 1 - (q 0 + q 2 - q 1)),
      show -(q 1 - (q 0 + q 2 - q 1)) = (q 0 - q 1) - (q 1 - q 2) by abel]
    nlinarith
  have h3 : dist (q 0) (q 1) < dist (q 1) (q 3) := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    nlinarith [dist_nonneg (x := q 0) (y := q 2)]
  have h4 : dist (q 1) (q 2) < dist (q 1) (q 3) := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    nlinarith [dist_nonneg (x := q 0) (y := q 2)]
  have g : ∀ i j : Fin 4, i ≠ j →
      (dist (q i) (q j) = dist (q 0) (q 2) ∧ dist (T (q i)) (T (q j)) = dist (q 1) (q 3)) ∨
      (dist (q i) (q j) = dist (q 1) (q 3) ∧ dist (T (q i)) (T (q j)) = dist (q 0) (q 2)) ∨
      (dist (q i) (q j) = dist (q 0) (q 1) ∧ dist (T (q i)) (T (q j)) = dist (q 1) (q 2)) ∨
      (dist (q i) (q j) = dist (q 1) (q 2) ∧ dist (T (q i)) (T (q j)) = dist (q 0) (q 1)) := by
    have w : ∀ i j : Fin 4, i < j →
      (dist (q i) (q j) = dist (q 0) (q 2) ∧ dist (T (q i)) (T (q j)) = dist (q 1) (q 3)) ∨
      (dist (q i) (q j) = dist (q 1) (q 3) ∧ dist (T (q i)) (T (q j)) = dist (q 0) (q 2)) ∨
      (dist (q i) (q j) = dist (q 0) (q 1) ∧ dist (T (q i)) (T (q j)) = dist (q 1) (q 2)) ∨
      (dist (q i) (q j) = dist (q 1) (q 2) ∧ dist (T (q i)) (T (q j)) = dist (q 0) (q 1)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact Or.inl ⟨rfl, s02⟩
        | exact Or.inr (Or.inl ⟨rfl, s13⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, s01⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, s12⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨r23, s23⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨r03, s03⟩))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact w i j h
    · rw [dist_comm (q i), dist_comm (T (q i))]; exact w j i h
  intro i j k l hij hkl
  rcases g i j hij with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases g k l hkl with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
    rw [a, b, c, d] <;> constructor <;> intro _ <;> linarith

/-- A strictly decreasing function of the distances does reverse the order. -/
theorem reverses_of_strictAnti {ι : Type*} {T : E →ₗ[ℝ] F} {q : ι → E} {f : ℝ → ℝ}
    (hf : StrictAntiOn f (Set.Ici 0))
    (h : ∀ i j, i ≠ j → dist (T (q i)) (T (q j)) = f (dist (q i) (q j))) : Reverses T q := by
  intro i j k l hij hkl
  rw [h i j hij, h k l hkl]
  exact (hf.lt_iff_gt (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 dist_nonneg)).symm

/-- A reversible parallelogram is not flat. -/
theorem flat {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (h : Reverses T q) (hq : Function.Injective q)
    (e : q 0 + q 2 = q 1 + q 3) : LinearIndependent ℝ ![q 0 - q 2, q 1 - q 3] := by
  have hp : q 0 - q 2 ≠ 0 := sub_ne_zero.2 (hq.ne (by decide))
  rw [LinearIndependent.pair_iff' hp]
  intro c hc
  rcases le_total |c| 1 with h1 | h1
  · obtain ⟨h2, h3⟩ := abs_le.1 h1
    refine between h hq (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
      ⟨(1 - c) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • hc
  · have c0 : c ≠ 0 := by rintro rfl; simp at h1; linarith
    have h2 : |c⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h1
    obtain ⟨h2, h3⟩ := abs_le.1 h2
    have hc' : c⁻¹ • (q 1 - q 3) = q 0 - q 2 := by rw [← hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
    refine between h hq (a := 1) (b := 3) (c := 0) (by decide) (by decide) (by decide)
      ⟨(1 - c⁻¹) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) (-(1 / 2) : ℝ) • e + (1 / 2 : ℝ) • hc'

theorem good_of {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (h : Reverses T q) (hq : Function.Injective q)
    (e : q 0 + q 2 = q 1 + q 3) : Good (q 0) (q 1) (q 2) (q 3) ∨ Good (q 1) (q 2) (q 3) (q 0) := by
  rcases le_total (dist (q 0) (q 2)) (dist (q 1) (q 3)) with hd | hd
  · exact Or.inl ⟨e, flat h hq e, diag h hq e hd⟩
  · right
    have inj : Function.Injective (![1, 2, 3, 0] : Fin 4 → Fin 4) := by decide
    have H := h.comp inj
    have Q := hq.comp inj
    generalize hr : q ∘ (![1, 2, 3, 0] : Fin 4 → Fin 4) = r at H Q
    have r0 : r 0 = q 1 := by rw [← hr]; rfl
    have r1 : r 1 = q 2 := by rw [← hr]; rfl
    have r2 : r 2 = q 3 := by rw [← hr]; rfl
    have r3 : r 3 = q 0 := by rw [← hr]; rfl
    have e' : r 0 + r 2 = r 1 + r 3 := by rw [r0, r1, r2, r3, ← e, add_comm]
    have hd' : dist (r 0) (r 2) ≤ dist (r 1) (r 3) := by
      rw [r0, r1, r2, r3, dist_comm (q 2)]; exact hd
    rw [← r0, ← r1, ← r2, ← r3]
    exact ⟨e', flat H Q e', diag H Q e' hd'⟩

theorem reverses_perm {T : E →ₗ[ℝ] F} {q : Fin 4 → E} (s t : Fin 4 → Fin 4)
    (st : ∀ i, s (t i) = i) (h : Reverses T (q ∘ s)) : Reverses T q := by
  have := h.comp (s := t) (fun i j hij => by rw [← st i, hij, st j])
  have e : (q ∘ s) ∘ t = q := by funext i; simp [st]
  rwa [e] at this

/-- **Four points.** Some linear map reverses all distances between four distinct points of the plane if and
only if, in some order, they form a non-flat parallelogram with a diagonal shorter than its sides. -/
theorem characterization [Fact (Module.finrank ℝ E = 2)] {q : Fin 4 → E}
    (hq : Function.Injective q) :
    (∃ T : E →ₗ[ℝ] E, Reverses T q) ↔
      ∃ s : Equiv.Perm (Fin 4), Good (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) := by
  constructor
  · rintro ⟨T, h⟩
    have key : ∀ s : Equiv.Perm (Fin 4), q (s 0) + q (s 2) = q (s 1) + q (s 3) →
        ∃ s : Equiv.Perm (Fin 4), Good (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) := by
      intro s e
      rcases good_of (h.comp s.injective) (hq.comp s.injective) e with g | g
      · exact ⟨s, g⟩
      · exact ⟨(finRotate 4).trans s, g⟩
    rcases parallelogram h hq with e | e | e
    · exact key (Equiv.swap 1 2) e
    · exact key 1 e
    · exact key (Equiv.swap 2 3) e
  · rintro ⟨s, e, hl, h1, h2⟩
    obtain ⟨T, hT⟩ := converse (q := q ∘ s) e hl h1 h2
    exact ⟨T, reverses_perm s s.symm (fun i => by simp) hT⟩

end InvertingDistances
