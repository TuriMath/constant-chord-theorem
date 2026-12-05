import Theorems.ConstantChordTheorem.Equiv

/-!
# Constant chord theorem — proof (Euler)

We prove statement B in coordinates (via complex numbers) and transport it to A with `equiv`.

Maths. Let `o` be the centre of `k₁`, `c` the centre of `k₂`, `u = Z-P`, `w = Z-Q`.
* `P₁ - c` is the reflection of `P - c` across the line perpendicular to `u`, i.e.
  `(P₁-c)·ū = -u·conj(P-c)`; likewise for `Q₁`.
* For `Z` on `k₁`: `u·w̄·conj(P-o) = ū·w·conj(Q-o)` (inscribed angle theorem, algebraically).
* Hence `(P₁-c)·conj(Q₁-c)` does not depend on `Z`, and
  `|P₁-Q₁|² = |P₁-c|² + |Q₁-c|² - 2 Re((P₁-c) conj(Q₁-c))` is constant.
-/

namespace TuriMath.ConstantChordTheorem

open ComplexConjugate

/-- Pair to complex number. -/
def toC (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2⟩

lemma onCircle_iff (o : ℝ × ℝ) (r : ℝ) (X : ℝ × ℝ) :
    B.OnCircle o r X ↔ (toC X - toC o) * conj (toC X - toC o) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply, Complex.ofReal_inj]
  simp only [B.OnCircle, toC, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

lemma secondInter_cx (c : ℝ × ℝ) (r : ℝ) (Z P X : ℝ × ℝ) (hP : B.OnCircle c r P) (hne : Z ≠ P)
    (h : B.SecondInter c r Z P X) :
    (toC X - toC c) * conj (toC Z - toC P) = -(toC Z - toC P) * conj (toC P - toC c) := by
  have hne' : ¬ (Z.1 = P.1 ∧ Z.2 = P.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
  have hP' : (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 = r ^ 2 := hP
  have h1 := (secondInter_iff c.1 c.2 r P.1 P.2 Z.1 Z.2 X.1 X.2 hP' hne').1 h
  have hD : (Z.1 - P.1) ^ 2 + (Z.2 - P.2) ^ 2 ≠ 0 := by
    intro h0
    apply hne'
    constructor <;> nlinarith [sq_nonneg (Z.1 - P.1), sq_nonneg (Z.2 - P.2)]
  obtain ⟨hx1, hx2⟩ := Prod.mk.inj h1
  apply Complex.ext
  · simp only [toC, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    rw [hx1, hx2]
    field_simp
    ring
  · simp only [toC, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    rw [hx1, hx2]
    field_simp
    ring

lemma circle_key (z p q : ℂ) (R : ℂ) (hz : z * conj z = R) (hp : p * conj p = R)
    (hq : q * conj q = R) :
    (z - p) * conj (z - q) * conj p = conj (z - p) * (z - q) * conj q := by
  simp only [map_sub]
  linear_combination (conj p - conj q) * hz - (conj z - conj q) * hp + (conj z - conj p) * hq

lemma inv_of_Z (o c P Q Z P₁ Q₁ : ℂ) (R : ℂ)
    (hz : (Z - o) * conj (Z - o) = R) (hp : (P - o) * conj (P - o) = R)
    (hq : (Q - o) * conj (Q - o) = R) (hZP : Z ≠ P) (hZQ : Z ≠ Q)
    (hA : (P₁ - c) * conj (Z - P) = -(Z - P) * conj (P - c))
    (hB : (Q₁ - c) * conj (Z - Q) = -(Z - Q) * conj (Q - c)) :
    (P₁ - c) * conj (Q₁ - c) * conj (P - o) = conj (Q - o) * conj (P - c) * (Q - c) := by
  have key := circle_key (Z - o) (P - o) (Q - o) R hz hp hq
  simp only [sub_sub_sub_cancel_right] at key
  have hB' := congrArg conj hB
  simp only [map_mul, map_sub, map_neg, Complex.conj_conj] at hB'
  have hN : conj (Z - P) * (Z - Q) ≠ 0 := by
    apply mul_ne_zero
    · rw [map_ne_zero]; exact sub_ne_zero.2 hZP
    · exact sub_ne_zero.2 hZQ
  apply mul_left_cancel₀ hN
  simp only [map_sub] at hA hB key ⊢
  linear_combination ((conj Q₁ - conj c) * (Z - Q) * (conj P - conj o)) * hA
    + (-(Z - P) * (conj P - conj c) * (conj P - conj o)) * hB'
    + ((conj P - conj c) * (Q - c)) * key

lemma toC_inj {x y : ℝ × ℝ} (h : toC x = toC y) : x = y := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  exact Prod.ext h1 h2

lemma len_sq (X Y : ℝ × ℝ) :
    (((X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2 : ℝ) : ℂ) = (toC X - toC Y) * conj (toC X - toC Y) := by
  rw [Complex.mul_conj, Complex.normSq_apply]
  simp only [toC, Complex.sub_re, Complex.sub_im]
  push_cast
  ring

/-- The invariant `(P₁-c) conj(Q₁-c)` as a function of the data for one `Z`. -/
lemma inv_B (O₁ O₂ P Q : ℝ × ℝ) (r₁ r₂ : ℝ)
    (hP1 : B.OnCircle O₁ r₁ P) (hQ1 : B.OnCircle O₁ r₁ Q)
    (hP2 : B.OnCircle O₂ r₂ P) (hQ2 : B.OnCircle O₂ r₂ Q)
    (Z P₁ Q₁ : ℝ × ℝ) (hZ : B.OnCircle O₁ r₁ Z) (hZP : Z ≠ P) (hZQ : Z ≠ Q)
    (h1 : B.SecondInter O₂ r₂ Z P P₁) (h2 : B.SecondInter O₂ r₂ Z Q Q₁) :
    (toC P₁ - toC O₂) * conj (toC Q₁ - toC O₂) * conj (toC P - toC O₁) =
      conj (toC Q - toC O₁) * conj (toC P - toC O₂) * (toC Q - toC O₂) := by
  refine inv_of_Z (toC O₁) (toC O₂) (toC P) (toC Q) (toC Z) (toC P₁) (toC Q₁) _
    ((onCircle_iff _ _ _).1 hZ) ((onCircle_iff _ _ _).1 hP1) ((onCircle_iff _ _ _).1 hQ1) ?_ ?_
    (secondInter_cx O₂ r₂ Z P P₁ hP2 hZP h1) (secondInter_cx O₂ r₂ Z Q Q₁ hQ2 hZQ h2)
  · exact fun h => hZP (toC_inj h)
  · exact fun h => hZQ (toC_inj h)

lemma statementB : B.Statement := by
  intro O₁ O₂ P Q r₁ r₂ hr₁ hr₂ hk hPQ hP1 hQ1 hP2 hQ2 Z P₁ Q₁ Z' P₁' Q₁'
    hZ hZP hZQ hs1 hs2 hZ' hZP' hZQ' hs1' hs2'
  have i1 := inv_B O₁ O₂ P Q r₁ r₂ hP1 hQ1 hP2 hQ2 Z P₁ Q₁ hZ hZP hZQ hs1 hs2
  have i2 := inv_B O₁ O₂ P Q r₁ r₂ hP1 hQ1 hP2 hQ2 Z' P₁' Q₁' hZ' hZP' hZQ' hs1' hs2'
  have hp : conj (toC P - toC O₁) ≠ 0 := by
    rw [map_ne_zero]
    intro h
    have := (onCircle_iff _ _ _).1 hP1
    rw [h, zero_mul] at this
    have h0 : ((r₁ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr₁ 2).ne'
    exact h0 this.symm
  have hm : (toC P₁ - toC O₂) * conj (toC Q₁ - toC O₂) =
      (toC P₁' - toC O₂) * conj (toC Q₁' - toC O₂) :=
    mul_right_cancel₀ hp (i1.trans i2.symm)
  have a1 := (onCircle_iff _ _ _).1 hs1.1
  have b1 := (onCircle_iff _ _ _).1 hs2.1
  have a2 := (onCircle_iff _ _ _).1 hs1'.1
  have b2 := (onCircle_iff _ _ _).1 hs2'.1
  have hmc := congrArg conj hm
  simp only [map_mul, Complex.conj_conj] at hmc
  have hsq : (((P₁.1 - Q₁.1) ^ 2 + (P₁.2 - Q₁.2) ^ 2 : ℝ) : ℂ) =
      (((P₁'.1 - Q₁'.1) ^ 2 + (P₁'.2 - Q₁'.2) ^ 2 : ℝ) : ℂ) := by
    rw [len_sq, len_sq]
    have e1 : toC P₁ - toC Q₁ = (toC P₁ - toC O₂) - (toC Q₁ - toC O₂) := by ring
    have e2 : toC P₁' - toC Q₁' = (toC P₁' - toC O₂) - (toC Q₁' - toC O₂) := by ring
    have gen : ∀ A B : ℂ, (A - B) * conj (A - B) =
        A * conj A + B * conj B - A * conj B - conj A * B := by
      intro A B; rw [map_sub]; ring
    rw [e1, e2, gen (toC P₁ - toC O₂) (toC Q₁ - toC O₂), gen (toC P₁' - toC O₂) (toC Q₁' - toC O₂)]
    linear_combination a1 + b1 - a2 - b2 - hm - hmc
  unfold B.len
  rw [Complex.ofReal_inj.1 hsq]

/-- **Constant chord theorem.** -/
theorem main : A.Statement := equiv.2 statementB

end TuriMath.ConstantChordTheorem
