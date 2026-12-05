import Mathlib

/-!
# Constant chord theorem — statement B (Gauss, blind formalizer)

Source (issue TuriMath/constant-chord-theorem#1, quoted exactly):
> The circles k₁ and k₂ intersect in the points P and Q. Z₁ is an arbitrary point on k₁ being
> different from P and Q. The lines Z₁P and Z₁Q intersect the circle k₂ in P₁ and Q₁. The constant
> chord theorem then states that the length of the chord P₁Q₁ in k₂ does not depend on the location
> of Z₁ on k₁, in other words the length is constant.

This version is deliberately elementary: the plane is `ℝ × ℝ` with explicit coordinates, a circle
is a centre and a radius, and everything is a polynomial equation. (The sup-metric `dist` on
`ℝ × ℝ` is never used; lengths are written out with the Pythagorean formula.)

## Mapping, source → Lean (one line each)
* "the Euclidean plane"                         → points are `ℝ × ℝ`, lengths via `len`.
* "circle k with centre O and radius r"         → `OnCircle O r X`, i.e. `(X.1-O.1)²+(X.2-O.2)² = r²`, with `0 < r`.
* "k₁ and k₂ are two (different) circles"       → `0 < r₁`, `0 < r₂`, `(O₁, r₁) ≠ (O₂, r₂)`.
* "k₁ and k₂ intersect in the points P and Q"   → `P ≠ Q` and `P, Q` lie on both circles
  (two different circles share at most two points, so these are all the common points).
* "Z₁ is a point on k₁ different from P and Q" → `OnCircle O₁ r₁ Z`, `Z ≠ P`, `Z ≠ Q`.
* "the line Z₁P"                                → `Collinear3 Z P X` (X lies on the line through Z and P; Z ≠ P).
* "Z₁P intersects k₂ in P₁"                     → `SecondInter O₂ r₂ Z P P₁`: P₁ is on k₂, on line ZP, and
  is the meeting point other than P; if the line meets k₂ only at P (tangent), then P₁ = P (issue notes).
* "Z₁Q intersects k₂ in Q₁"                     → `SecondInter O₂ r₂ Z Q Q₁`, same definition.
* "the length of the chord P₁Q₁"                → `len P₁ Q₁ = √((P₁.1-Q₁.1)²+(P₁.2-Q₁.2)²)`.
* "does not depend on the location of Z₁"       → for two admissible points `Z`, `Z'` with their
  `P₁, Q₁` and `P₁', Q₁'`, `len P₁ Q₁ = len P₁' Q₁'`.
-/

namespace TuriMath.ConstantChordTheorem.B

/-- `X` lies on the circle with centre `O` and radius `r`. -/
def OnCircle (O : ℝ × ℝ) (r : ℝ) (X : ℝ × ℝ) : Prop :=
  (X.1 - O.1) ^ 2 + (X.2 - O.2) ^ 2 = r ^ 2

/-- `X` lies on the line through `A` and `B` (for `A ≠ B`): the 2×2 determinant vanishes. -/
def Collinear3 (A B X : ℝ × ℝ) : Prop :=
  (B.1 - A.1) * (X.2 - A.2) - (B.2 - A.2) * (X.1 - A.1) = 0

/-- Euclidean length of the segment `XY`. -/
noncomputable def len (X Y : ℝ × ℝ) : ℝ :=
  Real.sqrt ((X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2)

/-- `X` is where the line `ZA` meets the circle `(O, r)` again, besides `A`;
if the line meets the circle only at `A` (tangent there), `X = A`. -/
def SecondInter (O : ℝ × ℝ) (r : ℝ) (Z A X : ℝ × ℝ) : Prop :=
  OnCircle O r X ∧ Collinear3 Z A X ∧
    (X ≠ A ∨ ∀ Y : ℝ × ℝ, OnCircle O r Y → Collinear3 Z A Y → Y = A)

/-- **Constant chord theorem** (Court 1925), elementary coordinate form. -/
def Statement : Prop :=
  ∀ (O₁ O₂ P Q : ℝ × ℝ) (r₁ r₂ : ℝ),
    0 < r₁ → 0 < r₂ → (O₁, r₁) ≠ (O₂, r₂) → P ≠ Q →
    OnCircle O₁ r₁ P → OnCircle O₁ r₁ Q → OnCircle O₂ r₂ P → OnCircle O₂ r₂ Q →
    ∀ (Z P₁ Q₁ Z' P₁' Q₁' : ℝ × ℝ),
      OnCircle O₁ r₁ Z → Z ≠ P → Z ≠ Q →
      SecondInter O₂ r₂ Z P P₁ → SecondInter O₂ r₂ Z Q Q₁ →
      OnCircle O₁ r₁ Z' → Z' ≠ P → Z' ≠ Q →
      SecondInter O₂ r₂ Z' P P₁' → SecondInter O₂ r₂ Z' Q Q₁' →
      len P₁ Q₁ = len P₁' Q₁'

/-! ## Sanity section

Concrete configuration: k₁ has centre (-3, 0), k₂ has centre (3, 0), both radius 5; they meet in
P = (0, 4) and Q = (0, -4).
* Z = (-8, 0): line ZP is (-8+2t, t); it meets k₂ at t = 4 (that is P) and t = 24/5, so
  P₁ = (8/5, 24/5); by the mirror symmetry Q₁ = (8/5, -24/5). Chord length 48/5.
* Z' = (2, 0): line Z'P is (2-s, 2s); it meets k₂ at s = 2 (P) and s = -12/5, so
  P₁' = (22/5, -24/5), Q₁' = (22/5, 24/5). Chord length 48/5 again — as the theorem says.
* Tangent case: the tangent to k₂ at P has direction (4, 3) and meets k₁ again at
  Z'' = (-192/25, -44/25). For that Z'' the only admissible P₁ is P itself.
-/

section Sanity

/-- All hypotheses hold at once (the two admissible positions Z, Z' above). -/
example :
    let O₁ : ℝ × ℝ := (-3, 0); let O₂ : ℝ × ℝ := (3, 0); let P : ℝ × ℝ := (0, 4)
    let Q : ℝ × ℝ := (0, -4); let r₁ : ℝ := 5; let r₂ : ℝ := 5
    let Z : ℝ × ℝ := (-8, 0); let P₁ : ℝ × ℝ := (8/5, 24/5); let Q₁ : ℝ × ℝ := (8/5, -24/5)
    let Z' : ℝ × ℝ := (2, 0); let P₁' : ℝ × ℝ := (22/5, -24/5); let Q₁' : ℝ × ℝ := (22/5, 24/5)
    0 < r₁ ∧ 0 < r₂ ∧ (O₁, r₁) ≠ (O₂, r₂) ∧ P ≠ Q ∧
    OnCircle O₁ r₁ P ∧ OnCircle O₁ r₁ Q ∧ OnCircle O₂ r₂ P ∧ OnCircle O₂ r₂ Q ∧
    OnCircle O₁ r₁ Z ∧ Z ≠ P ∧ Z ≠ Q ∧
    SecondInter O₂ r₂ Z P P₁ ∧ SecondInter O₂ r₂ Z Q Q₁ ∧
    OnCircle O₁ r₁ Z' ∧ Z' ≠ P ∧ Z' ≠ Q ∧
    SecondInter O₂ r₂ Z' P P₁' ∧ SecondInter O₂ r₂ Z' Q Q₁' := by
  simp only [OnCircle, SecondInter, Collinear3, ne_eq, Prod.mk.injEq]
  norm_num

/-- The conclusion holds in that example: both chords have length 48/5. -/
example : len ((8/5 : ℝ), (24/5 : ℝ)) (8/5, -24/5) = len ((22/5 : ℝ), (-24/5 : ℝ)) (22/5, 24/5) := by
  unfold len; norm_num

example : len ((8/5 : ℝ), (24/5 : ℝ)) (8/5, -24/5) = 48/5 := by
  unfold len
  rw [show ((8/5 : ℝ) - 8/5) ^ 2 + (24/5 - -24/5) ^ 2 = (48/5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- `SecondInter` is not loose: for Z = (-8, 0), P itself is *not* an admissible P₁,
because the line ZP meets k₂ again at (8/5, 24/5). -/
example : ¬ SecondInter ((3 : ℝ), (0 : ℝ)) 5 (-8, 0) (0, 4) (0, 4) := by
  rintro ⟨-, -, h | h⟩
  · exact h rfl
  · have := h (8/5, 24/5) (by norm_num [OnCircle]) (by norm_num [Collinear3])
    norm_num [Prod.ext_iff] at this

/-- Tangent case: for Z'' = (-192/25, -44/25) on k₁, line Z''P is tangent to k₂ at P,
and P₁ = P satisfies `SecondInter`. -/
example : OnCircle ((-3 : ℝ), (0 : ℝ)) 5 (-192/25, -44/25) ∧
    SecondInter ((3 : ℝ), (0 : ℝ)) 5 (-192/25, -44/25) (0, 4) (0, 4) := by
  refine ⟨by norm_num [OnCircle], by norm_num [OnCircle], by norm_num [Collinear3], Or.inr ?_⟩
  rintro ⟨y₁, y₂⟩ hc hl
  simp only [OnCircle, Collinear3] at hc hl
  have h2 : y₂ = 4 + 3 * y₁ / 4 := by linarith
  subst h2
  have h1 : y₁ ^ 2 = 0 := by nlinarith
  have : y₁ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
  subst this
  norm_num

end Sanity

end TuriMath.ConstantChordTheorem.B
