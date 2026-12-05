import Mathlib

/-!
# Constant chord theorem — statement A (Noether)

Source (TuriMath/constant-chord-theorem#1, Court 1925):
> The circles k₁ and k₂ intersect in the points P and Q. Z₁ is an arbitrary point on k₁ being
> different from P and Q. The lines Z₁P and Z₁Q intersect the circle k₂ in P₁ and Q₁. The constant
> chord theorem then states that the length of the chord P₁Q₁ in k₂ does not depend on the
> location of Z₁ on k₁, in other words the length is constant.
-/

namespace TuriMath.ConstantChordTheorem.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `P₁` for the point `Z`: the point other than `P` where the line `ZP` meets `k₂`
(`Sphere.secondInter`, direction `Z -ᵥ P`); it is `P` itself exactly when the line is tangent
to `k₂` at `P` (`Sphere.secondInter_eq_self_iff`). -/
noncomputable def P₁ (k₂ : Sphere Plane) (P Z : Plane) : Plane :=
  k₂.secondInter P (Z -ᵥ P)

/-- The constant chord theorem.

Mapping from the source quote:
* "the circles k₁ and k₂" — `k₁ k₂ : Sphere Plane` in the plane `EuclideanSpace ℝ (Fin 2)`,
  distinct: `k₁ ≠ k₂`. (Positive radii and "exactly the two points P, Q" follow: each circle
  contains two distinct points, and two distinct circles meet in at most two points.)
* "intersect in the points P and Q" — `P ≠ Q`, `P ∈ k₁`, `Q ∈ k₁`, `P ∈ k₂`, `Q ∈ k₂`.
* "Z₁ is an arbitrary point on k₁ being different from P and Q" — `Z ∈ k₁`, `Z ≠ P`, `Z ≠ Q`;
  two such points `Z` and `Z'` are quantified to express independence.
* "the lines Z₁P and Z₁Q intersect the circle k₂ in P₁ and Q₁" — `P₁ k₂ P Z` and `P₁ k₂ Q Z`,
  i.e. `k₂.secondInter P (Z -ᵥ P)` and `k₂.secondInter Q (Z -ᵥ Q)` (the second intersection;
  the touching point itself if the line is tangent).
* "the length of the chord P₁Q₁ does not depend on the location of Z₁" — for any two admissible
  `Z`, `Z'`, `dist (P₁ k₂ P Z) (P₁ k₂ Q Z) = dist (P₁ k₂ P Z') (P₁ k₂ Q Z')`.
-/
def Statement : Prop :=
  ∀ (k₁ k₂ : Sphere Plane) (P Q : Plane),
    k₁ ≠ k₂ → P ≠ Q → P ∈ k₁ → Q ∈ k₁ → P ∈ k₂ → Q ∈ k₂ →
    ∀ Z Z' : Plane, Z ∈ k₁ → Z ≠ P → Z ≠ Q → Z' ∈ k₁ → Z' ≠ P → Z' ≠ Q →
      dist (P₁ k₂ P Z) (P₁ k₂ Q Z) = dist (P₁ k₂ P Z') (P₁ k₂ Q Z')

/-! ## Sanity section -/

/-- `P₁ k₂ P Z` lies on `k₂`. -/
example (k₂ : Sphere Plane) (P Z : Plane) (hP : P ∈ k₂) : P₁ k₂ P Z ∈ k₂ :=
  (Sphere.secondInter_mem _).2 hP

/-- `P₁ k₂ P Z` lies on the line `ZP`. -/
example (k₂ : Sphere Plane) (P Z : Plane) : P₁ k₂ P Z ∈ line[ℝ, Z, P] := by
  unfold P₁ Sphere.secondInter
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (right_mem_affineSpan_pair ℝ Z P)
  rw [direction_affineSpan]
  exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan_pair ℝ Z P)

/-- All hypotheses hold at once: `k₁` is the unit circle about the origin, `k₂` the circle of
radius `√2` about `(0,1)`, `P = (1,0)`, `Q = (-1,0)`, and `Z = Z' = (0,-1)`. -/
example : ∃ (k₁ k₂ : Sphere Plane) (P Q Z Z' : Plane),
    k₁ ≠ k₂ ∧ P ≠ Q ∧ P ∈ k₁ ∧ Q ∈ k₁ ∧ P ∈ k₂ ∧ Q ∈ k₂ ∧
    Z ∈ k₁ ∧ Z ≠ P ∧ Z ≠ Q ∧ Z' ∈ k₁ ∧ Z' ≠ P ∧ Z' ≠ Q := by
  refine ⟨⟨!₂[0, 0], 1⟩, ⟨!₂[0, 1], √2⟩, !₂[1, 0], !₂[-1, 0], !₂[0, -1], !₂[0, -1],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Sphere.ext_iff, EuclideanSpace.dist_eq, Fin.sum_univ_two, mem_sphere,
      funext_iff, Fin.forall_fin_two] <;> norm_num

end TuriMath.ConstantChordTheorem.A
