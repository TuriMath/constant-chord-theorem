import Theorems.ConstantChordTheorem.A
import Theorems.ConstantChordTheorem.B

/-!
# Constant chord theorem — A ↔ B (Euler)

We match the two statements: A speaks of `Sphere`s and `Sphere.secondInter` in
`EuclideanSpace ℝ (Fin 2)`, B of centre/radius and the relation `SecondInter` in `ℝ × ℝ`.
The bridge is the coordinate map `e p = (p 0, p 1)`, and a lemma showing that B's relation
`SecondInter` holds exactly for the point computed by Mathlib's `secondInter`.
Neither statement is proved on its own; each direction uses the other as hypothesis.
-/

namespace TuriMath.ConstantChordTheorem

open EuclideanGeometry

/-- Coordinates of a point of the plane. -/
def e (p : A.Plane) : ℝ × ℝ := (p 0, p 1)

/-- Back from coordinates. -/
def f (x : ℝ × ℝ) : A.Plane := !₂[x.1, x.2]

lemma e_f (x : ℝ × ℝ) : e (f x) = x := by simp [e, f]
lemma f_e (p : A.Plane) : f (e p) = p := by
  ext i; fin_cases i <;> simp [e, f]

lemma e_inj {p q : A.Plane} (h : e p = e q) : p = q := by
  rw [← f_e p, h, f_e]

/-- The coordinates of Mathlib's `secondInter`. -/
lemma e_secondInter (s : Sphere A.Plane) (p v : A.Plane) :
    e (s.secondInter p v) =
      (p 0 + (-2 * (v 0 * (p 0 - s.center 0) + v 1 * (p 1 - s.center 1)) / (v 0 ^ 2 + v 1 ^ 2)) * v 0,
       p 1 + (-2 * (v 0 * (p 0 - s.center 0) + v 1 * (p 1 - s.center 1)) / (v 0 ^ 2 + v 1 ^ 2)) * v 1) := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]
  simp only [Sphere.secondInter, e]
  simp [PiLp.inner_apply, Fin.sum_univ_two, vadd_eq_add, vsub_eq_sub, hn]
  constructor <;> ring

/-- Line ∩ circle, in coordinates: the points are `P` and the formula point. -/
lemma line_circle (o1 o2 r p1 p2 z1 z2 y1 y2 : ℝ)
    (hP : (p1 - o1) ^ 2 + (p2 - o2) ^ 2 = r ^ 2) (hne : ¬ (z1 = p1 ∧ z2 = p2)) :
    (B.OnCircle (o1, o2) r (y1, y2) ∧ B.Collinear3 (z1, z2) (p1, p2) (y1, y2)) ↔
      ((y1, y2) = (p1, p2) ∨
       (y1, y2) = (p1 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z1 - p1),
          p2 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z2 - p2))) := by
  have hD : (z1 - p1) ^ 2 + (z2 - p2) ^ 2 ≠ 0 := by
    intro h
    apply hne
    constructor <;> nlinarith [sq_nonneg (z1 - p1), sq_nonneg (z2 - p2)]
  set a := z1 - p1 with ha
  set b := z2 - p2 with hb
  set D := a ^ 2 + b ^ 2 with hDdef
  set t := -2 * (a * (p1 - o1) + b * (p2 - o2)) / D with ht
  have htD : t * D = -2 * (a * (p1 - o1) + b * (p2 - o2)) := by
    rw [ht]; field_simp
  simp only [B.OnCircle, B.Collinear3, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hl⟩
    set s := (a * (y1 - p1) + b * (y2 - p2)) / D with hs
    have hsD : s * D = a * (y1 - p1) + b * (y2 - p2) := by rw [hs]; field_simp
    have hu : y1 - p1 = s * a := by
      apply mul_right_cancel₀ hD
      have : (y1 - p1) * D = a * (a * (y1 - p1) + b * (y2 - p2)) + b * (b * (y1 - p1) - a * (y2 - p2)) := by
        rw [hDdef]; ring
      rw [this, ← hsD]
      have hl' : b * (y1 - p1) - a * (y2 - p2) = 0 := by
        rw [ha, hb]; linarith
      rw [hl']; ring
    have hw : y2 - p2 = s * b := by
      apply mul_right_cancel₀ hD
      have : (y2 - p2) * D = b * (a * (y1 - p1) + b * (y2 - p2)) - a * (b * (y1 - p1) - a * (y2 - p2)) := by
        rw [hDdef]; ring
      rw [this, ← hsD]
      have hl' : b * (y1 - p1) - a * (y2 - p2) = 0 := by
        rw [ha, hb]; linarith
      rw [hl']; ring
    have hy1 : y1 = p1 + s * a := by linarith
    have hy2 : y2 = p2 + s * b := by linarith
    have hq : s * (s * D - t * D) = 0 := by
      rw [htD]
      rw [hy1, hy2] at hc
      rw [hDdef]
      nlinarith [hc, hP]
    rcases mul_eq_zero.mp hq with h0 | h1
    · left; rw [h0] at hy1 hy2; constructor <;> linarith
    · right
      have : s = t := by
        have : (s - t) * D = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hD
      rw [this] at hy1 hy2
      exact ⟨hy1, hy2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · subst h1; subst h2
      exact ⟨hP, by ring⟩
    · rw [h1, h2]
      constructor
      · have : (p1 + t * a - o1) ^ 2 + (p2 + t * b - o2) ^ 2 =
            (p1 - o1) ^ 2 + (p2 - o2) ^ 2 + t * (t * D + 2 * (a * (p1 - o1) + b * (p2 - o2))) := by
          rw [hDdef]; ring
        rw [this, htD, hP]; ring
      · rw [ha, hb]; ring

/-- B's `SecondInter` is exactly "equal to the formula point". -/
lemma secondInter_iff (o1 o2 r p1 p2 z1 z2 x1 x2 : ℝ)
    (hP : (p1 - o1) ^ 2 + (p2 - o2) ^ 2 = r ^ 2) (hne : ¬ (z1 = p1 ∧ z2 = p2)) :
    B.SecondInter (o1, o2) r (z1, z2) (p1, p2) (x1, x2) ↔
      (x1, x2) = (p1 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z1 - p1),
          p2 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z2 - p2)) := by
  have key := line_circle o1 o2 r p1 p2 z1 z2
  set X0 : ℝ × ℝ := (p1 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z1 - p1),
          p2 + (-2 * ((z1 - p1) * (p1 - o1) + (z2 - p2) * (p2 - o2)) /
            ((z1 - p1) ^ 2 + (z2 - p2) ^ 2)) * (z2 - p2)) with hX0
  have key' : ∀ y : ℝ × ℝ, (B.OnCircle (o1, o2) r y ∧ B.Collinear3 (z1, z2) (p1, p2) y) ↔
      (y = (p1, p2) ∨ y = X0) := fun y => key y.1 y.2 hP hne
  unfold B.SecondInter
  constructor
  · rintro ⟨hc, hl, h⟩
    rcases (key' _).1 ⟨hc, hl⟩ with h1 | h1
    · rcases h with h | h
      · exact absurd h1 h
      · have := h X0 (((key' X0).2 (Or.inr rfl)).1) (((key' X0).2 (Or.inr rfl)).2)
        rw [h1, ← this]
    · exact h1
  · intro h
    have hh := (key' (x1, x2)).2 (Or.inr h)
    refine ⟨hh.1, hh.2, ?_⟩
    by_cases hx : (x1, x2) = (p1, p2)
    · right
      intro Y hY1 hY2
      rcases (key' Y).1 ⟨hY1, hY2⟩ with h1 | h1
      · exact h1
      · rw [h1, ← h, hx]
    · left; exact hx


lemma mem_iff (s : Sphere A.Plane) (p : A.Plane) (hr : 0 ≤ s.radius) :
    p ∈ s ↔ B.OnCircle (e s.center) s.radius (e p) := by
  rw [mem_sphere, EuclideanSpace.dist_eq]
  simp only [B.OnCircle, e, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  constructor
  · intro h; rw [← h, Real.sq_sqrt (by positivity)]
  · intro h; rw [h, Real.sqrt_sq hr]

lemma len_eq (X Y : A.Plane) : B.len (e X) (e Y) = dist X Y := by
  rw [EuclideanSpace.dist_eq]
  simp only [B.len, e, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma ne_iff {X Y : A.Plane} : X ≠ Y ↔ e X ≠ e Y :=
  ⟨fun h h' => h (e_inj h'), fun h h' => h (by rw [h'])⟩

lemma secondInter_iff' (k : Sphere A.Plane) (hr : 0 ≤ k.radius) (P Z : A.Plane) (hP : P ∈ k)
    (hZ : Z ≠ P) (X : A.Plane) :
    B.SecondInter (e k.center) k.radius (e Z) (e P) (e X) ↔ X = A.P₁ k P Z := by
  have hP' := (mem_iff k P hr).1 hP
  have hne : ¬ (Z 0 = P 0 ∧ Z 1 = P 1) := by
    rintro ⟨h0, h1⟩
    apply hZ
    ext i; fin_cases i <;> simp [h0, h1]
  have := secondInter_iff (k.center 0) (k.center 1) k.radius (P 0) (P 1) (Z 0) (Z 1) (X 0) (X 1)
    hP' hne
  have h2 := e_secondInter k P (Z -ᵥ P)
  simp only [vsub_eq_sub, PiLp.sub_apply] at h2
  have h3 : B.SecondInter (e k.center) k.radius (e Z) (e P) (e X) ↔ e X = e (A.P₁ k P Z) := by
    unfold A.P₁
    rw [vsub_eq_sub, h2]
    exact this
  rw [h3]
  exact ⟨e_inj, fun h => by rw [h]⟩

lemma radius_pos {k : Sphere A.Plane} {P Q : A.Plane} (hPQ : P ≠ Q) (hP : P ∈ k) (hQ : Q ∈ k) :
    0 < k.radius := by
  rw [mem_sphere] at hP hQ
  have h0 : 0 ≤ k.radius := hP ▸ dist_nonneg
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hPQ
    rw [← h] at hP hQ
    rw [dist_eq_zero] at hP hQ
    rw [hP, hQ]

lemma exists_e (x : ℝ × ℝ) : ∃ p, e p = x := ⟨f x, e_f x⟩

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA O₁ O₂ P Q r₁ r₂ hr₁ hr₂ hk hPQ hP1 hQ1 hP2 hQ2 Z P₁ Q₁ Z' P₁' Q₁'
      hZ hZP hZQ hs1 hs2 hZ' hZP' hZQ' hs1' hs2'
    obtain ⟨o₁, rfl⟩ := exists_e O₁
    obtain ⟨o₂, rfl⟩ := exists_e O₂
    obtain ⟨p, rfl⟩ := exists_e P
    obtain ⟨q, rfl⟩ := exists_e Q
    obtain ⟨z, rfl⟩ := exists_e Z
    obtain ⟨p₁, rfl⟩ := exists_e P₁
    obtain ⟨q₁, rfl⟩ := exists_e Q₁
    obtain ⟨z', rfl⟩ := exists_e Z'
    obtain ⟨p₁', rfl⟩ := exists_e P₁'
    obtain ⟨q₁', rfl⟩ := exists_e Q₁'
    let k₁ : Sphere A.Plane := ⟨o₁, r₁⟩
    let k₂ : Sphere A.Plane := ⟨o₂, r₂⟩
    have m1 : ∀ x, B.OnCircle (e o₁) r₁ (e x) → x ∈ k₁ := fun x h => (mem_iff k₁ x hr₁.le).2 h
    have m2 : ∀ x, B.OnCircle (e o₂) r₂ (e x) → x ∈ k₂ := fun x h => (mem_iff k₂ x hr₂.le).2 h
    have hk' : k₁ ≠ k₂ := by
      intro h
      exact hk (congrArg (fun k : Sphere A.Plane => (e k.center, k.radius)) h)
    have hp2 := m2 p hP2
    have hq2 := m2 q hQ2
    have e1 := (secondInter_iff' k₂ hr₂.le p z hp2 (ne_iff.2 hZP) p₁).1 hs1
    have e2 := (secondInter_iff' k₂ hr₂.le q z hq2 (ne_iff.2 hZQ) q₁).1 hs2
    have e3 := (secondInter_iff' k₂ hr₂.le p z' hp2 (ne_iff.2 hZP') p₁').1 hs1'
    have e4 := (secondInter_iff' k₂ hr₂.le q z' hq2 (ne_iff.2 hZQ') q₁').1 hs2'
    have := hA k₁ k₂ p q hk' (ne_iff.2 hPQ) (m1 p hP1) (m1 q hQ1) hp2 hq2 z z' (m1 z hZ)
      (ne_iff.2 hZP) (ne_iff.2 hZQ) (m1 z' hZ') (ne_iff.2 hZP') (ne_iff.2 hZQ')
    rw [len_eq, len_eq, e1, e2, e3, e4]
    exact this
  · intro hB k₁ k₂ P Q hk hPQ hP1 hQ1 hP2 hQ2 Z Z' hZ hZP hZQ hZ' hZP' hZQ'
    have r1 := radius_pos hPQ hP1 hQ1
    have r2 := radius_pos hPQ hP2 hQ2
    have hk' : (e k₁.center, k₁.radius) ≠ (e k₂.center, k₂.radius) := by
      intro h
      apply hk
      have h1 : e k₁.center = e k₂.center := congrArg Prod.fst h
      have h2 : k₁.radius = k₂.radius := congrArg Prod.snd h
      exact Sphere.ext (e_inj h1) h2
    have := hB (e k₁.center) (e k₂.center) (e P) (e Q) k₁.radius k₂.radius r1 r2 hk'
      (ne_iff.1 hPQ) ((mem_iff k₁ P r1.le).1 hP1) ((mem_iff k₁ Q r1.le).1 hQ1)
      ((mem_iff k₂ P r2.le).1 hP2) ((mem_iff k₂ Q r2.le).1 hQ2)
      (e Z) (e (A.P₁ k₂ P Z)) (e (A.P₁ k₂ Q Z)) (e Z') (e (A.P₁ k₂ P Z')) (e (A.P₁ k₂ Q Z'))
      ((mem_iff k₁ Z r1.le).1 hZ) (ne_iff.1 hZP) (ne_iff.1 hZQ)
      ((secondInter_iff' k₂ r2.le P Z hP2 hZP _).2 rfl)
      ((secondInter_iff' k₂ r2.le Q Z hQ2 hZQ _).2 rfl)
      ((mem_iff k₁ Z' r1.le).1 hZ') (ne_iff.1 hZP') (ne_iff.1 hZQ')
      ((secondInter_iff' k₂ r2.le P Z' hP2 hZP' _).2 rfl)
      ((secondInter_iff' k₂ r2.le Q Z' hQ2 hZQ' _).2 rfl)
    rwa [len_eq, len_eq] at this

end TuriMath.ConstantChordTheorem
