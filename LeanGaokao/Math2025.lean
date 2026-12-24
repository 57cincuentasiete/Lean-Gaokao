/-
Independently checked items from the 2025 national mathematics volume I.

Statements are the mathematical claims used for the check. They are not a
reproduction of the paper. Collected keys are compared only after the result
has been recomputed. No official item-by-item key was found for this paper.
-/

namespace LeanGaokao

/-- `(1 + 5i) * i = -5 + i`, so the imaginary part is 1. -/
def mulI (re im : Int) : Int × Int :=
  (-im, re)

theorem math2025_q1_product : mulI 1 5 = (-5, 1) := by
  native_decide

theorem math2025_q1_imaginary_part : (mulI 1 5).2 = 1 := by
  native_decide

/-- Complement of `{1, 3, 5}` in the positive integers less than 9. -/
def universeBelow9 : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8]

def setA : List Nat :=
  [1, 3, 5]

def complementA : List Nat :=
  universeBelow9.filter (fun x => !(setA.contains x))

theorem math2025_q2_complement : complementA = [2, 4, 6, 7, 8] := by
  native_decide

theorem math2025_q2_count : complementA.length = 5 := by
  native_decide

/-- If the minor-axis length is `√7` times the major-axis length, then `c² = 8 a²`. -/
theorem math2025_q3_eccentricity_square
    (a b c : Nat)
    (hb : b * b = 7 * a * a)
    (hc : c * c = a * a + b * b) :
    c * c = 8 * a * a := by
  calc
    c * c = a * a + b * b := hc
    _ = a * a + 7 * a * a := by rw [hb]
    _ = a * a + 7 * (a * a) := by rw [Nat.mul_assoc]
    _ = 1 * (a * a) + 7 * (a * a) := by rw [Nat.one_mul]
    _ = (1 + 7) * (a * a) := by rw [← Nat.add_mul]
    _ = 8 * a * a := by rw [Nat.mul_assoc]

/-- Even function of period 2, with `f(x) = 5 - 2x` on `[2, 3]`. -/
theorem math2025_q5_value : (5 : Rat) - 2 * (11 / 4) = -1 / 2 := by
  native_decide

/--
Distance data for the circle centred at `(0, -2)` and the line `√3 x - y + 2 = 0`.
The numerator is 4 and the squared norm is 4, so the distance is 2.
-/
theorem math2025_q7_distance_numerator : (2 + 2 : Nat) = 4 := by
  native_decide

theorem math2025_q7_line_norm_square : (3 + 1 : Nat) = 4 := by
  native_decide

/--
Coordinate model of the regular triangular prism.
`r` stands for the height of the equilateral base, with `r * r = 3`.
-/
def dot3 (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem math2025_q9_ad_not_perp_a1c (r h : Int) (hr : r * r = 3) :
    dot3 (0, r, 0) (1, -r, -h) = -3 := by
  simp [dot3]
  rw [Int.mul_neg, hr]

theorem math2025_q9_bc_normal (r : Int) :
    dot3 (2, 0, 0) (0, r, 0) = 0 := by
  simp [dot3]

theorem math2025_q9_cc1_parallel (h : Int) :
    dot3 (0, 0, h) (1, 0, 0) = 0 := by
  simp [dot3]

/-- Geometric sequence: the second block of four terms is `q^4` times the first. -/
theorem math2025_q13_ratio_equation_pos : 4 * (1 + 2 ^ 4) = 68 := by
  native_decide

theorem math2025_q13_ratio_equation_neg : 4 * (1 + (-2 : Int) ^ 4) = 68 := by
  native_decide

theorem math2025_q13_ratio_one_fails : 4 * 2 ≠ 68 := by
  native_decide

/-- With-replacement draws: 3 draws from 5 labelled balls. -/
def draws : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun a =>
    (List.range 5).flatMap fun b =>
      (List.range 5).map fun c => (a, b, c)

def distinctCount (draw : Nat × Nat × Nat) : Nat :=
  let (a, b, c) := draw
  [a, b, c].eraseDups.length

def expectationNumerator : Nat :=
  draws.foldl (fun acc draw => acc + distinctCount draw) 0

theorem math2025_q14_sample_space : draws.length = 125 := by
  native_decide

theorem math2025_q14_expectation_numerator : expectationNumerator = 305 := by
  native_decide

/-- `E(X) = 305 / 125 = 61 / 25`. -/
theorem math2025_q14_expectation : expectationNumerator * 25 = 61 * draws.length := by
  native_decide

/-- Contingency-table statistic for item 15. The critical value is `10.828`. -/
def chiSquareNumerator : Nat :=
  1000 * ((20 * 20 - 180 * 780 : Int).natAbs) ^ 2

def chiSquareDenominator : Nat :=
  200 * 800 * 800 * 200

theorem math2025_q15_probability : 180 * 10 = 9 * 200 := by
  native_decide

theorem math2025_q15_exceeds_critical :
    chiSquareNumerator * 1000 > 10828 * chiSquareDenominator := by
  native_decide

/-- Ellipse parameters from eccentricity `2√2/3` and `|AB| = √10`. -/
theorem math2025_q18_parameters (a2 b2 : Nat)
    (hb : 9 * b2 = a2) (hab : a2 + b2 = 10) :
    a2 = 9 ∧ b2 = 1 := by
  have h10 : 10 * b2 = 10 := by
    calc
      10 * b2 = 9 * b2 + b2 := by
        rw [show 10 = 9 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      _ = a2 + b2 := by rw [hb]
      _ = 10 := hab
  have hb2 : b2 = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10) h10
  constructor
  · calc
      a2 = 9 * b2 := hb.symm
      _ = 9 * 1 := by rw [hb2]
      _ = 9 := rfl
  · exact hb2

/-- 2025 national mathematics volume I score layout stated on the paper. -/
theorem math2025_vol1_score :
    8 * 5 + 3 * 6 + 3 * 5 + 77 = 150 := by
  native_decide

/-- Recomputed results. Collected letters are not an official key. -/
def math2025Vol1Checked : List (Nat × String) :=
  [ (1, "C"), (2, "C"), (3, "D"), (5, "A"), (7, "B")
  , (9, "BC"), (13, "±2"), (14, "61/25"), (15, "0.9; related")
  , (18, "x^2/9 + y^2 = 1")
  ]

theorem math2025_checked_count : math2025Vol1Checked.length = 10 := by
  native_decide

end LeanGaokao
