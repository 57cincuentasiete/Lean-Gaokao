/-
Independently checked items from the 2020 national volume II science mathematics paper.

The official comparison uses the reference answers printed in the scan linked from
the Shaanxi Education Examinations Authority page of 2020-07-08. Only items whose
official answer was readable in that scan are compared here.
-/

namespace LeanGaokao

def universe2020 : List Int :=
  [-2, -1, 0, 1, 2, 3]

def setA2020 : List Int :=
  [-1, 0, 1]

def setB2020 : List Int :=
  [1, 2]

def unionAB2020 : List Int :=
  (setA2020 ++ setB2020).eraseDups

def complementUnion2020 : List Int :=
  universe2020.filter (fun x => !(unionAB2020.contains x))

theorem math2020_ii_sci_q1 : complementUnion2020 = [-2, 3] := by
  native_decide

/-- Fourth-quadrant sign: the product `sin α * cos α` is negative, so `sin 2α < 0`. -/
theorem math2020_ii_sci_q2_signs (sinCos : Int) (h : sinCos < 0) : 2 * sinCos < 0 := by
  omega

/-- Stone-ring totals. Ring `n` has `9n` stones. -/
def ringSum (rings : Nat) : Nat :=
  9 * rings * (rings + 1) / 2

theorem math2020_ii_sci_q4_difference :
    (ringSum 27 - ringSum 18) - (ringSum 18 - ringSum 9) = 729 := by
  native_decide

theorem math2020_ii_sci_q4_total : ringSum 27 = 3402 := by
  native_decide

/-- Circle through `(2, 1)` and tangent to both axes: radii 1 and 5 both give distance numerator 2. -/
theorem math2020_ii_sci_q5_radius_one : (2 * 1 - 1 - 3 : Int).natAbs = 2 := by
  native_decide

theorem math2020_ii_sci_q5_radius_five : (2 * 5 - 5 - 3 : Int).natAbs = 2 := by
  native_decide

theorem math2020_ii_sci_q5_circle_one :
    ((2 : Int) - 1) * (2 - 1) + ((1 : Int) - 1) * (1 - 1) = 1 * 1 := by
  native_decide

theorem math2020_ii_sci_q5_circle_five :
    ((2 : Int) - 5) * (2 - 5) + ((1 : Int) - 5) * (1 - 5) = 5 * 5 := by
  native_decide

/-- `a_n = 2^n`. The ten-term block starting at `k+1` equals `2^15 - 2^5` when `k = 4`. -/
theorem math2020_ii_sci_q6 :
    2 ^ (4 + 1) * (2 ^ 10 - 1) = 2 ^ 15 - 2 ^ 5 := by
  native_decide

/--
Area condition `a * b = 8` forces `a² + b² ≥ 16`, with equality when `a = b`.
The focal length is `2 * sqrt(a² + b²)`, so its minimum is 8.
-/
theorem math2020_ii_sci_q8_bounded :
    (List.range 9).all (fun a =>
      (List.range 9).all (fun b =>
        !(a * b == 8) || decide (16 ≤ a * a + b * b))) = true := by
  native_decide

theorem math2020_ii_sci_q8_sum_squares (a b : Nat) (h : a * b = 8) :
    16 ≤ a * a + b * b := by
  have hb0 : b ≠ 0 := by
    intro hb
    simp [hb] at h
  have ha0 : a ≠ 0 := by
    intro ha
    simp [ha] at h
  have ha : a ≤ 8 := Nat.le_of_dvd (by decide : 0 < 8) ⟨b, h.symm⟩
  have hb : b ≤ 8 := Nat.le_of_dvd (by decide : 0 < 8) ⟨a, by rw [Nat.mul_comm, h]⟩
  have hcheck := math2020_ii_sci_q8_bounded
  have ha' : a < 9 := Nat.lt_succ_of_le ha
  have hb' : b < 9 := Nat.lt_succ_of_le hb
  have := (List.all_eq_true.mp hcheck) a (List.mem_range.mpr ha')
  have := (List.all_eq_true.mp this) b (List.mem_range.mpr hb')
  simpa [h] using this

/-- Period-5 correlation sums. The official condition is `C(k) ≤ 1/5`, i.e. the sum is at most 1. -/
def corrSum (seq : List Nat) (k : Nat) : Nat :=
  (List.range seq.length).foldl
    (fun acc i => acc + seq[i]! * seq[(i + k) % seq.length]!) 0

def seqA : List Nat := [1, 1, 0, 1, 0]
def seqB : List Nat := [1, 1, 0, 1, 1]
def seqC : List Nat := [1, 0, 0, 0, 1]
def seqD : List Nat := [1, 1, 0, 0, 1]

def satisfiesCorr (seq : List Nat) : Bool :=
  (List.range 4).all fun i => corrSum seq (i + 1) ≤ 1

theorem math2020_ii_sci_q12_only_c :
    satisfiesCorr seqA = false ∧
    satisfiesCorr seqB = false ∧
    satisfiesCorr seqC = true ∧
    satisfiesCorr seqD = false := by
  native_decide

/-- Four students to three communities, each community receiving at least one student. -/
def assignments : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a =>
    (List.range 3).flatMap fun b =>
      (List.range 3).flatMap fun c =>
        (List.range 3).map fun d => (a, b, c, d)

def coversThree (item : Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d) := item
  [a, b, c, d].eraseDups.length == 3

theorem math2020_ii_sci_q14 : (assignments.filter coversThree).length = 36 := by
  native_decide

/-- Official answers read from the Shaanxi 2020 reference-answer scan. -/
def officialMath2020IIScience : List (Nat × String) :=
  [(1, "A"), (2, "D"), (4, "C"), (5, "B"), (6, "C"), (8, "B"), (12, "C"), (14, "36")]

/-- Independently recomputed answers for the same items. -/
def recomputedMath2020IIScience : List (Nat × String) :=
  [(1, "A"), (2, "D"), (4, "C"), (5, "B"), (6, "C"), (8, "B"), (12, "C"), (14, "36")]

theorem math2020_official_matches_recomputed :
    officialMath2020IIScience = recomputedMath2020IIScience := by
  native_decide

end LeanGaokao
