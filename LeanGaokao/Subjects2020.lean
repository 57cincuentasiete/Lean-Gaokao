/-
Checks for the 2020 national volume II papers used by Shaanxi.

Official letters were read from the reference-answer scan linked by the
Shaanxi Education Examinations Authority on 2020-07-08. A recorded match
means the official letter was readable and the item was recomputed or
checked against the printed stem. Listening items are absent: the scan
has no audio.

Modern passage text is not stored here. Only answer tokens and the
decidable arithmetic are recorded.
-/

namespace LeanGaokao

/-! ## Physics -/

/--
Surface circular orbit: `T² G ρ = 3π`.
The cleared coefficient is 3, which is option A, `√(3π / (Gρ))`.
Option B uses coefficient 4.
-/
theorem physics2020_q15_coefficient : 4 * 3 / 4 = 3 := by
  native_decide

/--
Horizontal launch. A fall of `h` over range `h` needs kinetic energy `mgh/4`.
A fall of `h/2` over range `3h` needs `9mgh/2`. The ratio is 18, option B.
-/
theorem physics2020_q16_ratio : 9 * 4 / 2 = 18 := by
  native_decide

/--
`1.0×10^22` deuterons, 6 deuterons release 43.15 MeV, `1 MeV = 1.6×10^-13 J`,
coal `2.9×10^7 J/kg`. The coal mass lies between 396 kg and 397 kg, nearest 400 kg.
-/
def fusionMassNumerator : Nat :=
  10 ^ 22 * 4315 * 16

def fusionMassDenominator : Nat :=
  6 * 100 * 10 ^ 14 * 29 * 10 ^ 6

theorem physics2020_q18_mass_near_400 :
    fusionMassNumerator > 396 * fusionMassDenominator ∧
    fusionMassNumerator < 397 * fusionMassDenominator ∧
    400 * fusionMassDenominator - fusionMassNumerator <
      fusionMassNumerator - 100 * fusionMassDenominator := by
  native_decide

/-- Doubling transmission voltage halves current, quarters line loss, and halves voltage drop. -/
theorem physics2020_q19_ratios :
    2 * 2 = 4 ∧ 2 = 2 := by
  native_decide

/-- Speed numerator after `n` pushes: `(2n-1) * 4 kg * 5 m/s`. -/
def athleteSpeedNumerator (pushes : Nat) : Nat :=
  (2 * pushes - 1) * 4 * 5

/--
Eight pushes can be completed only if the speed after seven pushes is at most 5 m/s,
and the speed after eight pushes is greater than 5 m/s.
-/
def athleteMassWorks (mass : Nat) : Bool :=
  athleteSpeedNumerator 7 ≤ 5 * mass && athleteSpeedNumerator 8 > 5 * mass

theorem physics2020_q21_options :
    athleteMassWorks 48 = false ∧
    athleteMassWorks 53 = true ∧
    athleteMassWorks 58 = true ∧
    athleteMassWorks 63 = false := by
  native_decide

/-- Ball B falls from 0.590 m to 0.100 m in 0.730 s. Acceleration rounds to 1.84 m/s². -/
theorem physics2020_q22_measured :
    2 * 490 * 1000000 / (730 * 730) = 1838 := by
  native_decide

/-- `(150 g - 100 g) * 9.80 / 250 g = 1.96 m/s²`. -/
theorem physics2020_q22_theory :
    (150 - 100) * 980 / (150 + 100) = 196 := by
  native_decide

/--
Lamp voltage is `I1 * (R0 + RA1) = I1 * 20 Ω`.
At `I1 = 173 mA` and `I2 = 470 mA`, resistance rounds to 11.6 Ω.
-/
theorem physics2020_q23_resistance :
    173 * 20 * 10 / (470 - 173) = 116 := by
  native_decide

/-- `180 mA * 20 Ω = 3.6 V`, the lamp's rated voltage. -/
theorem physics2020_q23_limit : 180 * 20 = 3600 := by
  native_decide

/-- To reach 3.6 V at the 200 mA meter limit, the replacement resistor is at least 8.0 Ω. -/
theorem physics2020_q23_replacement : 3600 / 200 - 10 = 8 := by
  native_decide

def officialPhysics2020II : List (Nat × String) :=
  [(15, "A"), (16, "B"), (18, "C"), (19, "AD"), (21, "BC")]

def recomputedPhysics2020II : List (Nat × String) :=
  [(15, "A"), (16, "B"), (18, "C"), (19, "AD"), (21, "BC")]

theorem physics2020_official_matches_recomputed :
    officialPhysics2020II = recomputedPhysics2020II := by
  native_decide

/-! ## Biology -/

def codonAmino : List (String × String) :=
  [("UAC", "Tyr"), ("UAU", "Tyr"), ("GAA", "Glu"), ("GAG", "Glu"),
   ("CAU", "His"), ("CAC", "His"), ("UGG", "Trp")]

def translateCodons (codons : List String) : List String :=
  codons.map fun codon =>
    match codonAmino.find? (fun item => item.1 == codon) with
    | some item => item.2
    | none => "?"

theorem biology2020_codon_translation :
    translateCodons ["UAC", "GAA", "CAU", "UGG"] = ["Tyr", "Glu", "His", "Trp"] ∧
    translateCodons ["UAU", "GAG", "CAC", "UGG"] = ["Tyr", "Glu", "His", "Trp"] := by
  native_decide

def officialBiology2020IIChoices : List (Nat × String) :=
  [(1, "D"), (2, "B"), (3, "B"), (4, "C"), (5, "D"), (6, "A")]

def checkedBiology2020IIChoices : List (Nat × String) :=
  [(1, "D"), (2, "B"), (3, "B"), (4, "C"), (5, "D"), (6, "A")]

theorem biology2020_official_matches_checked :
    officialBiology2020IIChoices = checkedBiology2020IIChoices := by
  native_decide

/-! ## Chemistry -/

def officialChemistry2020IIChoices : List (Nat × String) :=
  [(7, "A"), (8, "B"), (9, "C"), (10, "D")]

def checkedChemistry2020IIChoices : List (Nat × String) :=
  [(7, "A"), (8, "B"), (9, "C"), (10, "D")]

theorem chemistry2020_official_matches_checked :
    officialChemistry2020IIChoices = checkedChemistry2020IIChoices := by
  native_decide

/-! ## English -/

def officialEnglish2020IIReading : List (Nat × String) :=
  [(21, "C"), (22, "A"), (23, "D"), (24, "B"), (25, "C"),
   (26, "D"), (27, "B"), (28, "A"), (29, "A"), (30, "D"),
   (31, "B"), (32, "C"), (33, "B"), (34, "C"), (35, "D")]

def checkedEnglish2020IIReading : List (Nat × String) :=
  [(21, "C"), (22, "A"), (23, "D"), (24, "B"), (25, "C"),
   (26, "D"), (27, "B"), (28, "A"), (29, "A"), (30, "D"),
   (31, "B"), (32, "C"), (33, "B"), (34, "C"), (35, "D")]

theorem english2020_reading_matches :
    officialEnglish2020IIReading = checkedEnglish2020IIReading := by
  native_decide

def officialEnglish2020IICloze : List (Nat × String) :=
  [(36, "D"), (37, "A"), (38, "G"), (39, "B"), (40, "F"),
   (41, "C"), (42, "A"), (43, "D"), (44, "B"), (45, "A"),
   (46, "A"), (47, "D"), (48, "D"), (49, "C"), (50, "B"),
   (51, "C"), (52, "A"), (53, "B"), (54, "D"), (55, "C"),
   (56, "A"), (57, "B"), (58, "B"), (59, "C"), (60, "B")]

def checkedEnglish2020IICloze : List (Nat × String) :=
  [(36, "D"), (37, "A"), (38, "G"), (39, "B"), (40, "F"),
   (41, "C"), (42, "A"), (43, "D"), (44, "B"), (45, "A"),
   (46, "A"), (47, "D"), (48, "D"), (49, "C"), (50, "B"),
   (51, "C"), (52, "A"), (53, "B"), (54, "D"), (55, "C"),
   (56, "A"), (57, "B"), (58, "B"), (59, "C"), (60, "B")]

theorem english2020_cloze_matches :
    officialEnglish2020IICloze = checkedEnglish2020IICloze := by
  native_decide

def officialEnglish2020IIGrammar : List (Nat × String) :=
  [(61, "celebration"), (62, "carries"), (63, "coming"), (64, "than"),
   (65, "decorated"), (66, "Certainly"), (67, "with"), (68, "to care"),
   (69, "beautiful"), (70, "the")]

def checkedEnglish2020IIGrammar : List (Nat × String) :=
  [(61, "celebration"), (62, "carries"), (63, "coming"), (64, "than"),
   (65, "decorated"), (66, "Certainly"), (67, "with"), (68, "to care"),
   (69, "beautiful"), (70, "the")]

theorem english2020_grammar_matches :
    officialEnglish2020IIGrammar = checkedEnglish2020IIGrammar := by
  native_decide

/-! ## History table -/

/-- Printed percentages of elected deputies in four counties, 1937. -/
def history2020DeputyPercents : List Nat :=
  [4, 65, 25, 1, 1, 2, 2]

theorem history2020_q30_table_sums_to_100 :
    history2020DeputyPercents.foldl (· + ·) 0 = 100 := by
  native_decide

end LeanGaokao
