import LeanGaokao.Basic

/-!
Item inventories for the two national papers.

Point values follow the published paper structures:
全国一卷 阅读 72 + 语言文字运用 18 + 写作 60 = 150
全国二卷 阅读 72 + 语言文字运用 18 + 写作 60 = 150

Single-choice keys below are the widely circulated 网络收集参考答案, cross-checked
across more than one transcription. They are not a substitute for a provincial
marking scheme. Subjective items are listed only so the point total can be proved.
-/

namespace LeanGaokao

structure ChoiceKey where
  paper : String
  number : Nat
  key : Choice
  deriving Repr, BEq

/-- 全国一卷客观选择题的收集答案。 -/
def vol1ChoiceKeys : List ChoiceKey :=
  [ ⟨"全国一卷", 1, .B⟩
  , ⟨"全国一卷", 2, .D⟩
  , ⟨"全国一卷", 6, .A⟩
  , ⟨"全国一卷", 7, .C⟩
  , ⟨"全国一卷", 11, .D⟩
  , ⟨"全国一卷", 12, .B⟩
  , ⟨"全国一卷", 15, .D⟩
  , ⟨"全国一卷", 19, .C⟩
  , ⟨"全国一卷", 20, .B⟩
  ]

/-- 全国二卷客观选择题的收集答案。 -/
def vol2ChoiceKeys : List ChoiceKey :=
  [ ⟨"全国二卷", 1, .B⟩
  , ⟨"全国二卷", 2, .C⟩
  , ⟨"全国二卷", 3, .A⟩
  , ⟨"全国二卷", 6, .C⟩
  , ⟨"全国二卷", 7, .B⟩
  , ⟨"全国二卷", 11, .C⟩
  , ⟨"全国二卷", 12, .C⟩
  , ⟨"全国二卷", 15, .D⟩
  , ⟨"全国二卷", 18, .D⟩
  , ⟨"全国二卷", 19, .B⟩
  ]

def choiceNumbersUnique (keys : List ChoiceKey) : Bool :=
  let numbers := keys.map (·.number)
  numbers.eraseDups.length == numbers.length

theorem vol1_choice_keys_are_distinct_items :
    choiceNumbersUnique vol1ChoiceKeys = true := by
  native_decide

theorem vol2_choice_keys_are_distinct_items :
    choiceNumbersUnique vol2ChoiceKeys = true := by
  native_decide

theorem vol1_choice_key_count : vol1ChoiceKeys.length = 9 := by
  native_decide

theorem vol2_choice_key_count : vol2ChoiceKeys.length = 10 := by
  native_decide

def vol1Items : List Item :=
  [ ⟨1, 3, .singleChoice, .keyRecorded⟩
  , ⟨2, 3, .singleChoice, .keyRecorded⟩
  , ⟨3, 3, .languageFill, .keyRecorded⟩
  , ⟨4, 4, .shortAnswer, .notUnique⟩
  , ⟨5, 6, .shortAnswer, .notUnique⟩
  , ⟨6, 3, .singleChoice, .keyRecorded⟩
  , ⟨7, 3, .singleChoice, .keyRecorded⟩
  , ⟨8, 4, .shortAnswer, .notUnique⟩
  , ⟨9, 6, .shortAnswer, .notUnique⟩
  , ⟨10, 3, .punctuation, .proved⟩
  , ⟨11, 3, .singleChoice, .keyRecorded⟩
  , ⟨12, 3, .singleChoice, .keyRecorded⟩
  , ⟨13, 8, .shortAnswer, .notUnique⟩
  , ⟨14, 5, .shortAnswer, .notUnique⟩
  , ⟨15, 3, .singleChoice, .keyRecorded⟩
  , ⟨16, 6, .shortAnswer, .notUnique⟩
  , ⟨17, 6, .dictation, .keyRecorded⟩
  , ⟨18, 4, .shortAnswer, .keyRecorded⟩
  , ⟨19, 3, .singleChoice, .keyRecorded⟩
  , ⟨20, 3, .singleChoice, .keyRecorded⟩
  , ⟨21, 4, .shortAnswer, .notUnique⟩
  , ⟨22, 4, .shortAnswer, .notUnique⟩
  , ⟨23, 60, .essay, .notUnique⟩
  ]

def vol2Items : List Item :=
  [ ⟨1, 3, .singleChoice, .keyRecorded⟩
  , ⟨2, 3, .singleChoice, .keyRecorded⟩
  , ⟨3, 3, .singleChoice, .keyRecorded⟩
  , ⟨4, 4, .shortAnswer, .notUnique⟩
  , ⟨5, 6, .shortAnswer, .notUnique⟩
  , ⟨6, 3, .singleChoice, .keyRecorded⟩
  , ⟨7, 3, .singleChoice, .keyRecorded⟩
  , ⟨8, 6, .shortAnswer, .notUnique⟩
  , ⟨9, 6, .shortAnswer, .notUnique⟩
  , ⟨10, 3, .punctuation, .proved⟩
  , ⟨11, 3, .singleChoice, .keyRecorded⟩
  , ⟨12, 3, .singleChoice, .keyRecorded⟩
  , ⟨13, 8, .shortAnswer, .notUnique⟩
  , ⟨14, 3, .shortAnswer, .notUnique⟩
  , ⟨15, 3, .singleChoice, .keyRecorded⟩
  , ⟨16, 6, .shortAnswer, .notUnique⟩
  , ⟨17, 6, .dictation, .keyRecorded⟩
  , ⟨18, 3, .singleChoice, .keyRecorded⟩
  , ⟨19, 3, .singleChoice, .keyRecorded⟩
  , ⟨20, 3, .languageFill, .keyRecorded⟩
  , ⟨21, 3, .languageFill, .keyRecorded⟩
  , ⟨22, 6, .shortAnswer, .notUnique⟩
  , ⟨23, 60, .essay, .notUnique⟩
  ]

theorem vol1_has_23_items : vol1Items.length = 23 := by native_decide
theorem vol2_has_23_items : vol2Items.length = 23 := by native_decide

theorem vol1_totals_150 : totalPoints vol1Items = 150 := by native_decide
theorem vol2_totals_150 : totalPoints vol2Items = 150 := by native_decide

theorem vol1_item_numbers :
    vol1Items.map (·.number) = List.range' 1 23 := by
  native_decide

theorem vol2_item_numbers :
    vol2Items.map (·.number) = List.range' 1 23 := by
  native_decide

/-
Only the punctuation items are marked proved: the key is recovered from the
classical sentence and the scoring rule. Dictation source checks, the gloss
check for 全国一卷第 11 题, and the correction-form check for 全国二卷第 21 题
are additional lemmas; those items stay keyRecorded because the whole item is
not decided by those lemmas alone.
-/

theorem vol1_proved_points : pointsAt vol1Items .proved = 3 := by native_decide
theorem vol2_proved_points : pointsAt vol2Items .proved = 3 := by native_decide

end LeanGaokao
