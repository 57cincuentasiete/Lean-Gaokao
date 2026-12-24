import LeanGaokao.Basic

/-!
Classical punctuation items.

The unmarked sentences are quoted from the public-domain source texts used by
the papers, not from the modern copyrighted exam booklets. Break labels follow
the item format: eight candidate gaps, exactly three of which should be marked.
Marking more than three gaps scores zero; otherwise each correct gap scores one.
-/

namespace LeanGaokao

def breakChars (breaks : List Break) : List Char :=
  breaks.map Break.toChar

/-- Render a labeled sentence, turning selected labels into commas. -/
def render (marked : String) (breaks : List Break) : String :=
  let chosen := breakChars breaks
  String.ofList <| marked.toList.filterMap fun c =>
    if chosen.contains c then some '，'
    else if isBreakChar c then none
    else some c

/-- Drop break labels and keep the classical characters. -/
def unlabel (marked : String) : String :=
  String.ofList <| marked.toList.filter fun c => !isBreakChar c

def punctuationScore (marked key : List Break) : Nat :=
  let marks := marked.eraseDups
  if marks.length > 3 then 0
  else (marks.filter fun m => key.contains m).length

def labelsOccurOnce (marked : String) : Bool :=
  let chars := marked.toList
  ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H'].all fun c =>
    (chars.filter (· == c)).length == 1

/-! ## 全国一卷 第 10 题

Source: 刘向《列女传》卷三，鲁漆室女。
Labeled form used by the item:
夫鲁国A有患者B君臣父子C皆被其辱D祸E及众庶F妇人G独安H所避乎
-/

def vol1Marked : String :=
  "夫鲁国A有患者B君臣父子C皆被其辱D祸E及众庶F妇人G独安H所避乎"

def vol1Raw : String :=
  "夫鲁国有患者君臣父子皆被其辱祸及众庶妇人独安所避乎"

def vol1Key : List Break := [.B, .D, .F]

def vol1Punctuated : String :=
  "夫鲁国有患者，君臣父子皆被其辱，祸及众庶，妇人独安所避乎"

theorem vol1_labels_complete : labelsOccurOnce vol1Marked = true := by
  native_decide

theorem vol1_unlabeled_matches_source : unlabel vol1Marked = vol1Raw := by
  native_decide

theorem vol1_key_recovers_reading :
    render vol1Marked vol1Key = vol1Punctuated := by
  native_decide

theorem vol1_key_scores_full :
    punctuationScore vol1Key vol1Key = 3 := by
  native_decide

theorem vol1_two_breaks_score_two :
    punctuationScore [.B, .D] vol1Key = 2 := by
  native_decide

theorem vol1_overmark_scores_zero :
    punctuationScore [.A, .B, .D, .F] vol1Key = 0 := by
  native_decide

theorem vol1_wrong_triple_is_not_full :
    punctuationScore [.A, .C, .E] vol1Key = 0 := by
  native_decide

/-! ## 全国二卷 第 10 题

Source: 《晋书·郗鉴传》。
Labeled form:
温既素有此A计B深纳C其言D遂定E废F立G超H始谋也
-/

def vol2Marked : String :=
  "温既素有此A计B深纳C其言D遂定E废F立G超H始谋也"

def vol2Raw : String :=
  "温既素有此计深纳其言遂定废立超始谋也"

def vol2Key : List Break := [.B, .D, .G]

def vol2Punctuated : String :=
  "温既素有此计，深纳其言，遂定废立，超始谋也"

theorem vol2_labels_complete : labelsOccurOnce vol2Marked = true := by
  native_decide

theorem vol2_unlabeled_matches_source : unlabel vol2Marked = vol2Raw := by
  native_decide

theorem vol2_key_recovers_reading :
    render vol2Marked vol2Key = vol2Punctuated := by
  native_decide

theorem vol2_key_scores_full :
    punctuationScore vol2Key vol2Key = 3 := by
  native_decide

theorem vol2_overmark_scores_zero :
    punctuationScore [.B, .D, .F, .G] vol2Key = 0 := by
  native_decide

/-- A minority transcription printed ACE. That reading does not match the source clauses. -/
theorem vol2_ace_does_not_match_reading :
    render vol2Marked [.A, .C, .E] ≠ vol2Punctuated := by
  native_decide

end LeanGaokao
