import LeanGaokao.Basic

/-!
Dictation items whose required lines are fixed by the named classical text.
The third blank on each paper asks for any couplet that fits a picture, so it
has no unique answer and is not proved here.

Source excerpts below are short public-domain quotations used only to show that
the collected answer is the line in the named work.
-/

namespace LeanGaokao

def containsLine (source line : String) : Bool :=
  source == line || (source.splitOn line).length > 1

def accepts (submitted : String) (allowed : List String) : Bool :=
  allowed.contains submitted

/-! ## 全国一卷 第 17 题 -/

def shishuoExcerpt : String :=
  "是故弟子不必不如师，师不必贤于弟子，闻道有先后，术业有专攻，如是而已。"

def queqiaoxianExcerpt : String :=
  "两情若是久长时，又岂在朝朝暮暮。"

def sumuzheExcerpt : String :=
  "叶上初阳干宿雨。水面清圆，一一风荷举。"

def vol1Dictation1 : List String :=
  ["弟子不必不如师", "是故弟子不必不如师"]

def vol1Dictation2 : List String :=
  ["两情若是久长时", "又岂在朝朝暮暮"]

theorem vol1_dictation1_in_source :
    containsLine shishuoExcerpt "弟子不必不如师" = true ∧
    containsLine shishuoExcerpt "师不必贤于弟子" = true := by
  native_decide

theorem vol1_dictation2_in_source :
    containsLine queqiaoxianExcerpt "两情若是久长时" = true ∧
    containsLine queqiaoxianExcerpt "又岂在朝朝暮暮" = true := by
  native_decide

theorem vol1_dictation1_accepts_optional_prefix :
    accepts "弟子不必不如师" vol1Dictation1 = true ∧
    accepts "是故弟子不必不如师" vol1Dictation1 = true := by
  native_decide

theorem vol1_dictation1_rejects_swapped_clause :
    accepts "师不必贤于弟子" vol1Dictation1 = false := by
  native_decide

/-- One published example for the lotus picture. Other fitting couplets also score. -/
theorem vol1_lotus_example_in_source :
    containsLine sumuzheExcerpt "水面清圆" = true ∧
    containsLine sumuzheExcerpt "一一风荷举" = true := by
  native_decide

/-! ## 全国二卷 第 17 题 -/

def chibifuExcerpt : String :=
  "余音袅袅，不绝如缕。"

def linanExcerpt : String :=
  "矮纸斜行闲作草，晴窗细乳戏分茶。"

def huanghelouExcerpt : String :=
  "两岸青山相对出，孤帆一片日边来。"

theorem vol2_dictation1_in_source :
    containsLine chibifuExcerpt "余音袅袅" = true ∧
    containsLine chibifuExcerpt "不绝如缕" = true := by
  native_decide

theorem vol2_dictation2_in_source :
    containsLine linanExcerpt "矮纸斜行闲作草" = true ∧
    containsLine linanExcerpt "晴窗细乳戏分茶" = true := by
  native_decide

theorem vol2_boat_example_in_source :
    containsLine huanghelouExcerpt "两岸青山相对出" = true ∧
    containsLine huanghelouExcerpt "孤帆一片日边来" = true := by
  native_decide

end LeanGaokao
