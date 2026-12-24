import LeanGaokao

open LeanGaokao

def line (paper : String) (items : List Item) : String :=
  s!"{paper}: {items.length} 题, 满分 {totalPoints items}, " ++
  s!"已证明 {pointsAt items .proved} 分, " ++
  s!"仅记录答案 {pointsAt items .keyRecorded} 分, " ++
  s!"无唯一答案 {pointsAt items .notUnique} 分"

def main : IO Unit := do
  IO.println "2025 高考语文全国卷 Lean 核对"
  IO.println (line "全国一卷" vol1Items)
  IO.println (line "全国二卷" vol2Items)
  IO.println s!"一卷断句复原: {render vol1Marked vol1Key}"
  IO.println s!"二卷断句复原: {render vol2Marked vol2Key}"
  IO.println "已证明分值只包括断句题。默写、选择题和其他主观题见 README 的核对范围。"
  IO.println "阅读赏析、文言翻译示例和作文不能由这些定理判定为唯一正确答案。"
