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
  IO.println "阅读文章逻辑核对："
  for item in passageResults do
    let mark := match item.2 with
      | .pass => "通过"
      | .gap => "不能判定全文"
      | .fail => "未通过"
    IO.println s!"{item.1}：{mark}"
  IO.println "公有领域节选由上面的逻辑检查判定。现代文全文未入库，Lean 核对的是已登记的支撑句。"
  IO.println "阅读文章逻辑谬误核对："
  for item in fallacyResults do
    let mark := match item.2 with
      | .noneFound => "未见逻辑谬误"
      | .gap => "不能判定全文"
      | .found => "未通过"
    IO.println s!"{item.1}：{mark}"
  IO.println "严格标准：有细微问题即不通过。"
  IO.println "种植问答未通过：问四缺失；“与教育儿童无异”；“断无不能生活”“三端缺一”等绝对结论缺少文内证明。"
  IO.println "考信录未通过：衍生过程只作断言；“虚言竟成实事”强于文中的“信者愈多”。"
  IO.println "底本核对："
  IO.println s!"一卷《左传》节选：{if excerptOf zuoExam zuoSource then "通过" else "未通过"}"
  IO.println s!"一卷《列女传》节选：{if excerptOf lieExam lieSource then "通过" else "未通过"}"
  IO.println s!"一卷《韩诗外传》稀见字：{if sameChars hanExamWithRare hanSource then "通过" else "未通过"}（转写作𩥇，维基文库作𩨍；另有转写漏字）"
  IO.println s!"一卷《考信录》辨士本：{if sameChars kaoExam kaoSourceBian then "通过" else "未通过"}"
  IO.println s!"一卷王安石诗：{if sameChars wangPoem wangSource then "通过" else "未通过"}"
  IO.println s!"二卷《晋书》践作/践阼：{if sameChars jinExamJianzuo jinSourceJianzuo then "通过" else "未通过"}"
  IO.println s!"二卷《东坡志林》郗/郤：{if sameChars dongExam dongSourceXi then "通过" else "未通过"}"
  IO.println s!"二卷宋之问骞/鶱：{if sameChars songExamQian songSourceXian then "通过" else "未通过"}"
  IO.println s!"二卷陈子昂暧本：{if sameChars chenExamAi chenSourceAi then "通过" else "未通过"}"
  IO.println "一卷种植问答、鼓书艺人两篇未做全文入库核对。"
  IO.println "二卷信息类阅读两则材料未做全文入库核对。"
  IO.println "二卷《儒林外史》与维基文库本有又/倒、觉得/觉的等用字差异，未通过逐字核对。"
  IO.println "2020-2025 试卷目录："
  IO.println s!"已确认试卷 {catalog.length} 套，编号互异：{catalogIds.eraseDups.length == catalogIds.length}"
  IO.println s!"陕西 2020 年公布参考答案的全国 II 卷：{(catalog.filter (fun paper => paper.keyStatus == .provincialReferenceAnswersPublished)).length} 套"
  IO.println "2020 全国 II 卷理科数学，官方参考答案与重算结果："
  IO.println s!"一致：{officialMath2020IIScience == recomputedMath2020IIScience}"
  for item in recomputedMath2020IIScience do
    IO.println s!"第 {item.1} 题：{item.2}"
  IO.println "2025 全国一卷数学，已重算题目："
  for item in math2025Vol1Checked do
    IO.println s!"第 {item.1} 题：{item.2}"
  IO.println "2020 全国 II 卷物理，官方参考答案与重算结果："
  IO.println s!"一致：{officialPhysics2020II == recomputedPhysics2020II}"
  for item in recomputedPhysics2020II do
    IO.println s!"第 {item.1} 题：{item.2}"
  IO.println s!"物理第 22 题理论加速度 1.96 m/s²：{(150 - 100) * 980 / (150 + 100) == 196}"
  IO.println s!"化学第 7–10 题官方答案与按题面核对结果一致：{officialChemistry2020IIChoices == checkedChemistry2020IIChoices}"
  IO.println s!"生物第 1–6 题官方答案与按题面核对结果一致：{officialBiology2020IIChoices == checkedBiology2020IIChoices}"
  IO.println s!"生物密码子翻译与同义替换后序列一致：{translateCodons ["UAC", "GAA", "CAU", "UGG"] == translateCodons ["UAU", "GAG", "CAC", "UGG"]}"
  IO.println s!"英语阅读第 21–35 题与原文核对一致：{officialEnglish2020IIReading == checkedEnglish2020IIReading}"
  IO.println s!"英语完形第 36–60 题与原文核对一致：{officialEnglish2020IICloze == checkedEnglish2020IICloze}"
  IO.println s!"英语语法填空第 61–70 题与原文核对一致：{officialEnglish2020IIGrammar == checkedEnglish2020IIGrammar}"
  IO.println "英语听力没有音频，未核对。"
  IO.println s!"历史第 30 题表中百分比合计：{history2020DeputyPercents.foldl (· + ·) 0}"
  IO.println "政治、历史、地理的多数选择题依赖课程判断或题图，官方字母已从扫描件读出，但没有全部写成 Lean 证明。"
  IO.println "教育部教育考试院未发布全国卷逐题官方答案。2021–2025 年这些科目尚未逐题核对。"
  IO.println "省级选考卷在核对范围内，但尚未逐卷列入，也尚未逐题核对。"
