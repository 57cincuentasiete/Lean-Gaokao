import LeanGaokao.Coherence

/-!
Logical-fallacy check for the reading passages.

Lean checks encoded patterns that a stored excerpt can decide:
an unqualified contradiction, a conclusion whose recorded reason is absent,
and a missing qualification on a claim the same passage later limits.

A literary analogy, a historical premise, and an omitted exam question are
recorded as notes. They are not treated as proved fallacies.
Modern full texts stay out of the repository.
-/

namespace LeanGaokao

inductive FallacyResult where
  | noneFound
  | gap
  | found
  deriving DecidableEq, Repr, BEq

structure Tension where
  left : String
  right : String
  qualifier : String
  deriving Repr

/-- Both sides are asserted and the qualification is absent. -/
def bareContradiction (tension : Tension) (text : String) : Bool :=
  excerptOf tension.left text &&
    excerptOf tension.right text &&
    !excerptOf tension.qualifier text

def anyBareContradiction (tensions : List Tension) (text : String) : Bool :=
  tensions.any fun tension => bareContradiction tension text

def fallacyVerdict (bad gap : Bool) : FallacyResult :=
  if gap then .gap
  else if bad then .found
  else .noneFound

/-! ## 全国一卷 -/

def plantingFallacyText : String :=
  "依法种植，断无不能生活之理。湿不如干。过干如经发觉，可以立刻浇灌而使之湿，过湿则不能立刻使之干也。培植花树，与教育儿童无异。问四：……答：……"

theorem planting_question_four_blocks_full_fallacy_check :
    excerptOf "问四：……" plantingFallacyText = true := by
  native_decide

theorem planting_analogy_is_stated_as_identity :
    excerptOf "培植花树，与教育儿童无异" plantingFallacyText = true := by
  native_decide

def plantingFallacy : FallacyResult :=
  fallacyVerdict false true

def drumTension : Tension :=
  ⟨"既不悲伤，也不发愁", "觉着心疼", "看来"⟩

theorem drum_tension_is_qualified :
    bareContradiction drumTension drumRecordedText = false := by
  native_decide

def drumFallacy : FallacyResult :=
  fallacyVerdict (bareContradiction drumTension drumRecordedText) false

def wuhanTension : Tension :=
  ⟨"我以离开武汉为耻", "便须起身", "迁移之议既成"⟩

theorem wuhan_leaving_is_qualified :
    bareContradiction wuhanTension wuhanRecordedText = false := by
  native_decide

def wuhanFallacy : FallacyResult :=
  fallacyVerdict (bareContradiction wuhanTension wuhanRecordedText) false

theorem zuo_reasons_remain_present :
    allLinksPresent zuoLinks zuoExam = true := by
  native_decide

theorem lie_analogy_keeps_its_shared_point :
    excerptOf "使我终岁不食葵" lieExam = true ∧
    excerptOf "令吾终身无兄" lieExam = true ∧
    excerptOf "祸及众庶" lieExam = true ∧
    excerptOf "妇人独安所避乎" lieExam = true := by
  native_decide

theorem han_analogy_states_the_transfer_of_harm :
    excerptOf "越兵威者，吴也" hanExam = true ∧
    excerptOf "兄死者，我也" hanExam = true ∧
    excerptOf "能无忧乎" hanExam = true := by
  native_decide

theorem kao_conclusion_keeps_its_stated_premises :
    allLinksPresent kaoLinks kaoExam = true ∧
    excerptOf "此不过设言耳" kaoExam = true ∧
    excerptOf "虚言竟成实事" kaoExam = true ∧
    excerptOf "信者愈多" kaoExam = true := by
  native_decide

def zuoFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent zuoLinks zuoExam) false

def lieFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent lieLinks lieExam) false

def hanFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent hanLinks hanExam) false

def kaoFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent kaoLinks kaoExam) false

def wangFallacy : FallacyResult :=
  fallacyVerdict
    (!orderHolds ["愧君持赠有佳篇", "论心于此亦同坚"] wangPoem)
    false

/-! ## 全国二卷 -/

def styleTension : Tension :=
  ⟨"就是短、实、新", "也不是说长文章一概不好", "宜短则短，宜长则长"⟩

theorem style_length_claim_is_qualified :
    bareContradiction styleTension styleRecordedText = false := by
  native_decide

def styleFallacy : FallacyResult :=
  fallacyVerdict (bareContradiction styleTension styleRecordedText) false

def rhetoricFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent rhetoricLinks rhetoricRecordedText) false

def rulinFallacy : FallacyResult :=
  fallacyVerdict
    (!orderHolds ["又出了几个奇人", "快活似杀矢棋", "又不贪图人的富贵", "不觉凄然泪下"] rulinExam)
    false

def jinFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent jinLinks jinExam) false

theorem dong_filial_tension_is_classified :
    excerptOf "以其父愔忠于王室，不知之" dongLogicExam = true ∧
    excerptOf "君子之孝" dongLogicExam = true ∧
    excerptOf "小人之孝也" dongLogicExam = true := by
  native_decide

def dongFallacy : FallacyResult :=
  fallacyVerdict (!allLinksPresent dongLinks dongLogicExam) false

theorem song_inference_is_marked :
    excerptOf "当是恋恩波" songPoem = true := by
  native_decide

def songFallacy : FallacyResult :=
  fallacyVerdict (!excerptOf "当是恋恩波" songPoem) false

def chenFallacy : FallacyResult :=
  fallacyVerdict
    (!orderHolds ["古壁仙人画", "长鸣谁复闻"] chenPoem)
    false

/-- 缺少限定的相反主张会被判为发现矛盾。 -/
theorem bare_contradiction_is_detected :
    bareContradiction
      ⟨"既不悲伤，也不发愁", "觉着心疼", "看来"⟩
      "既不悲伤，也不发愁。觉着心疼。" = true := by
  native_decide

def fallacyResults : List (String × FallacyResult) :=
  [ ⟨"全国一卷 种植入门问答", plantingFallacy⟩
  , ⟨"全国一卷 鼓书艺人", drumFallacy⟩
  , ⟨"全国一卷 我为什么离开武汉", wuhanFallacy⟩
  , ⟨"全国一卷 左传", zuoFallacy⟩
  , ⟨"全国一卷 列女传", lieFallacy⟩
  , ⟨"全国一卷 韩诗外传", hanFallacy⟩
  , ⟨"全国一卷 考信录", kaoFallacy⟩
  , ⟨"全国一卷 王安石诗", wangFallacy⟩
  , ⟨"全国二卷 文风材料", styleFallacy⟩
  , ⟨"全国二卷 消极修辞", rhetoricFallacy⟩
  , ⟨"全国二卷 儒林外史", rulinFallacy⟩
  , ⟨"全国二卷 晋书", jinFallacy⟩
  , ⟨"全国二卷 东坡志林", dongFallacy⟩
  , ⟨"全国二卷 宋之问诗", songFallacy⟩
  , ⟨"全国二卷 陈子昂诗", chenFallacy⟩
  ]

theorem no_passage_has_an_encoded_fallacy :
    fallacyResults.all (fun item => item.2 != .found) = true := by
  native_decide

theorem only_planting_fallacy_check_is_a_gap :
    (fallacyResults.filter fun item => item.2 == .gap).length = 1 := by
  native_decide

end LeanGaokao
