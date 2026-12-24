import LeanGaokao.Collate

/-!
Logical coherence of each reading passage.

This checks whether the passage itself holds together: each encoded conclusion
has a reason in the same passage, narrative steps stay in order, and a listed
tension is qualified rather than left as a bare contradiction.

Historical truth and literary quality are outside this check.
Public-domain excerpts are stored here. Modern reading texts are not: only the
short phrases needed to record the support links.
-/

namespace LeanGaokao

inductive CoherenceResult where
  | pass
  | gap
  | fail
  deriving DecidableEq, Repr, BEq

def startsWithChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && startsWithChars xs ys

def plainIndexFrom (needle haystack : List Char) (index : Nat) : Option Nat :=
  match haystack with
  | [] => if needle.isEmpty then some index else none
  | _ :: rest =>
      if startsWithChars needle haystack then some index
      else plainIndexFrom needle rest (index + 1)

def plainIndex (needle haystack : String) : Option Nat :=
  plainIndexFrom (plain needle) (plain haystack) 0

def appearsBefore (earlier later text : String) : Bool :=
  match plainIndex earlier text, plainIndex later text with
  | some i, some j => i < j
  | _, _ => false

structure SupportLink where
  conclusion : String
  reason : String
  deriving Repr

def linkPresent (link : SupportLink) (text : String) : Bool :=
  excerptOf link.conclusion text && excerptOf link.reason text

def allLinksPresent (links : List SupportLink) (text : String) : Bool :=
  links.all fun link => linkPresent link text

def orderHolds (steps : List String) (text : String) : Bool :=
  match steps with
  | [] => true
  | [_] => true
  | first :: second :: rest =>
      appearsBefore first second text && orderHolds (second :: rest) text

def coherentText (links : List SupportLink) (steps : List String) (text : String) : Bool :=
  allLinksPresent links text && orderHolds steps text

def verdictOf (supported gap : Bool) : CoherenceResult :=
  if gap then .gap
  else if supported then .pass
  else .fail

/-! ## 全国一卷阅读Ⅰ：只登记短句，全文不入库 -/

def plantingVisibleLinks : List SupportLink :=
  [ ⟨"是以种树必得趁晴天", "因为在雨天，泥土一经雨淋，容易成块"⟩
  , ⟨"此为必须深耕之理由", "花树发达与否，全靠乎根"⟩
  , ⟨"此即不可深种之理由", "花与树之呼吸，在枝干与叶"⟩
  , ⟨"过湿则不能立刻使之干也", "过干如经发觉，可以立刻浇灌而使之湿"⟩
  ]

def plantingRecordedText : String :=
  "因为在雨天，泥土一经雨淋，容易成块，是以种树必得趁晴天。花树发达与否，全靠乎根，此为必须深耕之理由。花与树之呼吸，在枝干与叶，此即不可深种之理由。过干如经发觉，可以立刻浇灌而使之湿，过湿则不能立刻使之干也。问四：……答：……"

theorem planting_visible_links_are_recorded :
    allLinksPresent plantingVisibleLinks plantingRecordedText = true := by
  native_decide

theorem planting_question_four_is_omitted :
    excerptOf "问四：……" plantingRecordedText = true ∧
    excerptOf "答：……" plantingRecordedText = true := by
  native_decide

/-- 严格标准：问四缺失，且文中有“无异”和未经证明的绝对结论，不能通过。 -/
def plantingResult : CoherenceResult := .fail

/-! ## 全国一卷阅读Ⅱ：只登记短句 -/

def drumRecordedText : String :=
  "乘客中看来只有一个人是既不悲伤，也不发愁。宝庆看到这些一身煤烟的可怜孩子，觉着心疼。他想要给孩子们唱上一段，可是心里直翻腾，开不了口。船已经驶过了最后一道险滩。宝庆领着孩子们走过跳板，跳进水里。"

theorem drum_appearance_is_qualified :
    excerptOf "看来只有一个人是既不悲伤，也不发愁" drumRecordedText = true := by
  native_decide

theorem drum_inner_distress_follows_qualified_appearance :
    appearsBefore "看来只有一个人是既不悲伤，也不发愁" "觉着心疼" drumRecordedText = true ∧
    excerptOf "心里直翻腾" drumRecordedText = true := by
  native_decide

theorem drum_bath_follows_last_rapid :
    appearsBefore "船已经驶过了最后一道险滩" "跳进水里" drumRecordedText = true := by
  native_decide

def drumResult : CoherenceResult :=
  verdictOf
    (excerptOf "看来只有一个人是既不悲伤，也不发愁" drumRecordedText &&
      appearsBefore "船已经驶过了最后一道险滩" "跳进水里" drumRecordedText)
    false

def wuhanLinks : List SupportLink :=
  [ ⟨"我去不了", "我的身体弱"⟩
  , ⟨"我决定停在武汉，写稿子", "我去不了"⟩
  , ⟨"便须起身", "迁移之议既成，武汉不允许我住下去了"⟩
  ]

def wuhanRecordedText : String :=
  "最理想的当然是到军队里服务。但是，我去不了。我的身体弱。我决定停在武汉，写稿子。我以离开武汉为耻。我真不愿走！迁移之议既成，武汉不允许我住下去了。船票不易得，抓到一张，便须起身。"

theorem wuhan_links_are_recorded :
    allLinksPresent wuhanLinks wuhanRecordedText = true := by
  native_decide

theorem wuhan_leave_follows_relocation :
    orderHolds
      ["我去不了", "我的身体弱", "我决定停在武汉，写稿子", "我以离开武汉为耻",
        "迁移之议既成，武汉不允许我住下去了", "便须起身"]
      wuhanRecordedText = true := by
  native_decide

def wuhanResult : CoherenceResult :=
  verdictOf
    (allLinksPresent wuhanLinks wuhanRecordedText &&
      orderHolds ["我以离开武汉为耻", "迁移之议既成，武汉不允许我住下去了", "便须起身"]
        wuhanRecordedText)
    false

/-! ## 全国一卷阅读Ⅲ、阅读Ⅳ：公有领域节选 -/

def hanExam : String :=
  "鲁监门之女婴相从绩，中夜而泣涕，其偶曰：“何谓而泣也？”婴曰：“吾闻卫世子不肖，所以泣也。”其偶曰：“卫世子不肖，诸侯之忧也，子曷为泣也？”婴曰：“吾闻之异乎子之言也。昔者宋之桓司马得罪于宋君，出于鲁，其马佚而吾园，而食吾园之葵。是岁，吾闻园人亡利之半。越王勾践起兵而攻吴，诸侯畏其威，鲁往献女，吾姊与焉，兄往视之，道畏而死。越兵威者，吴也；兄死者，我也。今卫世子甚不肖，好兵，吾男弟三人，能无忧乎？”"

def zuoLinks : List SupportLink :=
  [ ⟨"吾子其早图之", "吾小国惧矣"⟩
  , ⟨"吾侪何知焉", "老夫其国家不能恤"⟩
  ]

theorem zuo_is_coherent :
    coherentText zuoLinks
      ["老夫其国家不能恤", "今王室实蠢蠢焉", "吾小国惧矣", "吾侪何知焉", "吾子其早图之"]
      zuoExam = true := by
  native_decide

def lieLinks : List SupportLink :=
  [ ⟨"妇人独安所避乎", "使我终岁不食葵"⟩
  , ⟨"妇人独安所避乎", "令吾终身无兄"⟩
  , ⟨"不然，非子所知也", "此乃鲁大夫之忧，妇人何与焉"⟩
  ]

theorem lie_is_coherent :
    coherentText lieLinks
      ["吾忧鲁君老，太子幼", "妇人何与焉", "使我终岁不食葵", "令吾终身无兄", "妇人独安所避乎"]
      lieExam = true := by
  native_decide

def hanLinks : List SupportLink :=
  [ ⟨"能无忧乎", "兄死者，我也"⟩
  , ⟨"吾闻之异乎子之言也", "子曷为泣也"⟩
  , ⟨"能无忧乎", "而食吾园之葵"⟩
  ]

theorem han_is_coherent :
    coherentText hanLinks
      ["卫世子不肖，所以泣也", "子曷为泣也", "而食吾园之葵", "兄死者，我也", "能无忧乎"]
      hanExam = true := by
  native_decide

def kaoLinks : List SupportLink :=
  [ ⟨"此不过设言耳", "非以为实有此事也"⟩
  , ⟨"遂至虚言竟成实事", "误以为实事而采之入书"⟩
  , ⟨"抑亦过矣", "遂信之而不疑"⟩
  ]

theorem kao_is_coherent :
    coherentText kaoLinks
      ["非以为实有此事也", "误以为实事而采之入书", "此不过设言耳", "遂至虚言竟成实事",
        "遂信之而不疑", "抑亦过矣"]
      kaoExam = true := by
  native_decide

theorem wang_is_coherent :
    orderHolds
      ["玉堂新样世争传", "愧君持赠有佳篇", "久埋瘴雾看犹湿", "一取春波洗更鲜", "论心于此亦同坚"]
      wangPoem = true := by
  native_decide

def zuoResult : CoherenceResult :=
  verdictOf
    (coherentText zuoLinks
      ["老夫其国家不能恤", "今王室实蠢蠢焉", "吾小国惧矣", "吾侪何知焉", "吾子其早图之"]
      zuoExam)
    false

def lieResult : CoherenceResult :=
  verdictOf
    (coherentText lieLinks
      ["吾忧鲁君老，太子幼", "妇人何与焉", "使我终岁不食葵", "令吾终身无兄", "妇人独安所避乎"]
      lieExam)
    false

def hanResult : CoherenceResult :=
  verdictOf
    (coherentText hanLinks
      ["卫世子不肖，所以泣也", "子曷为泣也", "而食吾园之葵", "兄死者，我也", "能无忧乎"]
      hanExam)
    false

/-- 严格标准：衍生过程只作断言，“虚言竟成实事”强于“信者愈多”，不能通过。 -/
def kaoResult : CoherenceResult := .fail

def wangResult : CoherenceResult :=
  verdictOf
    (orderHolds
      ["玉堂新样世争传", "愧君持赠有佳篇", "久埋瘴雾看犹湿", "一取春波洗更鲜", "论心于此亦同坚"]
      wangPoem)
    false

/-! ## 全国二卷阅读Ⅰ：只登记短句 -/

def styleLinks : List SupportLink :=
  [ ⟨"宜短则短，宜长则长", "也不是说长文章一概不好"⟩
  , ⟨"这和形式主义的套话、穿靴戴帽是两回事", "需要在重要文件和重要讲话中反复强调"⟩
  , ⟨"并不是要去刻意求新", "讲出新意"⟩
  ]

def styleRecordedText : String :=
  "我想另外提出三个字，就是短、实、新。当然，也不是说长文章一概不好。文章长短要视具体情况而定，宜短则短，宜长则长。一些关于党和国家工作的总体性要求，需要在重要文件和重要讲话中反复强调。这和形式主义的套话、穿靴戴帽是两回事。讲出新意，并不是要去刻意求新，甚至搞文字游戏。"

theorem style_qualifications_are_recorded :
    allLinksPresent styleLinks styleRecordedText = true := by
  native_decide

def styleResult : CoherenceResult :=
  verdictOf (allLinksPresent styleLinks styleRecordedText) false

def rhetoricLinks : List SupportLink :=
  [ ⟨"总拿明白做它的总目标", "使人理会事物的条理"⟩
  , ⟨"就要求是概念的、抽象的、普通的", "才能使它的意义限于所说"⟩
  , ⟨"也须是质实的、平凡的", "又将使读者分心于语言的外表"⟩
  ]

def rhetoricRecordedText : String :=
  "以使人理会事物的条理、事物的概况为目的。所以这一方面的修辞总是消极的，总拿明白做它的总目标。所以所用的语言，就要求是概念的、抽象的、普通的，而非感性的、具体的、特殊的。因为概念的、抽象的、普通的语言，才能使它的意义限于所说。又所用的语言，也须是质实的、平凡的，不是华丽的、奇特的。因为假如用了华丽奇特的语言，又将使读者分心于语言的外表。这四端是消极修辞最低的限度。"

theorem rhetoric_links_are_recorded :
    allLinksPresent rhetoricLinks rhetoricRecordedText = true := by
  native_decide

def rhetoricResult : CoherenceResult :=
  verdictOf (allLinksPresent rhetoricLinks rhetoricRecordedText) false

/-! ## 全国二卷阅读Ⅱ、Ⅲ、Ⅳ：公有领域节选 -/

def rulinExam : String :=
  "那知市井中间，又出了几个奇人。王太大笑道：天下那里还有个快活似杀矢棋的事！说毕，哈哈大笑，头也不回，就去了。荆元道：又不贪图人的富贵，又不伺候人的颜色，天不收，地不管，倒不快活？于老者听到深微之处，不觉凄然泪下。"

theorem rulin_is_coherent :
    orderHolds
      ["又出了几个奇人", "快活似杀矢棋", "头也不回，就去了", "又不贪图人的富贵", "不觉凄然泪下"]
      rulinExam = true := by
  native_decide

def jinExam : String :=
  "时愔在北府，温恒云京口酒可饮，兵可用，深不欲愔居之。愔遣笺诣温，欲共奖王室。超取视，寸寸毁裂，乃更作笺，自陈老病。温得笺大喜，即转愔为会稽太守。温怀不轨，欲立霸王之基，超为之谋。温既素有此计，深纳其言，遂定废立，超始谋也。"

def jinLinks : List SupportLink :=
  [ ⟨"深不欲愔居之", "京口酒可饮，兵可用"⟩
  , ⟨"温得笺大喜", "自陈老病"⟩
  , ⟨"超始谋也", "深纳其言，遂定废立"⟩
  ]

theorem jin_is_coherent :
    coherentText jinLinks
      ["深不欲愔居之", "寸寸毁裂", "自陈老病", "即转愔为会稽太守", "超为之谋", "遂定废立", "超始谋也"]
      jinExam = true := by
  native_decide

def dongLogicExam : String :=
  "郗超虽为桓温腹心，以其父愔忠于王室，不知之。将死，出一箱付门生，曰：本欲焚之。我死后，公若大损眠食，可呈此箱，不尔便烧之。愔后果哀悼成疾，门生以指呈之。愔大怒曰：小子死晚矣！更不复哭矣。然超谓之不孝，可乎？使超知君子之孝，则不从温矣。东坡先生曰：超，小人之孝也。"

def dongLinks : List SupportLink :=
  [ ⟨"门生以指呈之", "愔后果哀悼成疾"⟩
  , ⟨"更不复哭矣", "小子死晚矣"⟩
  , ⟨"小人之孝也", "以其父愔忠于王室，不知之"⟩
  ]

theorem dong_is_coherent :
    coherentText dongLinks
      ["以其父愔忠于王室，不知之", "愔后果哀悼成疾", "门生以指呈之", "小子死晚矣", "更不复哭矣",
        "小人之孝也"]
      dongLogicExam = true := by
  native_decide

def songPoem : String :=
  "粉壁图仙鹤，昂藏真气多。骞飞竟不去，当是恋恩波。"

theorem song_is_coherent :
    orderHolds ["竟不去", "当是恋恩波"] songPoem = true := by
  native_decide

def chenPoem : String :=
  "古壁仙人画，丹青尚有文。独舞纷如雪，孤飞暧似云。自矜彩色重，宁忆故池群。江海联翩翼，长鸣谁复闻。"

theorem chen_is_coherent :
    orderHolds ["古壁仙人画", "独舞纷如雪", "自矜彩色重", "长鸣谁复闻"] chenPoem = true := by
  native_decide

def rulinResult : CoherenceResult :=
  verdictOf
    (orderHolds
      ["又出了几个奇人", "快活似杀矢棋", "头也不回，就去了", "又不贪图人的富贵", "不觉凄然泪下"]
      rulinExam)
    false

def jinResult : CoherenceResult :=
  verdictOf
    (coherentText jinLinks
      ["深不欲愔居之", "寸寸毁裂", "自陈老病", "即转愔为会稽太守", "超为之谋", "遂定废立", "超始谋也"]
      jinExam)
    false

def dongResult : CoherenceResult :=
  verdictOf
    (coherentText dongLinks
      ["以其父愔忠于王室，不知之", "愔后果哀悼成疾", "门生以指呈之", "小子死晚矣", "更不复哭矣",
        "小人之孝也"]
      dongLogicExam)
    false

def songResult : CoherenceResult :=
  verdictOf (orderHolds ["竟不去", "当是恋恩波"] songPoem) false

def chenResult : CoherenceResult :=
  verdictOf (orderHolds ["古壁仙人画", "独舞纷如雪", "自矜彩色重", "长鸣谁复闻"] chenPoem) false

/-- 结论缺少理由时，检查器给出未通过。 -/
theorem unsupported_conclusion_fails :
    verdictOf
      (linkPresent ⟨"妇人独安所避乎", "使我终岁不食葵"⟩ "妇人独安所避乎")
      false = .fail := by
  native_decide

def passageResults : List (String × CoherenceResult) :=
  [ ⟨"全国一卷 种植入门问答", plantingResult⟩
  , ⟨"全国一卷 鼓书艺人", drumResult⟩
  , ⟨"全国一卷 我为什么离开武汉", wuhanResult⟩
  , ⟨"全国一卷 左传", zuoResult⟩
  , ⟨"全国一卷 列女传", lieResult⟩
  , ⟨"全国一卷 韩诗外传", hanResult⟩
  , ⟨"全国一卷 考信录", kaoResult⟩
  , ⟨"全国一卷 王安石诗", wangResult⟩
  , ⟨"全国二卷 文风材料", styleResult⟩
  , ⟨"全国二卷 消极修辞", rhetoricResult⟩
  , ⟨"全国二卷 儒林外史", rulinResult⟩
  , ⟨"全国二卷 晋书", jinResult⟩
  , ⟨"全国二卷 东坡志林", dongResult⟩
  , ⟨"全国二卷 宋之问诗", songResult⟩
  , ⟨"全国二卷 陈子昂诗", chenResult⟩
  ]

theorem two_passages_fail_the_strict_check :
    (passageResults.filter fun item => item.2 == .fail).length = 2 := by
  native_decide

theorem no_passage_is_left_as_a_gap :
    (passageResults.filter fun item => item.2 == .gap).length = 0 := by
  native_decide

theorem thirteen_passages_pass_the_strict_check :
    (passageResults.filter fun item => item.2 == .pass).length = 13 := by
  native_decide

theorem kao_asserts_the_derivation :
    excerptOf "其后衍之" kaoExam = true ∧
    excerptOf "其后又衍之" kaoExam = true ∧
    excerptOf "虚言竟成实事" kaoExam = true := by
  native_decide

end LeanGaokao
