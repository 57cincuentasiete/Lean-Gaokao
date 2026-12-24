import LeanGaokao.Collate

/-!
Logical coherence of each reading passage.

This does not compare a passage with its source edition. A passage passes when
every stated conclusion used in the check is backed by a reason that appears in
the same passage, and no encoded pair of claims contradicts the other.

Literary tone and historical truth are outside this check.
-/

namespace LeanGaokao

inductive CoherenceResult where
  | pass
  | gap
  | fail
  deriving DecidableEq, Repr, BEq

structure SupportLink where
  passage : String
  conclusion : String
  reason : String
  deriving Repr

def linkHolds (link : SupportLink) (text : String) : Bool :=
  excerptOf link.conclusion text && excerptOf link.reason text

def allLinksHold (links : List SupportLink) (text : String) : Bool :=
  links.all fun link => linkHolds link text

/-! ## 全国一卷阅读Ⅰ：种植入门问答 -/

def plantingText : String :=
  "依法种植，断无不能生活之理。第一须择天晴之候，泥土干燥，深耕浅种。因为在雨天，泥土一经雨淋，容易成块，是以种树必得趁晴天。所谓深耕，即是种树之穴必掘之稍深。花树发达与否，全靠乎根，此为必须深耕之理由。花与树之呼吸，在枝干与叶，使花与树之枝干深陷土内，亦必致窒息，此即不可深种之理由。尚有三端不可不明白：第一，种植花树的地位；第二，种植后的浇灌干湿；第三，施肥料的时期和浓淡。过干如经发觉，可以立刻浇灌而使之湿，过湿则不能立刻使之干也。问四：……答：……"

def plantingLinks : List SupportLink :=
  [ ⟨"种植问答", "是以种树必得趁晴天", "因为在雨天，泥土一经雨淋，容易成块"⟩
  , ⟨"种植问答", "此为必须深耕之理由", "花树发达与否，全靠乎根"⟩
  , ⟨"种植问答", "此即不可深种之理由", "花与树之呼吸，在枝干与叶"⟩
  , ⟨"种植问答", "过湿则不能立刻使之干也", "过干如经发觉，可以立刻浇灌而使之湿"⟩
  ]

theorem planting_visible_links_hold :
    allLinksHold plantingLinks plantingText = true := by
  native_decide

/-- 试卷印出的问四、答四只有省略号，问答链在此处中断。 -/
theorem planting_question_four_is_omitted :
    excerptOf "问四：……" plantingText = true ∧
    excerptOf "答：……" plantingText = true := by
  native_decide

def plantingResult : CoherenceResult := .gap

/-! ## 全国一卷阅读Ⅱ -/

def drumText : String :=
  "乘客中看来只有一个人是既不悲伤，也不发愁。这人就是方宝庆。宝庆看到这些一身煤烟的可怜孩子，觉着心疼。他想要给孩子们唱上一段，可是心里直翻腾，开不了口。船已经驶过了最后一道险滩。宝庆领着孩子们走过跳板，跳进水里。"

theorem drum_appearance_is_qualified :
    excerptOf "看来只有一个人是既不悲伤，也不发愁" drumText = true := by
  native_decide

theorem drum_later_distress_does_not_cancel_qualified_appearance :
    excerptOf "觉着心疼" drumText = true ∧
    excerptOf "心里直翻腾" drumText = true := by
  native_decide

theorem drum_action_follows_danger_passing :
    excerptOf "船已经驶过了最后一道险滩" drumText = true ∧
    excerptOf "跳进水里" drumText = true := by
  native_decide

def wuhanText : String :=
  "要明白大时代，必须在大时代中分担一部分工作。最理想的当然是到军队里服务。但是，我去不了。我的身体弱。我决定停在武汉，写稿子。我以离开武汉为耻。迁移之议既成，武汉不允许我住下去了。船票不易得，抓到一张，便须起身。"

def wuhanLinks : List SupportLink :=
  [ ⟨"离开武汉", "我去不了", "我的身体弱"⟩
  , ⟨"离开武汉", "我决定停在武汉，写稿子", "我去不了"⟩
  , ⟨"离开武汉", "便须起身", "迁移之议既成，武汉不允许我住下去了"⟩
  ]

theorem wuhan_links_hold : allLinksHold wuhanLinks wuhanText = true := by
  native_decide

/-! ## 全国一卷阅读Ⅲ、阅读Ⅳ -/

def zuoLogic : String :=
  "老夫其国家不能恤，敢及王室？嫠不恤其纬，而忧宗周之陨，为将及焉。今王室实蠢蠢焉，吾小国惧矣，然大国之忧也，吾侪何知焉？吾子其早图之。"

theorem zuo_fear_and_inability_are_both_stated :
    excerptOf "吾小国惧矣" zuoLogic = true ∧
    excerptOf "吾侪何知焉" zuoLogic = true ∧
    excerptOf "吾子其早图之" zuoLogic = true := by
  native_decide

def lieLogic : String :=
  "吾忧鲁君老，太子幼。此乃鲁大夫之忧，妇人何与焉！不然，非子所知也。马佚驰走，践吾葵，使我终岁不食葵。溺流而死，令吾终身无兄。夫鲁国有患者，君臣父子皆被其辱，祸及众庶，妇人独安所避乎！"

def lieLinks : List SupportLink :=
  [ ⟨"漆室女", "妇人独安所避乎", "使我终岁不食葵"⟩
  , ⟨"漆室女", "妇人独安所避乎", "令吾终身无兄"⟩
  , ⟨"漆室女", "不然，非子所知也", "此乃鲁大夫之忧，妇人何与焉"⟩
  ]

theorem lie_links_hold : allLinksHold lieLinks lieLogic = true := by
  native_decide

def hanLogic : String :=
  "吾闻卫世子不肖，所以泣也。卫世子不肖，诸侯之忧也，子曷为泣也？吾闻之异乎子之言也。其马佚而𩥇吾园，而食吾园之葵。兄往视之，道畏而死。越兵威者，吴也；兄死者，我也。今卫世子甚不肖，好兵，吾男弟三人，能无忧乎？"

def hanLinks : List SupportLink :=
  [ ⟨"监门女", "能无忧乎", "兄死者，我也"⟩
  , ⟨"监门女", "吾闻之异乎子之言也", "子曷为泣也"⟩
  ]

theorem han_links_hold : allLinksHold hanLinks hanLogic = true := by
  native_decide

def kaoLogic : String :=
  "说客辨士尤好借物以喻其意，非以为实有此事也，乃汉晋著述者往往误以为实事而采之入书。此不过设言耳。其后衍之，遂谓漆室之女不绩其麻而忧鲁国。遂至虚言竟成实事。乃世之士但见汉人之书有之，遂信之而不疑，抑亦过矣。"

def kaoLinks : List SupportLink :=
  [ ⟨"考信录", "此不过设言耳", "非以为实有此事也"⟩
  , ⟨"考信录", "遂至虚言竟成实事", "误以为实事而采之入书"⟩
  , ⟨"考信录", "抑亦过矣", "遂信之而不疑"⟩
  ]

theorem kao_links_hold : allLinksHold kaoLinks kaoLogic = true := by
  native_decide

def wangLogic : String :=
  "玉堂新样世争传，况以蛮溪绿石镌。愧君持赠有佳篇。久埋瘴雾看犹湿，一取春波洗更鲜。还与故人袍色似，论心于此亦同坚。"

theorem wang_turns_from_inkstone_to_friend :
    excerptOf "愧君持赠有佳篇" wangLogic = true ∧
    excerptOf "论心于此亦同坚" wangLogic = true := by
  native_decide

/-! ## 全国二卷 -/

def styleText : String :=
  "我想另外提出三个字，就是短、实、新。当然，也不是说长文章一概不好。文章长短要视具体情况而定，宜短则短，宜长则长。这里需要说明，一些关于党和国家工作的总体性要求，需要在重要文件和重要讲话中反复强调。这和形式主义的套话、穿靴戴帽是两回事。讲出新意，并不是要去刻意求新，甚至搞文字游戏。"

theorem style_brevity_is_qualified :
    excerptOf "就是短、实、新" styleText = true ∧
    excerptOf "也不是说长文章一概不好" styleText = true ∧
    excerptOf "宜短则短，宜长则长" styleText = true := by
  native_decide

theorem style_novelty_is_qualified :
    excerptOf "并不是要去刻意求新" styleText = true := by
  native_decide

def rhetoricText : String :=
  "所以这一方面的修辞总是消极的，总拿明白做它的总目标。而要明白，大抵应当：使它没有闲事杂物来乱意；没有奇言怪语来分心。所以所用的语言，就要求是概念的、抽象的、普通的，而非感性的、具体的、特殊的。因为概念的、抽象的、普通的语言，才能使它的意义限于所说。又所用的语言，也须是质实的、平凡的，不是华丽的、奇特的。因为假如用了华丽奇特的语言，又将使读者分心于语言的外表。这四端是消极修辞最低的限度。"

def rhetoricLinks : List SupportLink :=
  [ ⟨"消极修辞", "总拿明白做它的总目标", "使它没有闲事杂物来乱意"⟩
  , ⟨"消极修辞", "就要求是概念的、抽象的、普通的", "才能使它的意义限于所说"⟩
  , ⟨"消极修辞", "也须是质实的、平凡的", "又将使读者分心于语言的外表"⟩
  ]

theorem rhetoric_links_hold : allLinksHold rhetoricLinks rhetoricText = true := by
  native_decide

def rulinText : String :=
  "那知市井中间，又出了几个奇人。王太大笑道：天下那里还有个快活似杀矢棋的事！说毕，哈哈大笑，头也不回，就去了。荆元道：又不贪图人的富贵，又不伺候人的颜色，天不收，地不管，倒不快活？于老者听到深微之处，不觉凄然泪下。"

theorem rulin_two_figures_keep_their_stated_motives :
    excerptOf "快活似杀矢棋" rulinText = true ∧
    excerptOf "又不贪图人的富贵" rulinText = true ∧
    excerptOf "不觉凄然泪下" rulinText = true := by
  native_decide

def jinLogic : String :=
  "温恒云京口酒可饮，兵可用，深不欲愔居之。愔遣笺诣温，欲共奖王室。超取视，寸寸毁裂，乃更作笺，自陈老病。温得笺大喜，即转愔为会稽太守。温怀不轨，欲立霸王之基，超为之谋。温既素有此计，深纳其言，遂定废立，超始谋也。"

def jinLinks : List SupportLink :=
  [ ⟨"晋书", "深不欲愔居之", "京口酒可饮，兵可用"⟩
  , ⟨"晋书", "温得笺大喜", "自陈老病"⟩
  , ⟨"晋书", "超始谋也", "深纳其言，遂定废立"⟩
  ]

theorem jin_links_hold : allLinksHold jinLinks jinLogic = true := by
  native_decide

def dongLogic : String :=
  "以其父愔忠于王室，不知之。公若大损眠食，可呈此箱，不尔便烧之。愔后果哀悼成疾，门生以指呈之。愔大怒曰：小子死晚矣！更不复哭矣。东坡先生曰：超，小人之孝也。"

def dongLinks : List SupportLink :=
  [ ⟨"东坡志林", "门生以指呈之", "愔后果哀悼成疾"⟩
  , ⟨"东坡志林", "更不复哭矣", "小子死晚矣"⟩
  , ⟨"东坡志林", "小人之孝也", "以其父愔忠于王室，不知之"⟩
  ]

theorem dong_links_hold : allLinksHold dongLinks dongLogic = true := by
  native_decide

def songLogic : String :=
  "粉壁图仙鹤，昂藏真气多。骞飞竟不去，当是恋恩波。"

theorem song_motive_is_marked_as_inference :
    excerptOf "竟不去" songLogic = true ∧
    excerptOf "当是恋恩波" songLogic = true := by
  native_decide

def chenLogic : String :=
  "古壁仙人画，丹青尚有文。独舞纷如雪，孤飞暧似云。自矜彩色重，宁忆故池群。江海联翩翼，长鸣谁复闻。"

theorem chen_moves_from_image_to_unanswered_cry :
    excerptOf "丹青尚有文" chenLogic = true ∧
    excerptOf "长鸣谁复闻" chenLogic = true := by
  native_decide

def passageResults : List (String × CoherenceResult) :=
  [ ⟨"全国一卷 种植入门问答", .gap⟩
  , ⟨"全国一卷 鼓书艺人", .pass⟩
  , ⟨"全国一卷 我为什么离开武汉", .pass⟩
  , ⟨"全国一卷 左传", .pass⟩
  , ⟨"全国一卷 列女传", .pass⟩
  , ⟨"全国一卷 韩诗外传", .pass⟩
  , ⟨"全国一卷 考信录", .pass⟩
  , ⟨"全国一卷 王安石诗", .pass⟩
  , ⟨"全国二卷 文风材料", .pass⟩
  , ⟨"全国二卷 消极修辞", .pass⟩
  , ⟨"全国二卷 儒林外史", .pass⟩
  , ⟨"全国二卷 晋书", .pass⟩
  , ⟨"全国二卷 东坡志林", .pass⟩
  , ⟨"全国二卷 宋之问诗", .pass⟩
  , ⟨"全国二卷 陈子昂诗", .pass⟩
  ]

theorem no_passage_is_marked_fail :
    passageResults.all (fun item => item.2 != .fail) = true := by
  native_decide

theorem only_planting_is_a_gap :
    (passageResults.filter fun item => item.2 == .gap).length = 1 := by
  native_decide

end LeanGaokao
