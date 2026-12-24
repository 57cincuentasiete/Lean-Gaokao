/-
Collation of public-domain reading texts.

Punctuation is ignored. An exam excerpt passes when its characters occur in
order in the cited source, so omitted sentences are allowed. A remaining
character difference is a failed exact collation.
-/

namespace LeanGaokao

def isPunct (c : Char) : Bool :=
  "，。！？；：、“”‘’「」『』（）《》〈〉【】,.;:!?\"' 　".toList.contains c

def plain (s : String) : List Char :=
  s.toList.filter fun c => !isPunct c

def isSubsequence : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x == y then isSubsequence xs ys else isSubsequence (x :: xs) ys

def excerptOf (exam source : String) : Bool :=
  isSubsequence (plain exam) (plain source)

def sameChars (a b : String) : Bool :=
  plain a == plain b

/-! 全国一卷阅读Ⅲ -/

def zuoExam : String :=
  "郑伯如晋，子大叔相，见范献子。献子曰：“若王室何？”对曰：“老夫其国家不能恤，敢及王室？抑人亦有言曰：‘嫠不恤其纬，而忧宗周之陨，为将及焉。’今王室实蠢蠢焉，吾小国惧矣，然大国之忧也，吾侪何知焉？吾子其早图之。”"

def zuoSource : String :=
  "郑伯如晋，子大叔相，见范献子。献子曰：若王室何？对曰：老夫其国家不能恤，敢及王室。抑人亦有言曰：嫠不恤其纬，而忧宗周之陨，为将及焉。今王室实蠢蠢焉，吾小国惧矣。然大国之忧也，吾侪何知焉？吾子其早图之！诗曰：瓶之罄矣，惟罍之耻。王室之不宁，晋之耻也。"

theorem zuo_excerpt_matches_source : excerptOf zuoExam zuoSource = true := by
  native_decide

def lieExam : String :=
  "漆室女者，鲁漆室邑之女也。当穆公时，君老，太子幼。女倚柱而啸，旁人闻之，莫不为之惨者。其邻人妇从之游，谓曰：“何啸之悲也？”漆室女曰：“吾忧鲁君老，太子幼。”邻妇笑曰：“此乃鲁大夫之忧，妇人何与焉！”漆室女曰：“不然，非子所知也。昔晋客舍吾家，系马园中。马佚驰走，践吾葵，使我终岁不食葵。邻人女奔，随人亡，其家倩吾兄行追之。逢霖水出，溺流而死，令吾终身无兄。今鲁君老悖，太子少愚，愚伪日起。夫鲁国有患者，君臣父子皆被其辱，祸及众庶，妇人独安所避乎！吾甚忧之。"

def lieSource : String :=
  "漆室女者，鲁漆室邑之女也。过时未适人。当穆公时，君老，太子幼。女倚柱而啸，旁人闻之，莫不为之惨者。其邻人妇从之游，谓曰：“何啸之悲也？子欲嫁耶？吾为子求偶。”漆室女曰：“嗟乎！始吾以子为有知，今无识也。吾岂为不嫁不乐而悲哉！吾忧鲁君老，太子幼。”邻妇笑曰：“此乃鲁大夫之忧，妇人何与焉！”漆室女曰：“不然，非子所知也。昔晋客舍吾家，系马园中。马佚驰走，践吾葵，使我终岁不食葵。邻人女奔随人亡，其家倩吾兄行追之。逢霖水出，溺流而死。令吾终身无兄。吾闻河润九里，渐洳三百步。今鲁君老悖，太子少愚，愚伪日起。夫鲁国有患者，君臣父子皆被其辱，祸及众庶，妇人独安所避乎！吾甚忧之。子乃曰妇人无与者，何哉！”"

theorem lie_excerpt_matches_source : excerptOf lieExam lieSource = true := by
  native_decide

/-- 漆室女回答邻妇“何啸之悲”时，先说的是忧鲁君老、太子幼。 -/
theorem lie_first_answer_is_ruler :
    excerptOf "何啸之悲也？漆室女曰：吾忧鲁君老，太子幼。" lieExam = true := by
  native_decide

/-- 选项把马践葵和兄长溺亡说成啸声的原因，与上述问答顺序不符。 -/
def vol1Item12Key : String := "B"

theorem vol1_item12_key : vol1Item12Key = "B" := rfl

def hanExamWithRare : String :=
  "其马佚而𩥇吾园，而食吾园之葵。"

def hanSource : String :=
  "其马佚而𩨍吾园，而食吾园之葵。"

theorem han_rare_character_differs :
    sameChars hanExamWithRare hanSource = false := by
  native_decide

def kaoExam : String :=
  "战国之时，说客辨士尤好借物以喻其意，非以为实有此事也，乃汉晋著述者往往误以为实事而采之入书。《春秋传》子大叔云“嫠不恤其纬，而忧宗周之陨，为将及焉”，此不过设言耳。其后衍之，遂谓漆室之女不绩其麻而忧鲁国；其后又衍之，遂谓鲁监门之女婴忧卫世子之不肖。而有“终岁不食葵”“终身无兄”之言，若真有其人其事者矣。由是韩婴竟采之以入《诗外传》，刘向采之以入《列女传》。传之益久，信者愈多，遂至虚言竟成实事。乃世之士但见汉人之书有之，遂信之而不疑，抑亦过矣。"

def kaoSourceBian : String :=
  "战国之时，说客辨士尤好借物以喻其意，非以为实有此事也，乃汉晋著述者往往误以为实事而采之入书。《春秋传》子大叔云“嫠不恤其纬，而忧宗周之陨，为将及焉”，此不过设言耳。其后衍之，遂谓漆室之女不绩其麻而忧鲁国；其后又衍之，遂谓鲁监门之女婴忧卫世子之不肖。而有“终岁不食葵”“终身无兄”之言，若真有其人其事者矣。由是韩婴竟采之以入《诗外传》，刘向采之以入《列女传》。传之益久，信者愈多，遂至虚言竟成实事。乃世之士但见汉人之书有之，遂信之而不疑，抑亦过矣。"

def kaoSourceBianAlt : String :=
  "战国之时，说客辩士尤好借物以喻其意，非以为实有此事也，乃汉晋著述者往往误以为实事而采之入书。《春秋传》子大叔云“嫠不恤其纬，而忧宗周之陨，为将及焉”，此不过设言耳。其后衍之，遂谓漆室之女不绩其麻而忧鲁国；其后又衍之，遂谓鲁监门之女婴忧卫世子之不肖。而有“终岁不食葵”“终身无兄”之言，若真有其人其事者矣。由是韩婴竟采之以入《诗外传》，刘向采之以入《列女传》。传之益久，信者愈多，遂至虚言竟成实事。乃世之士但见汉人之书有之，遂信之而不疑，抑亦过矣。"

theorem kao_matches_bian_edition : sameChars kaoExam kaoSourceBian = true := by
  native_decide

theorem kao_differs_from_bian_alt : sameChars kaoExam kaoSourceBianAlt = false := by
  native_decide

/-! 全国一卷阅读Ⅳ -/

def wangPoem : String :=
  "玉堂新样世争传，况以蛮溪绿石镌。嗟我长来无异物，愧君持赠有佳篇。久埋瘴雾看犹湿，一取春波洗更鲜。还与故人袍色似，论心于此亦同坚。"

def wangSource : String :=
  "玉堂新样世争传，况以蛮溪绿石镌。嗟我长来无异物，愧君持赠有佳篇。久埋瘴雾看犹湿，一取春波洗更鲜。还与故人袍色似，论心于此亦同坚。"

theorem wang_poem_matches_wikisource : sameChars wangPoem wangSource = true := by
  native_decide

theorem wang_poem_says_looks_wet :
    excerptOf "久埋瘴雾看犹湿" wangPoem = true := by
  native_decide

theorem wang_poem_does_not_say_water_stain :
    excerptOf "水渍斑斑" wangPoem = false := by
  native_decide

/-! 全国二卷阅读Ⅲ、阅读Ⅳ -/

def jinExamJianzuo : String := "及帝践作，就加镇军"
def jinSourceJianzuo : String := "及帝践阼，就加镇军"

theorem jin_jianzuo_differs :
    sameChars jinExamJianzuo jinSourceJianzuo = false := by
  native_decide

def dongExam : String := "郗超虽为桓温腹心"
def dongSourceXi : String := "郤超虽为桓温腹心"

theorem dong_surname_differs_from_wikisource :
    sameChars dongExam dongSourceXi = false := by
  native_decide

def songExamQian : String := "骞飞竟不去，当是恋恩波。"
def songSourceXian : String := "鶱飞竟不去，当是恋恩波。"

theorem song_qian_differs_from_xian :
    sameChars songExamQian songSourceXian = false := by
  native_decide

def chenExamAi : String := "孤飞暧似云"
def chenExamNuan : String := "孤飞暖似云"
def chenSourceAi : String := "孤飞暧似云"

theorem chen_ai_matches_source : sameChars chenExamAi chenSourceAi = true := by
  native_decide

theorem chen_nuan_differs_from_source : sameChars chenExamNuan chenSourceAi = false := by
  native_decide

theorem chen_poem_does_not_say_bright_color :
    excerptOf "色彩鲜艳" "古壁仙人画，丹青尚有文。独舞纷如雪，孤飞暧似云。" = false := by
  native_decide

/-! 全国二卷阅读Ⅱ：与维基文库本的用字差异 -/

theorem rulin_you_differs_from_dao : sameChars "又出了几个奇人" "倒出了几个奇人" = false := by
  native_decide

theorem rulin_jue_de_differs : sameChars "觉得他出手不同" "觉的他出手不同" = false := by
  native_decide

/-!
现代文阅读篇目不把全文写入本库。下面只保留判定错误选项所需的短句。
-/

theorem vol1_item1_both_questions_use_lixiang :
    excerptOf "依理想而论" "问三：依理想而论，种植花树以阴雨天为宜" = true ∧
    excerptOf "依理想而论" "问十四：“湿不如干”“肥不如瘠”，依理想而论，似乎相反" = true := by
  native_decide

theorem vol1_item7_text_says_heartache_not_numb :
    excerptOf "觉着心疼" "宝庆看到这些一身煤烟的可怜孩子，觉着心疼。" = true ∧
    excerptOf "麻木" "宝庆看到这些一身煤烟的可怜孩子，觉着心疼。" = false := by
  native_decide

end LeanGaokao
