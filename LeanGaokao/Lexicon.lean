import LeanGaokao.Basic

/-!
Partial checks for wording items whose failure can be tied to a short source
span. These theorems do not prove the other options of the same item.
-/

namespace LeanGaokao

inductive RuSense where
  | conditional
  | about
  deriving DecidableEq, Repr

/-- 《左传》材料一：献子曰：“若王室何？” Here 若…何 asks “what about”. -/
def ruInZuozhuan : RuSense := .about

/-- 《烛之武退秦师》：若舍郑以为东道主。Here 若 is conditional. -/
def ruInZhuzhiwu : RuSense := .conditional

/--
全国一卷第 11 题选项 D 称两处“若”意义相同，且都是“如果”。
The recorded glosses disagree, so that claim is false.
-/
theorem vol1_item11_optionD_claim_false :
    ruInZuozhuan ≠ ruInZhuzhiwu := by
  decide

/-- Collected key for that item: the incorrect option is D. -/
def vol1Item11Key : Choice := .D

theorem vol1_item11_key_is_D : vol1Item11Key = .D := rfl

/-!
全国二卷第 21 题 asks for two wrongly written words. The four collected
corrections are ordinary orthographic substitutions in the language-use passage.
The theorem only checks that each recorded correction changes the cited form.
-/

structure Correction where
  wrong : String
  right : String
  deriving DecidableEq, Repr, BEq

def vol2Corrections : List Correction :=
  [ ⟨"事必", "势必"⟩
  , ⟨"权利", "权力"⟩
  , ⟨"庇体", "蔽体"⟩
  , ⟨"样示", "样式"⟩
  ]

def correctionChangesForm (c : Correction) : Bool :=
  c.wrong != c.right && c.wrong.length > 0 && c.right.length > 0

theorem vol2_corrections_change_the_cited_forms :
    vol2Corrections.all correctionChangesForm = true := by
  native_decide

theorem vol2_corrections_are_four_distinct_pairs :
    vol2Corrections.eraseDups.length = 4 := by
  native_decide

end LeanGaokao
