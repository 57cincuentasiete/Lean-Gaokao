/-
Confirmed Gaokao papers, 2020-2025.

A paper is listed only when an examination-authority commentary, or the
Shaanxi 2020 reference-answer scan linked from the provincial authority,
confirms that the paper existed. Provincial elective papers are in the
requested scope, but they are not listed one by one: this development has
not checked them item by item.
-/

namespace LeanGaokao

inductive Subject where
  | chinese
  | mathArts
  | mathScience
  | math
  | english
  | artsComposite
  | scienceComposite
  deriving DecidableEq, Repr, BEq

inductive Issuer where
  | examinationAuthority
  | provincialAuthority
  deriving DecidableEq, Repr, BEq

/-- Whether an official item-by-item key was found and read. -/
inductive KeyStatus where
  /-- No official item-by-item key was found. -/
  | noOfficialKeyFound
  /-- A provincial authority published the paper together with reference answers. -/
  | provincialReferenceAnswersPublished
  deriving DecidableEq, Repr, BEq

/-- How far the items on this paper were checked. -/
inductive PaperCheck where
  | notItemChecked
  | someItemsChecked
  | chineseReadingChecked
  deriving DecidableEq, Repr, BEq

structure CatalogPaper where
  year : Nat
  subject : Subject
  name : String
  issuer : Issuer
  fullScore : Nat
  keyStatus : KeyStatus
  paperCheck : PaperCheck
  deriving Repr, BEq

def CatalogPaper.id (paper : CatalogPaper) : String :=
  s!"{paper.year}-{repr paper.subject}-{paper.name}"

def scoreOf : Subject → Nat
  | .artsComposite => 300
  | .scienceComposite => 300
  | _ => 150

def neea (year : Nat) (subject : Subject) (name : String)
    (keyStatus : KeyStatus := .noOfficialKeyFound)
    (paperCheck : PaperCheck := .notItemChecked) : CatalogPaper :=
  { year := year
    subject := subject
    name := name
    issuer := .examinationAuthority
    fullScore := scoreOf subject
    keyStatus := keyStatus
    paperCheck := paperCheck }

def provincial (year : Nat) (subject : Subject) (name : String) : CatalogPaper :=
  { year := year
    subject := subject
    name := name
    issuer := .provincialAuthority
    fullScore := scoreOf subject
    keyStatus := .noOfficialKeyFound
    paperCheck := .notItemChecked }

/-- Shaanxi used the 2020 national volume II papers and published reference answers. -/
def shaanxi2020 (subject : Subject) (name : String)
    (paperCheck : PaperCheck := .notItemChecked) : CatalogPaper :=
  neea 2020 subject name .provincialReferenceAnswersPublished paperCheck

def papers2020 : List CatalogPaper :=
  [ neea 2020 .chinese "全国I卷" .noOfficialKeyFound .chineseReadingChecked
  , shaanxi2020 .chinese "全国II卷" .chineseReadingChecked
  , neea 2020 .chinese "全国III卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2020 .chinese "新高考I卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2020 .chinese "新高考II卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2020 .chinese "北京卷"
  , provincial 2020 .chinese "天津卷"
  , provincial 2020 .chinese "上海卷"
  , provincial 2020 .chinese "浙江卷"
  , provincial 2020 .chinese "江苏卷"
  , neea 2020 .mathArts "全国I卷"
  , neea 2020 .mathScience "全国I卷"
  , shaanxi2020 .mathArts "全国II卷"
  , shaanxi2020 .mathScience "全国II卷" .someItemsChecked
  , neea 2020 .mathArts "全国III卷"
  , neea 2020 .mathScience "全国III卷"
  , neea 2020 .math "新高考I卷"
  , neea 2020 .math "新高考II卷"
  , neea 2020 .english "全国I卷"
  , shaanxi2020 .english "全国II卷" .someItemsChecked
  , neea 2020 .english "全国III卷"
  , neea 2020 .english "新高考I卷"
  , neea 2020 .english "新高考II卷"
  , neea 2020 .artsComposite "全国I卷"
  , shaanxi2020 .artsComposite "全国II卷" .someItemsChecked
  , neea 2020 .artsComposite "全国III卷"
  , neea 2020 .scienceComposite "全国I卷"
  , shaanxi2020 .scienceComposite "全国II卷" .someItemsChecked
  , neea 2020 .scienceComposite "全国III卷"
  ]

def papers2021 : List CatalogPaper :=
  [ neea 2021 .chinese "全国甲卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2021 .chinese "全国乙卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2021 .chinese "新高考I卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2021 .chinese "新高考II卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2021 .chinese "北京卷"
  , provincial 2021 .chinese "天津卷"
  , provincial 2021 .chinese "上海卷"
  , provincial 2021 .chinese "浙江卷"
  , neea 2021 .mathArts "全国甲卷"
  , neea 2021 .mathScience "全国甲卷"
  , neea 2021 .mathArts "全国乙卷"
  , neea 2021 .mathScience "全国乙卷"
  , neea 2021 .math "新高考I卷"
  , neea 2021 .math "新高考II卷"
  , neea 2021 .english "全国甲卷"
  , neea 2021 .english "全国乙卷"
  , neea 2021 .english "新高考I卷"
  , neea 2021 .english "新高考II卷"
  , neea 2021 .artsComposite "全国甲卷"
  , neea 2021 .artsComposite "全国乙卷"
  , neea 2021 .scienceComposite "全国甲卷"
  , neea 2021 .scienceComposite "全国乙卷"
  ]

def papers2022 : List CatalogPaper :=
  [ neea 2022 .chinese "全国甲卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2022 .chinese "全国乙卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2022 .chinese "新高考I卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2022 .chinese "新高考II卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2022 .chinese "北京卷"
  , provincial 2022 .chinese "天津卷"
  , provincial 2022 .chinese "浙江卷"
  , neea 2022 .mathArts "全国甲卷"
  , neea 2022 .mathScience "全国甲卷"
  , neea 2022 .mathArts "全国乙卷"
  , neea 2022 .mathScience "全国乙卷"
  , neea 2022 .math "新高考I卷"
  , neea 2022 .math "新高考II卷"
  , neea 2022 .english "全国甲卷"
  , neea 2022 .english "全国乙卷"
  , neea 2022 .english "新高考I卷"
  , neea 2022 .english "新高考II卷"
  , neea 2022 .artsComposite "全国甲卷"
  , neea 2022 .artsComposite "全国乙卷"
  , neea 2022 .scienceComposite "全国甲卷"
  , neea 2022 .scienceComposite "全国乙卷"
  ]

def papers2023 : List CatalogPaper :=
  [ neea 2023 .chinese "全国甲卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2023 .chinese "全国乙卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2023 .chinese "新课标I卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2023 .chinese "新课标II卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2023 .chinese "北京卷"
  , provincial 2023 .chinese "天津卷"
  , provincial 2023 .chinese "浙江卷"
  , neea 2023 .mathArts "全国甲卷"
  , neea 2023 .mathScience "全国甲卷"
  , neea 2023 .mathArts "全国乙卷"
  , neea 2023 .mathScience "全国乙卷"
  , neea 2023 .math "新课标I卷"
  , neea 2023 .math "新课标II卷"
  , neea 2023 .english "全国甲卷"
  , neea 2023 .english "全国乙卷"
  , neea 2023 .english "新课标I卷"
  , neea 2023 .english "新课标II卷"
  , neea 2023 .artsComposite "全国甲卷"
  , neea 2023 .artsComposite "全国乙卷"
  , neea 2023 .artsComposite "新课标卷"
  , neea 2023 .scienceComposite "全国甲卷"
  , neea 2023 .scienceComposite "全国乙卷"
  , neea 2023 .scienceComposite "新课标卷"
  ]

def papers2024 : List CatalogPaper :=
  [ neea 2024 .chinese "新课标I卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2024 .chinese "新课标II卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2024 .chinese "全国甲卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2024 .chinese "北京卷"
  , provincial 2024 .chinese "天津卷"
  , provincial 2024 .chinese "上海卷"
  , neea 2024 .mathArts "全国甲卷"
  , neea 2024 .mathScience "全国甲卷"
  , neea 2024 .math "新课标I卷"
  , neea 2024 .math "新课标II卷"
  , neea 2024 .english "全国甲卷"
  , neea 2024 .english "新课标I卷"
  , neea 2024 .english "新课标II卷"
  , neea 2024 .artsComposite "全国甲卷"
  , neea 2024 .artsComposite "新课标卷"
  , neea 2024 .scienceComposite "全国甲卷"
  , neea 2024 .scienceComposite "新课标卷"
  ]

def papers2025 : List CatalogPaper :=
  [ neea 2025 .chinese "全国一卷" .noOfficialKeyFound .chineseReadingChecked
  , neea 2025 .chinese "全国二卷" .noOfficialKeyFound .chineseReadingChecked
  , provincial 2025 .chinese "北京卷"
  , provincial 2025 .chinese "天津卷"
  , provincial 2025 .chinese "上海卷"
  , neea 2025 .math "全国一卷" .noOfficialKeyFound .someItemsChecked
  , neea 2025 .math "全国二卷"
  , neea 2025 .english "全国一卷"
  , neea 2025 .english "全国二卷"
  , neea 2025 .artsComposite "全国卷"
  , neea 2025 .scienceComposite "全国卷"
  ]

def catalog : List CatalogPaper :=
  papers2020 ++ papers2021 ++ papers2022 ++ papers2023 ++ papers2024 ++ papers2025

def catalogIds : List String :=
  catalog.map CatalogPaper.id

theorem catalog_count : catalog.length = 123 := by
  native_decide

theorem catalog_ids_unique : catalogIds.eraseDups.length = catalogIds.length := by
  native_decide

theorem catalog_years :
    catalog.all (fun paper => paper.year ≥ 2020 && paper.year ≤ 2025) = true := by
  native_decide

theorem composite_full_score :
    catalog.all (fun paper =>
      match paper.subject with
      | .artsComposite | .scienceComposite => paper.fullScore == 300
      | _ => paper.fullScore == 150) = true := by
  native_decide

theorem published_keys_are_2020_volume_ii :
    (catalog.filter (fun paper => paper.keyStatus == .provincialReferenceAnswersPublished)).length = 6 := by
  native_decide

end LeanGaokao
