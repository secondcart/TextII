import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 54
Title "可算和による有理数の可算性"

Introduction "
第43問では分子と分母の組をまとめて使いました。今回は第52問で数えた各行と第53問の等式を使って、有理数全体の可算性をどう導けますか。
"

/-- 可算和による有理数の可算性。 -/
Statement : Countable ℚ := by
  Hint (strict := true) "正の分母を添字とする可算和を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable`"
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  Hint "和集合を全体集合に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.denominatorUnion] at {h}`"
  rw [TextII.denominatorUnion] at h
  Hint "全体集合の可算性から型の可算性を得ます。"
  Hint (hidden := true) "入力例　`exact Set.countable_univ_iff.mp {h}`"
  exact Set.countable_univ_iff.mp h

NewTheorem Set.countable_univ_iff TextII.denominatorUnion

Conclusion "
### 紙の証明
正の分母は可算個で、各行は第52問により可算です。第47問の可算和の定理によって和集合が可算になり、第53問の等式で有理数全体に戻せます。この証明は第47問を経由するため、行ごとの番号付けを一斉に選ぶ可算選択の議論を含みます。
"
