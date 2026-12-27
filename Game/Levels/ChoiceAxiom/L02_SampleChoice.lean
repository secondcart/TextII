import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 2
Title "二つの集合で選び方を確かめる"

Introduction "
第1問の添字を `Bool` にすると、所属を何回確認すればよいでしょうか。

`TextII.sampleChoiceFamily` は候補の集合を、`TextII.sampleChoiceValue` は選んだ数を返します。同じ添字で両方を計算してみましょう。
"

/-- 二つの集合で選び方を確かめる。 -/
Statement : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  Hint "選択条件の全称記号を開き、添字を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`{i}` にあり得る値を `cases` で尽くしましょう。"
  Hint (hidden := true) "入力例　`cases {i}`"
  cases i
  Hint "`false` の枝では、集合と関数の定義をともに `simp` に渡してください。"
  Hint (hidden := true) "入力例　`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  Hint "`true` の枝でも、同じ二つの定義を使って所属を判定します。"
  Hint (hidden := true) "入力例　`simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]`"
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]

NewDefinition TextII.sampleChoiceFamily TextII.sampleChoiceValue
NewTheorem TextII.sampleChoiceValid
DisabledTheorem TextII.sampleChoiceValid

Conclusion "
### 証明を振り返る
`false` のときは `1 ∈ {1, 4}`、`true` のときは `3 ∈ {2, 3, 5}` を確かめました。どちらにも複数の候補がありますが、関数が指定した値の所属だけを示せば十分です。
"
