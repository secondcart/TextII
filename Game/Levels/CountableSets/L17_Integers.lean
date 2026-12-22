import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 17
Title "整数は可算無限"

Introduction "
第13問と第16問をまとめた `TextII.intEquiv` は整数から自然数への全単射です。第5問の定義が要求する向きに合わせるにはどうしますか。
"

/-- 整数は可算無限。 -/
Statement : TextII.CountablyInfinite ℤ := by
  Hint "定義が要求する自然数から整数への全単射を得るために逆写像を選びます。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.intEquiv.symm⟩`"
  exact ⟨TextII.intEquiv.symm⟩

NewDefinition TextII.intEquiv
NewTheorem TextII.intRankSurj

Conclusion "
### 紙の証明
第13問で番号の重複がなく、第16問で余る番号がないことが分かりました。この全単射の向きを逆にすると、自然数と整数の一対一の対応が得られます。Lean の `TextII.intEquiv` は `Equiv.ofBijective` を使いますが、逆の式は奇偶別にも書けます。

### 紙で考える課題
−3 から 3 までの各整数について、今回の `TextII.intRank` と第18回第47問の `TextII.intCode` の値を表にしてください。今回の番号を整数に戻す式を奇数・偶数に分けて書き、二つの番号付けがどう違うか説明しましょう。
"
