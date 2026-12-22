import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 56
Title "総仕上げ：共通列挙規則から可算性"

Introduction "
第54問では一般の可算和の定理に頼りました。第55問のようにすべての分母に共通の列挙規則があれば、各行の番号付けを一斉に選ぶ手順を省けるでしょうか。
"

/-- 総仕上げ：共通列挙規則から可算性。 -/
Statement : Countable ℚ := by
  Hint "第55問の全射の定義域に注目しましょう。可算な型からの全射に使える定理があります。"
  Hint (hidden := true) "入力例　`exact Function.Surjective.countable TextII.commonEnumerationSurj`"
  exact Function.Surjective.countable TextII.commonEnumerationSurj

NewTheorem TextII.commonEnumerationSurj

Conclusion "
### 証明を振り返る
正の分母と自然数の組は可算で、第55問によりその組から有理数全体への全射があります。一つの式がすべての行を扱うので、第47・54問で使った行ごとの可算選択を省けます。ただし今回の Lean 実装は `TextII.intEquiv` の逆写像を `Equiv.ofBijective` で作るため、`Classical.choice` に依存します。第14・15問の式で分子を直接復元することもできます。

### 紙で考える課題
第47問の証明で、可算個の選択を一度に行うのはどこですか。第54問と第56問を比べ、有理数ではなぜその選択を省けるか説明してください。Lean の実装で使った逆写像と、紙で直接書ける逆の式も区別しましょう。
"
