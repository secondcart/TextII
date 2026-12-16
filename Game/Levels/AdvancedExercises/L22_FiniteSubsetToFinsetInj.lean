import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 22
Title "有限部分集合から有限集合への変換は単射"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

変換の単射性は元の情報が復元できることから従います。
"

/-- 有限部分集合から有限集合への変換は単射。 -/
Statement (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  Hint (strict := true) "二つの変換結果が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro S T h`"
  intro S T h
  Hint (strict := true) "部分型の等号を集合の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "両辺を通常の集合に変換します。途中で使う `↑(TextII.finiteSubsetToFinset {S}) = ↑(TextII.finiteSubsetToFinset {T})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrArg (fun U : Finset {α} => (U : Set {α})) {h}`"
  have he := congrArg (fun U : Finset α => (U : Set α)) h
  Hint (strict := true) "往復変換によって元の集合の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.finiteSubsetRoundtrip {S}, TextII.finiteSubsetRoundtrip {T}] at {he}`"
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  Hint (strict := true) "目標は `↑{S} = ↑{T}` です。その等号が目標です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {he}`"
  exact he

NewTheorem TextII.finiteSubsetRoundtrip

Conclusion "
### 証明を振り返る
変換後の有限集合が等しければ、集合に戻した結果も一致します。復元できることから、変換の途中で異なる有限部分集合が混ざらないと分かります。
"
