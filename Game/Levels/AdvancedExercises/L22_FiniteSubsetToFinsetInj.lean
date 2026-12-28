import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 22
Title "有限部分集合から Finset への単射"

Introduction "
第21問で元の集合を復元できたことから、変換の単射性をどう示せるでしょうか。

`SetLike.coe` は、ここでは `Finset α` を `Set α` として読む操作です。画面の `↑S` のような型変換を、等式の両辺に適用できます。
"

/-- 有限部分集合から Finset への単射。 -/
Statement (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  Hint "二つの有限部分集合を変換した結果が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro S T h`"
  intro S T h
  Hint "`Subtype.ext` で、証明を除いた集合どうしの等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "`{h}` の両辺を `SetLike.coe` で通常の集合に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := congrArg SetLike.coe {h}`"
  have he := congrArg SetLike.coe h
  Hint "第21問の往復の等式を `{he}` の左右に使いましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.finiteSubsetRoundtrip {S}, TextII.finiteSubsetRoundtrip {T}] at {he}`"
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  Hint "復元後の等式 `{he}` をゴールと見比べましょう。"
  Hint (hidden := true) "入力例　`exact {he}`"
  exact he

NewDefinition SetLike.coe
NewTheorem TextII.finiteSubsetRoundtrip

Conclusion "
### 証明を振り返る
変換結果が等しければ、集合に戻した結果も等しくなります。有限部分集合の等号には、元の集合が一致することを示せば十分です。
"
