import Game.Doc.Support
import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 42
Title "有限型の大小：番号の包含写像"

Introduction "
第7問で比較した有限型に戻ります。`m ≤ n` のとき、`Fin m` で使える番号を同じ値のまま `Fin n` に移しても、元の番号を区別できるでしょうか。
"

/-- 有限型の大小：番号の包含写像。 -/
Statement {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  Hint "二つの入力を取り、出力が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "移した先の番号を自然数として比べるには、等式の両辺から何を取り出せばよいでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := congrArg Fin.val {hab}`"
  have heq := congrArg Fin.val hab
  Hint "`Fin` の二つの入力が等しいことを、番号の値の等号に帰着させます。"
  Hint (hidden := true) "入力例　`apply Fin.ext`"
  apply Fin.ext
  Hint "包含写像は値を変えません。先ほどの等式がそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.sizeIffMutual Fin.ext
NewDefinition Fin.val TextII.finInclude

Conclusion "
### 証明を振り返る
移した先の二つの番号が等しければ、`Fin.val` で取り出した自然数も等しくなります。移すときに値を変えていないので、`Fin.ext` によって元の二つの番号が等しいと分かります。
"
