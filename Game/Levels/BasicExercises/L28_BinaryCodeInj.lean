import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 28
Title "有限列の符号化は単射"

Introduction "
第26・27問の二つの結果を、列についての帰納法にどう渡せば単射性が得られるでしょうか。`Function.Injective` の中に隠れている二つの列を見てみましょう。
"

/-- 有限列の符号化は単射。 -/
Statement : Function.Injective TextII.binaryCode := by
  Hint "単射性の定義を開き、最初の列に関する全称命題を表示します。"
  Hint (hidden := true) "入力例　`unfold Function.Injective`"
  unfold Function.Injective
  Hint "比較相手をまだ固定せず、`TextII.listInduction` を使います。"
  Hint (hidden := true) "入力例　`apply TextII.listInduction`"
  apply TextII.listInduction
  Hint "空列の場合は第26問で、任意の相手と比較しました。"
  Hint (hidden := true) "入力例　`exact TextII.binaryCodeNil`"
  exact TextII.binaryCodeNil
  Hint "先頭を付け加える場合は第27問がそのまま使えます。"
  Hint (hidden := true) "入力例　`exact TextII.binaryCodeStep`"
  exact TextII.binaryCodeStep

NewTheorem TextII.binaryCodeStep TextII.listInduction

Conclusion "
### 紙の証明
左の列 `l` について「任意の列 `r` と符号が一致すれば `l = r`」を示します。空列では第26問がこの性質を与えます。`l` がこの性質を満たせば、第27問により `b :: l` も満たします。帰納法によってどの列でも成立するので、符号化は単射です。
"
