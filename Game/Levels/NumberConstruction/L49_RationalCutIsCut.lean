import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 49
Title "有理数の切断の四条件をまとめる"

Introduction "
第45〜48問で得た四つの結果は、`TextII.IsCut` のどの条件に対応しますか。

この教材では、空でなく、全体でもなく、下に閉じ、どの元にもそれより大きい元がある集合を Dedekind 切断と呼びます。
"

/-- 有理数の切断の四条件をまとめる。 -/
Statement (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  Hint "四つの条件を別々の目標に分けます。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "最初は集合の中に元があることです。第45問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.rationalCutNonempty {r}`"
  exact TextII.rationalCutNonempty r
  Hint "次は集合の外に元があることです。第46問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.rationalCutProper {r}`"
  exact TextII.rationalCutProper r
  Hint "より小さい元の所属は第47問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.rationalCutDownward {r}`"
  exact TextII.rationalCutDownward r
  Hint "最後は集合の中でさらに大きい元が取れることです。"
  Hint (hidden := true) "入力例　`exact TextII.rationalCutLarger {r}`"
  exact TextII.rationalCutLarger r

NewDefinition TextII.IsCut
NewTheorem TextII.rationalCutLarger

Conclusion "
### 紙の証明
r − 1 は集合に入り、r は入りません。不等号の推移性から下方閉性が成り立ちます。また x < r なら x と r の中点は x より大きく、集合に残ります。四条件がそろうので、有理数 r はこの切断で表せます。
"
