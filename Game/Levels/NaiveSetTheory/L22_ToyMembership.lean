import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 22
Title "二対象の模型　唯一の所属"

Introduction "
第21問の包含と非所属を、二つの対象だけで確かめられるでしょうか。

`false` を空集合 `∅`、`true` を一点集合 `{∅}` に見立てます。所属を `TextII.toyMem x y`、すなわち `x = false ∧ y = true` と決めます。ZFC の模型を作ることは目的に含めません。
"

/-- 二対象の模型　唯一の所属。 -/
Statement : TextII.toyMem false true := by
  Hint "左に `false`、右に `true` を代入したとき、二つの等式はそれぞれ何と何の等号になりますか。"
  Hint (hidden := true) "入力例　`exact ⟨rfl, rfl⟩`"
  exact ⟨rfl, rfl⟩

NewDefinition TextII.toyMem

Conclusion "
### 証明を振り返る
`false = false` と `true = true` はどちらも反射律で成り立ちます。これは `∅ ∈ {∅}` に当たります。二対象の間で成立する所属はこの一組だけです。
"
