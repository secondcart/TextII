import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 8
Title "選択関数の終域を和集合に絞る"

Introduction "
第7問の所属証明を値に添えて終域を和集合に絞ると、選んだ値そのものは変わるでしょうか。

`TextII.intoChoiceUnion` の値は部分型の元です。画面の `↑` は、`.val` で元の型の値を読む操作を表します。
"

/-- 選択関数の終域を和集合に絞る。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  Hint "部分型の値を取り出したあとの目標には、元の選択条件を添字に適用できます。"
  Hint (hidden := true) "入力例　`exact {hc} {i}`"
  exact hc i

NewDefinition TextII.intoChoiceUnion

Conclusion "
### 証明を振り返る
対の第一成分はもとの `c i` で、第二成分は和集合への所属証明です。`.val` で値を取り出すと、示したい所属は `c i ∈ A i` になります。これが `hc i` の内容です。
"
