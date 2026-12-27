import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 7
Title "選んだ元を含む和集合"

Introduction "
`c i` の所属先を `A i` から `⋃ j, A j` に広げるとき、選ばれた値がどの集合から来たかという情報をどう使いますか。
"

/-- 選んだ元を含む和集合。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  Hint "`Set.mem_iUnion` のどちらの向きで、和集合への所属を存在の目標に直せますか。"
  Hint (hidden := true) "入力例　`apply Set.mem_iUnion.mpr`"
  apply Set.mem_iUnion.mpr
  Hint "値 `{c} {i}` がどこから来たかは、選択条件 `{hc}` から分かります。"
  Hint (hidden := true) "入力例　`exact ⟨{i}, {hc} {i}⟩`"
  exact ⟨i, hc i⟩

NewTheorem TextII.choiceInUnion
DisabledTheorem TextII.choiceInUnion

Conclusion "
### 証明を振り返る
`Set.mem_iUnion` が要求するのは、その値を含む集合の添字です。もとの添字 `i` と所属 `hc i` がそのまま証人と証明になります。別の集合にも入っていて構いません。
"
