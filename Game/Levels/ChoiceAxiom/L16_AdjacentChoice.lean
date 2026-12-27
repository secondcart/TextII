import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 16
Title "隣り合う二数から一つ選ぶ"

Introduction "
第15問と同じく集合が無限にあっても、`n` 番目の候補が `{n, n + 1}` と分かっていれば、添字をそのまま返せるでしょうか。
"

/-- 隣り合う二数から一つ選ぶ。 -/
Statement : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  Hint "どの集合で条件を調べるか、添字を固定します。"
  Hint (hidden := true) "入力例　`intro n`"
  intro n
  Hint "`Set.mem_insert_iff` で所属を示します。返した値は、挿入した元に等しいでしょうか。"
  Hint (hidden := true) "入力例　`exact Set.mem_insert_iff.mpr (Or.inl rfl)`"
  exact Set.mem_insert_iff.mpr (Or.inl rfl)

NewDefinition TextII.adjacentFamily
NewTheorem TextII.adjacentChoice
DisabledTheorem TextII.adjacentChoice

Conclusion "
### 紙の証明
任意の自然数 `n` について、`n` は `{n, n + 1}` の元です。したがって恒等写像が選択関数になります。すべての添字で使える式があるため、可算選択を仮定する必要はありません。
"
