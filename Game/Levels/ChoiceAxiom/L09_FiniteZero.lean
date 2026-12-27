import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 9
Title "有限選択の出発点となる空の族"

Introduction "
第6問で使った一般の選択に頼らずに、有限個の集合から選べるでしょうか。まず第4問の考え方を `Fin 0` に移します。
"

/-- 有限選択の出発点となる空の族。 -/
Statement {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  Hint "帰納法の出発点では、添字が一つもない族と仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro A hA`"
  intro A hA
  Hint "第4問の `Empty.elim` に当たる、`Fin 0` からの関数を使います。"
  Hint (hidden := true) "入力例　`refine ⟨Fin.elim0, ?_⟩`"
  refine ⟨Fin.elim0, ?_⟩
  Hint "選択条件で量化されている添字を受け取ると、その型は何ですか。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`Fin.elim0` に `{i}` を渡して、この場合が起こり得ないことを示します。"
  Hint (hidden := true) "入力例　`exact Fin.elim0 {i}`"
  exact Fin.elim0 i

NewTheorem TextII.finiteChoiceZero
DisabledTheorem TextII.finiteChoiceZero

Conclusion "
### 証明を振り返る
`Fin 0` の元には 0 未満の自然数が必要です。そのような元がないので、空の関数はすべての添字で選択条件を満たします。各集合の非空性を使う場面もありません。
"
