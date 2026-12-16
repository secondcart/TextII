import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 3
Title "空集合を含む族には選択関数がない"

Introduction "
集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

途中で `c i ∈ A i` が分かると、どの条件に使えるでしょうか。
"

/-- 空集合を含む族には選択関数がない。 -/
Statement {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "選択関数が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro he`"
  intro he
  Hint (strict := true) "写像 c と選択条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {he} with ⟨c, hc⟩`"
  rcases he with ⟨c, hc⟩
  Hint (strict := true) "空集合に対応する添字で選択条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {c} {i} ∈ {A} {i} := {hc} {i}`"
  have hi : c i ∈ A i := hc i
  Hint (strict := true) "{A} {i} を空集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hi}`"
  rw [h] at hi
  Hint (strict := true) "空集合への所属は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hi}`"
  exact hi

NewTheorem TextII.sampleChoiceValid

Conclusion "
### 証明を振り返る
空集合が一つでもあれば、その添字で選択関数の値が空集合の元になってしまいます。ほかの集合に候補があっても補えません。
"
