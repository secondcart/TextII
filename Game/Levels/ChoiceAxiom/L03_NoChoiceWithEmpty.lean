import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 3
Title "空集合を含む族には選択関数がない"

Introduction "
第2問の候補の集合のうち、一つだけを空にしたら、ほかの集合にいくら候補があっても選び方は作れるでしょうか。
"

/-- 空集合を含む族には選択関数がない。 -/
Statement {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "まず、すべての添字で選べると仮定します。"
  Hint (hidden := true) "入力例　`intro he`"
  intro he
  Hint "存在の仮定から関数と選択条件を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {he} with ⟨c, hc⟩`"
  rcases he with ⟨c, hc⟩
  Hint (strict := true) "選択条件を使うと矛盾するのはどの添字ですか。そこでの所属に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {c} {i} ∈ {A} {i} := {hc} {i}`"
  have hi : c i ∈ A i := hc i
  Hint "`{h}` で `{hi}` の所属先を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hi}`"
  rw [h] at hi
  Hint "空集合に入るという仮定は、それだけで矛盾を与えます。"
  Hint (hidden := true) "入力例　`exact {hi}`"
  exact hi

NewTheorem TextII.noChoiceWithEmpty
DisabledTheorem TextII.noChoiceWithEmpty

Conclusion "
### 証明を振り返る
選択関数があれば、空になった集合からも元が一つ得られるはずです。`c i ∈ ∅` という矛盾には、一か所での空性だけを使いました。
"
