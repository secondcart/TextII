import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 15
Title "一般の選択を可算族に特殊化する"

Introduction "
可算選択は一般の選択の特殊な場合です。第19ワールドで可算個の可算集合の和を扱ったときには、列挙写像を同時に選ぶ必要がありました。
"

/-- 一般の選択を可算族に特殊化する。 -/
Statement {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "一般の選択関数の存在を自然数添字に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.choiceExists {A} {hA}`"
  exact TextII.choiceExists A hA

NewTheorem TextII.midpointMem

Conclusion "
### 証明を振り返る
一般の選択原理で添字の型を自然数に指定すれば、可算個の非空集合から各一元を選ぶ関数が得られます。
"
