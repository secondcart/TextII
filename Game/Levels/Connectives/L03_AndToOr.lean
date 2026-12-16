import Game.Topics.Connectives

World "Connectives"
Level 3
Title "連言から選言を導く"

Introduction "
数学の「または」は両方が真の場合を含みます。P と Q の両方が成り立つとき、P または Q も成り立ちます。今回は左側を使います。
"

/-- 連言から選言を導く。 -/
Statement (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  Hint (strict := true) "仮定では P も Q も成り立っています。二つの証明を別々に取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hp, hq⟩`"
  rcases h with ⟨hp, hq⟩
  Hint (strict := true) "どちらを選んでも十分です。ここでは左の P を示す方を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "いま選んだ P は、最初の連言から取り出した左側です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hp}`"
  exact hp

NewTactic left right

Conclusion "
### 証明を振り返る
`left` は Q が偽であると主張する操作ではありません。P の証明があれば選言全体を証明できるという意味です。`right` と Q の証明を使う別解もあります。
"
