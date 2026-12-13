import Game.Topics.Connectives

World "Connectives"
Level 3
Title "連言から選言を導く"

Introduction "
数学の「または」は両方が真の場合を含みます。P と Q の両方が成り立つとき、P または Q も成り立ちます。今回は左側を使います。
"

/-- 連言から選言を導く。表示された命題を証明してください。 -/
Statement (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  Hint "`rcases {h} with ⟨hp, hq⟩` で連言を分解します。"
  rcases h with ⟨hp, hq⟩
  Hint "`left` で選言の左側 P を示す方針を選びます。"
  left
  Hint "`exact {hp}` で示します。"
  exact hp

NewTactic left right

Conclusion "
`left` は Q が偽であると主張する操作ではありません。P の証明があれば選言全体を証明できるという意味です。`right` と Q の証明を使う別解もあります。
"
