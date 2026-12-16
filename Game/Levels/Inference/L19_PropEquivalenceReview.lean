import Game.Topics.Inference

World "Inference"
Level 19
Title "Prop 上の同値を証明する"

Introduction "
前問では Bool による真理値表を確認しました。ここでは任意の命題 P、Q について同値の証明を与えます。第3ワールドで証明した `TextII.impAsOr P Q` を再利用してみましょう。
"

/-- Prop 上の同値を証明する。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint (strict := true) "含意が偽になるのは P が真で Q が偽の場合だけです。第3回で示した選言による表現をそのまま使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.impAsOr {P} {Q}`"
  exact TextII.impAsOr P Q

Conclusion "
### 紙の証明
P → Q を仮定して P の真偽で分けます。P が真なら Q、偽なら ¬P です。逆に ¬P または Q が成り立つとき P を仮定すれば、前者は矛盾し、後者では Q がそのまま従います。
"
