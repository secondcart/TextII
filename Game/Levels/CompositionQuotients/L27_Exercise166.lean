import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 27
Title "商写像の単射性の特徴付け"

Introduction "
法 4 で合同な整数の差は 4 の倍数です。その差が別の法でも必ず倍数になるかを考えると、商型上に写像が作れるかが分かります。

同値な元を区別できることと、同値な元が必ず等しいことは同値です。
"

/-- 商写像の単射性の特徴付け。 -/
Statement {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  Hint (strict := true) "同値関係の両方向を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "商写像の単射性と同値な二元を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hi a b hab`"
  intro hi a b hab
  Hint (strict := true) "単射性を利用して商型の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hi}`"
  apply hi
  Hint (strict := true) "Quotient.sound で同値性を等号へ変換します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.sound {hab}`"
  exact Quotient.sound hab
  Hint (strict := true) "逆方向の仮定と単射性の証明に必要な二元を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h a b hab`"
  intro h a b hab
  Hint (strict := true) "同値な元は等しいという仮定を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h} {a} {b}`"
  apply h a b
  Hint (strict := true) "Quotient.exact で商型の等号から同値性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.exact {hab}`"
  exact Quotient.exact hab

NewTheorem TextII.noMod4To3

Conclusion "
### 紙の証明
射影が単射なら、同値な二元は射影の値が等しいので自分自身も等しくなります。逆に同値な二元が常に等しいなら、射影の値の一致から同値性を取り出して元の一致が従います。
"
