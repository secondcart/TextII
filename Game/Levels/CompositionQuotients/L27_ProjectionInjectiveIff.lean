import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 27
Title "商写像の単射性の特徴付け"

Introduction "
一般の同値関係に戻ります。第12問で射影は常に全射だと分かりました。さらに単射であるためには、同じ類に入る二つの元の間にどんな条件が必要でしょうか。
"

/-- 商写像の単射性の特徴付け。 -/
Statement {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  Hint "射影の単射性から同値な元の一致を示す向きと、その逆に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "商写像の単射性と同値な二元を仮定します。"
  Hint (hidden := true) "入力例　`intro hi a b hab`"
  intro hi a b hab
  Hint "単射性を利用して商型の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply {hi}`"
  apply hi
  Hint "`Quotient.sound` で同値性を等号へ変換します。"
  Hint (hidden := true) "入力例　`exact Quotient.sound {hab}`"
  exact Quotient.sound hab
  Hint "逆方向の仮定と単射性の証明に必要な二元を導入します。"
  Hint (hidden := true) "入力例　`intro h a b hab`"
  intro h a b hab
  Hint "同値な元は等しいという仮定を適用します。"
  Hint (hidden := true) "入力例　`apply {h} {a} {b}`"
  apply h a b
  Hint "`Quotient.exact` で商型の等号から同値性を得ます。"
  Hint (hidden := true) "入力例　`exact Quotient.exact {hab}`"
  exact Quotient.exact hab

NewTheorem TextII.noMod4To3

Conclusion "
### 紙の証明
射影が単射なら、同値な二元は射影の値が等しいので自分自身も等しくなります。逆に同値な二元が常に等しいなら、射影の値の一致から同値性を取り出して元の一致が従います。
"
